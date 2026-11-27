import { execFile, spawn } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { inspect } from "node:util";
import {
  type Bug,
  CHART_STATES,
  type CheckResult,
  type ConfigSection,
  type Graph,
  type Lasso,
  type Outcome,
  type PathStep,
  type Property,
  RERUN_STATES,
  type Rule,
  ruleKey,
  type State,
  type Step,
  type Value,
  type Vars,
  type Verdict,
} from "../ir.ts";

export type TlaLeanCheckResult = CheckResult & {
  provedInvariants: string[];
  chartBudget: number;
  maxStates: number;
};

export type CheckOptions = {
  configFile?: string;
  chartBudget?: number;
  maxStates?: number;
};

type RawRule = { kind: "invariant" | "deadlock" | "property"; name: string };
type RawState = {
  id: string;
  vars: Record<string, unknown>;
  start: boolean;
  past: boolean;
  excluded: boolean;
  breaks: RawRule[];
  ends: RawRule[];
};
type RawStep = { from: string; to: string; action: string };
type RawTraceEntry = { action: string; state: string };
type RawBug = {
  rule: RawRule;
  start: string;
  path: RawTraceEntry[];
  loop?: number | null;
  stutters?: boolean;
};
type RawVerdict = {
  rule: RawRule;
  outcome: Outcome;
  initialOnly?: boolean;
  proved?: boolean;
};
type RawPayload = {
  schemaVersion?: number;
  module: string;
  variables: string[];
  invariants: string[];
  properties: string[];
  deadlock: boolean;
  deadlockName: string;
  writtenSections?: string[];
  provedInvariants?: string[];
  statesCount: {
    distinct: number;
    initial: number;
    complete: boolean;
    cut: boolean;
    overBudget: boolean;
    chartBudget: number;
    maxStates: number;
  };
  exit: 0 | 1;
  states: RawState[];
  steps: RawStep[];
  verdicts: RawVerdict[];
  bugs: RawBug[];
  log: string[];
};

export const messageOf = (error: unknown) =>
  typeof error === "object" &&
  error !== null &&
  "message" in error &&
  typeof error.message === "string"
    ? error.message
    : inspect(error);

export const killGroup = (pid: number) =>
  new Promise((resolve) =>
    spawn("/bin/sh", ["-c", 'kill -s KILL -- "-$1"', "sh", String(pid)], { stdio: "ignore" }).on(
      "exit",
      resolve,
    ),
  );

const runChild = (
  file: string,
  args: string[],
  options: { cwd: string; env: NodeJS.ProcessEnv },
) =>
  new Promise<{ status: number | null; stdout: string; stderr: string; error?: Error }>((resolve) =>
    execFile(
      file,
      args,
      { encoding: "utf8", maxBuffer: 1 << 28, ...options },
      (error, stdout, stderr) =>
        resolve({
          status: error ? (typeof error.code === "number" ? error.code : null) : 0,
          stdout,
          stderr,
          error: error ?? undefined,
        }),
    ),
  );

const isExecutable = (filePath: string): boolean => {
  try {
    fs.accessSync(filePath, fs.constants.X_OK);
    return fs.statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const findRepoRoot = (startDir: string): string | undefined => {
  let dir = path.resolve(startDir);
  for (;;) {
    const lakefile = path.join(dir, "lakefile.toml");
    if (fs.existsSync(lakefile)) {
      const content = fs.readFileSync(lakefile, "utf8");
      if (/^\s*name\s*=\s*"tla-lean"\s*$/m.test(content)) return dir;
    }
    const parent = path.dirname(dir);
    if (parent === dir) return undefined;
    dir = parent;
  }
};

const resolveEngine = (specDir: string): { cmd: string; prefixArgs: string[]; cwd: string } => {
  const override = process.env.TLA_LEAN;
  if (override) return { cmd: override, prefixArgs: [], cwd: specDir };

  // Prefer compiled native binary in enclosing tla-lean workspace (skill dir or cwd)
  const roots = [
    findRepoRoot(import.meta.dirname),
    findRepoRoot(process.cwd()),
    findRepoRoot(specDir),
  ].filter((r): r is string => Boolean(r));

  for (const root of roots) {
    const bin = path.join(root, ".lake", "build", "bin", "tla-lean");
    if (isExecutable(bin)) return { cmd: bin, prefixArgs: [], cwd: specDir };
  }

  // Check PATH for globally installed `tla-lean`
  const pathDirs = (process.env.PATH ?? "").split(path.delimiter).filter(Boolean);
  for (const dir of pathDirs) {
    const candidate = path.join(dir, "tla-lean");
    if (isExecutable(candidate)) return { cmd: candidate, prefixArgs: [], cwd: specDir };
  }

  // Fallback: run via `lake exe tla-lean` in the enclosing tla-lean repo
  if (roots.length > 0) {
    return { cmd: "lake", prefixArgs: ["exe", "tla-lean"], cwd: roots[0] };
  }

  throw new Error(
    "Cannot find tla-lean binary. Build it with `lake build tla-lean`, add it to PATH, or set TLA_LEAN=/path/to/tla-lean.",
  );
};

/**
 * Decode a typed TLA+ Value produced by `TlaValue.toStatechartJson` (docs/STATECHART_JSON_SPEC.md).
 * Preserves `model`, `interval`, `set`, and `function` (`tuple` | `record` | `pairs`) faithfully.
 */
export const decodeValue = (raw: unknown): Value => {
  if (typeof raw === "boolean" || typeof raw === "number" || typeof raw === "string") return raw;
  if (raw === null || raw === undefined) return { kind: "model", name: "none" };
  if (Array.isArray(raw)) return { kind: "set", members: raw.map(decodeValue) };
  if (typeof raw === "object") {
    const obj = raw as Record<string, unknown>;
    if (obj.kind === "model" && typeof obj.name === "string") {
      return { kind: "model", name: obj.name };
    }
    if (obj.kind === "interval" && typeof obj.lo === "number" && typeof obj.hi === "number") {
      return { kind: "interval", lo: obj.lo, hi: obj.hi };
    }
    if (obj.kind === "set" && Array.isArray(obj.members)) {
      return { kind: "set", members: obj.members.map(decodeValue) };
    }
    if (
      obj.kind === "function" &&
      (obj.printedAs === "tuple" || obj.printedAs === "record" || obj.printedAs === "pairs") &&
      Array.isArray(obj.keys) &&
      Array.isArray(obj.values) &&
      obj.keys.length === obj.values.length
    ) {
      return {
        kind: "function",
        printedAs: obj.printedAs,
        keys: obj.keys.map(decodeValue),
        values: obj.values.map(decodeValue),
      };
    }
    // Plain object fallback -> record
    const entries = Object.entries(obj);
    return {
      kind: "function",
      printedAs: "record",
      keys: entries.map(([k]) => k),
      values: entries.map(([, v]) => decodeValue(v)),
    };
  }
  return String(raw);
};

const decodeVars = (raw: Record<string, unknown>): Vars => {
  const out: Vars = {};
  for (const [k, v] of Object.entries(raw)) out[k] = decodeValue(v);
  return out;
};

export async function checkTlaLean(
  specFile: string,
  options: CheckOptions = {},
): Promise<TlaLeanCheckResult> {
  const resolvedSpec = path.resolve(specFile);
  if (!fs.existsSync(resolvedSpec)) {
    throw new Error(`Cannot find TLA+ spec file ${specFile}.`);
  }
  const folder = path.dirname(resolvedSpec);
  const resolvedConfig = options.configFile ? path.resolve(options.configFile) : undefined;
  if (resolvedConfig && !fs.existsSync(resolvedConfig)) {
    throw new Error(`Cannot find config file ${options.configFile}. Pass --config FILE.`);
  }

  const chartBudget = options.chartBudget ?? CHART_STATES;
  const maxStates = options.maxStates ?? RERUN_STATES;
  const engine = resolveEngine(folder);

  const args = [
    ...engine.prefixArgs,
    "check",
    resolvedSpec,
    ...(resolvedConfig ? ["--config", resolvedConfig] : []),
    "--statechart-json",
    "--chart-budget",
    String(chartBudget),
    "--max-states",
    String(maxStates),
  ];

  const r = await runChild(engine.cmd, args, { cwd: engine.cwd, env: process.env });
  if (r.status !== 0 && r.status !== 1) {
    const detail = [r.stderr.trim(), r.stdout.trim(), r.error?.message]
      .filter(Boolean)
      .join("\n");
    throw new Error(
      `tla-lean could not check ${specFile} (exit ${r.status ?? "error"}):\n${detail}`,
    );
  }

  const lines = r.stdout
    .split("\n")
    .map((l) => l.trim())
    .filter(Boolean);
  let jsonLine: string | undefined;
  const extraLog: string[] = [];
  for (let i = lines.length - 1; i >= 0; i--) {
    if (!jsonLine && lines[i].startsWith("{") && lines[i].endsWith("}")) {
      jsonLine = lines[i];
    } else {
      extraLog.unshift(lines[i]);
    }
  }
  if (!jsonLine) {
    throw new Error(
      `tla-lean exited ${r.status} on ${specFile} without emitting a --statechart-json object.\n${r.stderr.trim()}`,
    );
  }

  let payload: RawPayload;
  try {
    payload = JSON.parse(jsonLine) as RawPayload;
  } catch (error) {
    throw new Error(`Could not parse --statechart-json output from tla-lean: ${messageOf(error)}`);
  }

  const states = new Map<string, State>();
  for (const s of payload.states) {
    const vars = decodeVars(s.vars);
    const breaks: Rule[] = s.breaks.map((b) => ({ kind: b.kind, name: b.name }));
    if (s.past) {
      states.set(s.id, {
        vars,
        start: s.start,
        breaks,
        ends: s.ends.map((e) => ({ kind: e.kind, name: e.name })),
        past: true,
        excluded: Boolean(s.excluded),
      });
    } else {
      states.set(s.id, { vars, start: s.start, breaks });
    }
  }

  const steps: Step[] = [];
  const stepByKey = new Map<string, Step>();
  for (const e of payload.steps) {
    const k = `${e.from}\0${e.to}\0${e.action}`;
    let step = stepByKey.get(k);
    if (!step) {
      step = { from: e.from, to: e.to, action: e.action };
      stepByKey.set(k, step);
      steps.push(step);
    }
  }

  const graph: Graph = { states, steps };

  const resolvePath = (start: string, rawPath: RawTraceEntry[]): PathStep[] => {
    const out: PathStep[] = [];
    let cur = start;
    for (const entry of rawPath) {
      const k = `${cur}\0${entry.state}\0${entry.action}`;
      let step = stepByKey.get(k);
      if (!step) {
        step = { from: cur, to: entry.state, action: entry.action };
        stepByKey.set(k, step);
        steps.push(step);
      }
      out.push({ action: entry.action, state: entry.state, step });
      cur = entry.state;
    }
    return out;
  };

  const bugsByRule = new Map<string, RawBug>();
  for (const b of payload.bugs) bugsByRule.set(ruleKey(b.rule), b);

  const rules: Verdict[] = [];
  const properties: Property[] = [];
  for (const v of payload.verdicts) {
    const rule: Rule = { kind: v.rule.kind, name: v.rule.name };
    if (rule.kind === "property") {
      const rawBug = bugsByRule.get(ruleKey(rule));
      let lasso: Lasso | undefined;
      if (rawBug) {
        lasso = {
          start: rawBug.start,
          path: resolvePath(rawBug.start, rawBug.path),
          loop: rawBug.loop === null ? undefined : rawBug.loop,
          stutters: Boolean(rawBug.stutters),
        };
      }
      properties.push({
        rule,
        outcome: v.outcome,
        messages: undefined,
        bug: lasso,
        initialOnly: Boolean(v.initialOnly),
      });
    } else {
      rules.push({
        rule,
        outcome: v.outcome,
        messages: undefined,
      });
    }
  }

  let paths: Bug[] | undefined;
  if (payload.statesCount.overBudget) {
    paths = [];
    for (const b of payload.bugs) {
      if (b.rule.kind === "property") continue;
      paths.push({
        rule: { kind: b.rule.kind, name: b.rule.name },
        start: b.start,
        path: resolvePath(b.start, b.path),
      });
    }
  }

  const written: ConfigSection[] = (payload.writtenSections ?? []).map((key) => ({
    key,
    line: 0,
    tokens: [],
  }));

  const allLog = [
    ...(payload.log ?? []),
    ...(extraLog.length ? ["", "--- Spec output ---", ...extraLog] : []),
    ...(r.stderr.trim() ? ["", "--- tla-lean stderr ---", r.stderr.trim()] : []),
  ];

  return {
    spec: {
      module: payload.module,
      variables: payload.variables,
      invariants: payload.invariants,
      properties: payload.properties,
      deadlock: payload.deadlock,
      written,
      folder,
    },
    graph,
    paths,
    rules,
    properties,
    exit: payload.exit,
    stop: undefined,
    drawing: undefined,
    states: {
      distinct: payload.statesCount.distinct,
      initial: payload.statesCount.initial,
      complete: payload.statesCount.complete,
      cut: payload.statesCount.cut,
    },
    messages: allLog,
    provedInvariants: payload.provedInvariants ?? [],
    chartBudget: payload.statesCount.chartBudget,
    maxStates: payload.statesCount.maxStates,
  };
}
