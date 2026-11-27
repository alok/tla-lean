#!/usr/bin/env node
/**
 * Differential testing & conformance harness for `tla-lean`.
 *
 * Compares `tla-lean` against BOTH:
 *   1. Local `aidenybai/tla-ts` oracle (`tla-ts-ref/packages/tla-ts/dist/cli.js`)
 *   2. Recorded TLC ground-truth transcripts in `tla-ts-ref/packages/conformance/test/tlc/`
 *      and `pstack` statechart fixtures in `tla-ts-ref/packages/tla-ts/tests/fixtures/statechart/`
 *
 * Usage:
 *   node scripts/diff_harness.mjs --suite core
 *   node scripts/diff_harness.mjs --suite conformance --limit 70
 *   node scripts/diff_harness.mjs --suite statechart
 *   node scripts/diff_harness.mjs --suite all --limit 70
 *   node scripts/diff_harness.mjs --suite core --oracle-only   # smoke-test harness vs tla-ts
 */

import { spawn } from "node:child_process";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { basename, dirname, extname, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const __dirname = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(__dirname, "..");
const DEFAULT_TLA_TS_REF = resolve(REPO_ROOT, "../tla-ts-ref");
const DEFAULT_TARGET = join(REPO_ROOT, ".lake/build/bin/tla-lean");
const DEFAULT_ORACLE = join(DEFAULT_TLA_TS_REF, "packages/tla-ts/dist/cli.js");
const CONFORMANCE_TLC_DIR = join(DEFAULT_TLA_TS_REF, "packages/conformance/test/tlc");
const STATECHART_DIR = join(DEFAULT_TLA_TS_REF, "packages/tla-ts/tests/fixtures/statechart");
const BENCHMARKS_DIR = join(DEFAULT_TLA_TS_REF, "packages/tla-ts/benchmarks");
const FIXTURES_DIR = join(REPO_ROOT, "Tests/fixtures");

// Load js-yaml from tla-ts-ref if installed (no npm deps needed in tla-lean).
let yamlLoad = null;
try {
  const req = createRequire(join(DEFAULT_TLA_TS_REF, "packages/conformance/package.json"));
  yamlLoad = req("js-yaml").load;
} catch {
  yamlLoad = null;
}

const STRATIFIED_CATEGORIES = [
  "expressions",
  "checker",
  "standard",
  "config",
  "syntax",
  "temporal",
  "cli",
];

// ---------------------------------------------------------------------------
// Argument parsing
// ---------------------------------------------------------------------------

function parseArgs(argv) {
  const opts = {
    suite: "core",
    limit: 70,
    category: null,
    target: DEFAULT_TARGET,
    oracle: DEFAULT_ORACLE,
    oracleOnly: false,
    alsoTlaTs: false,
    skipBench: false,
    extraArgs: [],
    workers: 4,
    timeoutMs: 15000,
    filter: null,
    verbose: false,
    jsonReport: null,
    compareViolationCounts: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const arg = argv[i];
    if (arg === "--suite") opts.suite = argv[++i];
    else if (arg === "--limit") opts.limit = Number(argv[++i]);
    else if (arg === "--category") opts.category = argv[++i];
    else if (arg === "--target") opts.target = resolve(argv[++i]);
    else if (arg === "--oracle") opts.oracle = resolve(argv[++i]);
    else if (arg === "--oracle-only") opts.oracleOnly = true;
    else if (arg === "--also-tla-ts") opts.alsoTlaTs = true;
    else if (arg === "--skip-bench") opts.skipBench = true;
    else if (arg === "--extra-args") opts.extraArgs = argv[++i].split(/\s+/).filter(Boolean);
    else if (arg === "--workers") opts.workers = Math.max(1, Number(argv[++i]));
    else if (arg === "--timeout") opts.timeoutMs = Number(argv[++i]);
    else if (arg === "--filter") opts.filter = argv[++i];
    else if (arg === "--verbose" || arg === "-v") opts.verbose = true;
    else if (arg === "--json-report") opts.jsonReport = resolve(argv[++i]);
    else if (arg === "--strict-violation-counts") opts.compareViolationCounts = true;
    else if (arg === "--help" || arg === "-h") {
      console.log(`Usage: node scripts/diff_harness.mjs [options]
  --suite <core|conformance|statechart|all>  Test suite to run (default: core)
  --limit <N>                                Max conformance tests (stratified, default: 70)
  --category <name>                          Filter conformance category (${STRATIFIED_CATEGORIES.join(",")})
  --target <path>                            Path to tla-lean binary (default: .lake/build/bin/tla-lean)
  --oracle <path>                            Path to tla-ts cli.js
  --oracle-only                              Run only tla-ts oracle against expected/recorded TLC transcripts
  --also-tla-ts                              Also run live tla-ts on conformance/statechart suites
  --skip-bench                               Skip Commit/Philosophers/Queue benchmarks in core suite
  --extra-args "<flags>"                     Extra flags forwarded to tla-lean (e.g. "--no-typed")
  --workers <N>                              Parallel worker pool size (default: 4)
  --timeout <ms>                             Per-run timeout in ms (default: 15000)
  --filter <substr>                          Only run test IDs containing <substr>
  --strict-violation-counts                  Also require identical gen/distinct counts on safety violations
  --json-report <file>                       Write detailed JSON report
  -v, --verbose                              Print full outputs on mismatch`);
      process.exit(0);
    } else {
      console.error(`Unknown argument: ${arg}`);
      process.exit(1);
    }
  }
  return opts;
}

// ---------------------------------------------------------------------------
// Process runner
// ---------------------------------------------------------------------------

function runCommand(command, args, cwd, timeoutMs) {
  return new Promise((resolveRun) => {
    const start = performance.now();
    const child = spawn(command, args, { cwd, stdio: ["ignore", "pipe", "pipe"] });
    const stdout = [];
    const stderr = [];
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill("SIGKILL");
    }, timeoutMs);

    child.stdout.on("data", (chunk) => stdout.push(chunk));
    child.stderr.on("data", (chunk) => stderr.push(chunk));
    child.on("error", (err) => {
      clearTimeout(timer);
      resolveRun({
        exitCode: -1,
        stdout: "",
        stderr: String(err),
        timedOut: false,
        ms: performance.now() - start,
      });
    });
    child.on("close", (code, signal) => {
      clearTimeout(timer);
      resolveRun({
        exitCode: code ?? (signal ? -1 : 0),
        stdout: Buffer.concat(stdout).toString("utf8"),
        stderr: Buffer.concat(stderr).toString("utf8"),
        timedOut,
        ms: performance.now() - start,
      });
    });
  });
}

// ---------------------------------------------------------------------------
// TLC / tla-ts / tla-lean Output Parser & Trace Validator
// ---------------------------------------------------------------------------

function exitCodeToVerdict(exitCode, combinedText) {
  if (exitCode === 0) return "ok";
  if (exitCode === 10) return "assumption-violation";
  if (exitCode === 11) return "deadlock";
  if (exitCode === 12) return "invariant-violation";
  if (exitCode === 13) return "liveness-violation";
  if (exitCode === 14) return "assert-violation";
  if (exitCode === 75 || exitCode === 76 || exitCode === 77) return "eval-error";
  if (exitCode === 150) return "parse-error";
  if (exitCode === 151) return "config-error";
  if (exitCode === 152) return "state-space-too-large";
  if (exitCode === 1) {
    if (/Parsing or semantic analysis failed|parse error|syntax error/i.test(combinedText))
      return "parse-error";
    if (/configuration file|config error/i.test(combinedText)) return "config-error";
    return "usage-error";
  }
  if (exitCode === 255) {
    if (/Parsing or semantic analysis failed/i.test(combinedText)) return "parse-error";
    if (/configuration file/i.test(combinedText)) return "config-error";
    return "eval-error";
  }
  return exitCode < 0 ? "crash" : "error";
}

function stripToolMarkers(text) {
  return text
    .replace(/@!@!@STARTMSG \d+:\d+ @!@!@\n?/g, "")
    .replace(/@!@!@ENDMSG \d+ @!@!@\n?/g, "");
}

function parseTlcOutput(exitCode, stdout, stderr, timedOut = false) {
  if (timedOut) {
    return {
      verdict: "timeout",
      exitCode: -1,
      violationName: null,
      generatedStates: null,
      distinctStates: null,
      queuedStates: null,
      depth: null,
      trace: [],
      hasStuttering: false,
      hasBackToState: false,
      traceValid: false,
      traceIssues: ["timeout"],
    };
  }
  const combinedRaw = `${stdout}\n${stderr}`;
  const clean = stripToolMarkers(combinedRaw);
  let verdict = exitCodeToVerdict(exitCode, clean);

  // Refine verdict from explicit TLC messages when present
  let violationName = null;
  const invBeh = clean.match(/Invariant (\S+) is violated\./);
  const invInit = clean.match(/Invariant (\S+) is violated by the initial state:/);
  const actProp = clean.match(/Action property (\S+) is violated\./);
  const tempProp = clean.match(/Temporal propert(?:y|ies) ([^\n]+) (?:was|were) violated\./);
  const initProp = clean.match(/Property (\S+) is violated by the initial state:/);
  const assumeFail = clean.match(/Assumption (\S+) is false\./);

  if (invInit) violationName = invInit[1];
  else if (invBeh) violationName = invBeh[1];
  else if (actProp) violationName = actProp[1];
  else if (initProp) violationName = initProp[1];
  else if (tempProp) violationName = tempProp[1].trim();
  else if (assumeFail) violationName = assumeFail[1];

  const statsMatches = [
    ...clean.matchAll(
      /(\d[\d,]*) states generated,\s*(\d[\d,]*) distinct states found(?:,\s*(-?\d[\d,]*) states left on queue)?/g,
    ),
  ];
  const lastStats = statsMatches.at(-1);
  const parseNum = (s) => (s == null ? null : Number(s.replaceAll(",", "")));
  const generatedStates = lastStats ? parseNum(lastStats[1]) : null;
  const distinctStates = lastStats ? parseNum(lastStats[2]) : null;
  const queuedStates = lastStats && lastStats[3] !== undefined ? parseNum(lastStats[3]) : null;

  const depthMatches = [
    ...clean.matchAll(/The depth of the complete state graph search is (\d+)\./g),
  ];
  const depth = depthMatches.length > 0 ? Number(depthMatches.at(-1)[1]) : null;

  // Parse trace steps (both plain `State k: <...>` and tool/recorded `2217:4 k: <...>` / `k: <...>`)
  const trace = [];
  const lines = clean.split("\n");
  let currentStep = null;
  const flushStep = () => {
    if (currentStep) {
      trace.push(currentStep);
      currentStep = null;
    }
  };
  let hasStuttering = false;
  let hasBackToState = false;

  for (const rawLine of lines) {
    const line = rawLine.replace(/^\d+:\d+\s+/, ""); // strip recorded `2217:4 ` prefix if present
    const stepMatch = /^(?:State\s+)?(\d+):\s*<([^>]+)>/.exec(line);
    if (stepMatch) {
      flushStep();
      currentStep = {
        step: Number(stepMatch[1]),
        label: stepMatch[2],
        assignments: [],
      };
      continue;
    }
    if (/^(?:State\s+)?\d+:\s*Stuttering/.test(line)) {
      flushStep();
      hasStuttering = true;
      continue;
    }
    if (/^(?:State\s+)?\d+:\s*Back to state|^Back to state \d+/.test(line)) {
      flushStep();
      hasBackToState = true;
      continue;
    }
    if (currentStep) {
      if (
        line.trim() === "" ||
        /^\d[\d,]* states generated/.test(line) ||
        /^The depth of the complete/.test(line) ||
        /^Finished /.test(line) ||
        /^Progress/.test(line) ||
        /^Error:|^Warning:/.test(line)
      ) {
        flushStep();
      } else {
        currentStep.assignments.push(line);
      }
    }
  }
  flushStep();

  // Handle initial-state violation (printed inline after "violated by the initial state:")
  if (trace.length === 0 && (invInit || initProp)) {
    const marker = invInit ? invInit[0] : initProp[0];
    const idx = clean.indexOf(marker);
    if (idx !== -1) {
      const rest = clean
        .slice(idx + marker.length)
        .split("\n")
        .slice(1);
      const assignments = [];
      for (const l of rest) {
        if (
          l.trim() === "" ||
          /^\d[\d,]* states generated/.test(l) ||
          /^Finished /.test(l) ||
          /^Progress/.test(l)
        )
          break;
        assignments.push(l);
      }
      trace.push({ step: 1, label: "Initial predicate", assignments });
    }
  }

  // Validate trace structure for violation verdicts
  const traceIssues = [];
  const needsTrace =
    verdict === "invariant-violation" ||
    verdict === "deadlock" ||
    verdict === "liveness-violation";
  if (needsTrace) {
    if (trace.length === 0) {
      traceIssues.push("missing counterexample trace");
    } else {
      for (let i = 0; i < trace.length; i++) {
        if (trace[i].step !== i + 1) {
          traceIssues.push(`non-sequential step ${trace[i].step} at index ${i}`);
          break;
        }
      }
      if (!/Initial predicate/i.test(trace[0].label)) {
        traceIssues.push(`step 1 label is "${trace[0].label}", expected Initial predicate`);
      }
      if (verdict === "liveness-violation" && !actProp && !initProp) {
        if (!hasStuttering && !hasBackToState) {
          traceIssues.push("temporal liveness counterexample missing Stuttering / Back to state");
        }
      }
    }
  }

  return {
    verdict,
    exitCode,
    violationName,
    generatedStates,
    distinctStates,
    queuedStates,
    depth,
    trace,
    hasStuttering,
    hasBackToState,
    traceValid: traceIssues.length === 0,
    traceIssues,
  };
}

// ---------------------------------------------------------------------------
// DOT graph parser (for -dump dot,actionlabels parity in statechart suite)
// ---------------------------------------------------------------------------

function parseDotStats(dotText) {
  const nodes = new Set();
  const edges = [];
  for (const line of dotText.split("\n")) {
    const edgeMatch = /^(-?\d+)\s*->\s*(-?\d+)\s*\[.*label="([^"]*)"/.exec(line.trim());
    if (edgeMatch) {
      edges.push({ from: edgeMatch[1], to: edgeMatch[2], label: edgeMatch[3] });
      continue;
    }
    const nodeMatch = /^(-?\d+)\s*\[label=/.exec(line.trim());
    if (nodeMatch) {
      nodes.add(nodeMatch[1]);
    }
  }
  const labels = [...new Set(edges.map((e) => e.label))].sort();
  return { nodeCount: nodes.size, edgeCount: edges.length, labels };
}

// ---------------------------------------------------------------------------
// Conformance .tla test parser (mirrors packages/conformance/scripts/test-file.ts)
// ---------------------------------------------------------------------------

const HEADER_RE = /^\(\*---\n([\s\S]*?\n)---\*\)\n/;
const RECORDING_RE = /\n\(\*--- recorded\n([\s\S]*?\n)---\*\)\n$/;
const MODULE_END_RE = /^={4,}[ \t]*$/gm;
const CONF_STATE = "conformance_state";

const EXPRESSION_CONTEXTS = [
  { name: "assume", appended: "ASSUME Test", config: "" },
  {
    name: "init",
    appended: `VARIABLE ${CONF_STATE}\nInit == ${CONF_STATE} = Test\nNext == UNCHANGED ${CONF_STATE}\nInv == ${CONF_STATE}`,
    config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
  },
  {
    name: "next",
    appended: `VARIABLE ${CONF_STATE}\nInit == ${CONF_STATE} = TRUE\nNext == ${CONF_STATE}' = Test\nInv == ${CONF_STATE}`,
    config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
  },
  {
    name: "invariant",
    appended: `VARIABLE ${CONF_STATE}\nInit == ${CONF_STATE} = TRUE\nNext == UNCHANGED ${CONF_STATE}\nInv == ${CONF_STATE} /\\ Test`,
    config: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
  },
  {
    name: "property",
    appended: `VARIABLE ${CONF_STATE}\nSpec == ${CONF_STATE} = TRUE /\\ [][UNCHANGED ${CONF_STATE}]_${CONF_STATE}\nProp == [](${CONF_STATE} /\\ Test)`,
    config: "SPECIFICATION Spec\nPROPERTY Prop\n",
  },
];

function appendToModule(source, text) {
  const matches = [...source.matchAll(MODULE_END_RE)];
  const last = matches.at(-1);
  if (!last || last.index === undefined) throw new Error("Module has no ==== end line");
  return `${source.slice(0, last.index)}${text}\n${source.slice(last.index)}`;
}

function parseConformanceFile(filePath) {
  const text = readFileSync(filePath, "utf8");
  const header = HEADER_RE.exec(text);
  if (!header) return null;
  if (!yamlLoad) {
    throw new Error("js-yaml not found in tla-ts-ref/packages/conformance/node_modules");
  }
  const recording = RECORDING_RE.exec(text);
  const metadata = yamlLoad(header[1]);
  const recordings = recording ? yamlLoad(recording[1]) : null;
  const source = `${(recording ? text.slice(0, recording.index) : text).trimEnd()}\n`;
  const id = relative(CONFORMANCE_TLC_DIR, filePath).replace(/\.tla$/, "");
  return {
    id,
    path: filePath,
    fileName: basename(filePath),
    moduleName: basename(filePath, extname(filePath)),
    metadata,
    source,
    recordings,
  };
}

function getConformanceContexts(test) {
  if (test.metadata?.flags?.includes("expression")) {
    return EXPRESSION_CONTEXTS.filter(
      (ctx) => !test.metadata.contexts || test.metadata.contexts.includes(ctx.name),
    ).map((ctx) => ({
      name: ctx.name,
      source: appendToModule(test.source, ctx.appended),
      config: `${ctx.config}${test.metadata.config ?? ""}`,
    }));
  }
  return [{ name: "model", source: test.source, config: test.metadata?.config ?? "" }];
}

function walkTlaFiles(dir) {
  const out = [];
  if (!existsSync(dir)) return out;
  for (const entry of readdirSync(dir).sort()) {
    const full = join(dir, entry);
    const st = statSync(full);
    if (st.isDirectory()) out.push(...walkTlaFiles(full));
    else if (entry.endsWith(".tla")) out.push(full);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Comparison logic
// ---------------------------------------------------------------------------

function compareResults(expected, actual, { isStateSpaceRelevant = true, compareViolationCounts = false } = {}) {
  const diffs = [];
  if (actual.verdict !== expected.verdict) {
    diffs.push(`verdict: expected ${expected.verdict} (exit ${expected.exitCode}), got ${actual.verdict} (exit ${actual.exitCode})`);
  }
  if (expected.violationName && actual.violationName && expected.violationName !== actual.violationName) {
    diffs.push(`violationName: expected ${expected.violationName}, got ${actual.violationName}`);
  }
  const checkCounts =
    isStateSpaceRelevant &&
    (expected.verdict === "ok" ||
      expected.verdict === "deadlock" ||
      expected.verdict === "liveness-violation" ||
      compareViolationCounts);

  if (checkCounts) {
    if (expected.generatedStates !== null && actual.generatedStates !== expected.generatedStates) {
      diffs.push(`generated: expected ${expected.generatedStates}, got ${actual.generatedStates}`);
    }
    if (expected.distinctStates !== null && actual.distinctStates !== expected.distinctStates) {
      diffs.push(`distinct: expected ${expected.distinctStates}, got ${actual.distinctStates}`);
    }
    if (expected.depth !== null && actual.depth !== expected.depth) {
      diffs.push(`depth: expected ${expected.depth}, got ${actual.depth}`);
    }
  }
  if (expected.verdict === "invariant-violation" && expected.trace.length > 0) {
    if (actual.trace.length !== expected.trace.length) {
      diffs.push(`traceLen: expected ${expected.trace.length}, got ${actual.trace.length}`);
    }
  }
  if (!actual.traceValid) {
    diffs.push(`invalid trace: ${actual.traceIssues.join("; ")}`);
  }
  return diffs;
}

// ---------------------------------------------------------------------------
// Suite builders
// ---------------------------------------------------------------------------

function buildCoreSuite(skipBench) {
  const cases = [
    { id: "core/Counter", spec: join(FIXTURES_DIR, "Counter.tla"), cfg: join(FIXTURES_DIR, "Counter.cfg"), expectedVerdict: "invariant-violation" },
    { id: "core/DieHard", spec: join(FIXTURES_DIR, "DieHard.tla"), cfg: join(FIXTURES_DIR, "DieHard.cfg"), expectedVerdict: "invariant-violation" },
    { id: "core/TwoPhase", spec: join(FIXTURES_DIR, "TwoPhase.tla"), cfg: join(FIXTURES_DIR, "TwoPhase.cfg"), expectedVerdict: "ok" },
    { id: "core/Peterson", spec: join(FIXTURES_DIR, "Peterson.tla"), cfg: join(FIXTURES_DIR, "Peterson.cfg"), expectedVerdict: "ok" },
    { id: "core/Bakery", spec: join(FIXTURES_DIR, "Bakery.tla"), cfg: join(FIXTURES_DIR, "Bakery.cfg"), expectedVerdict: "ok" },
    { id: "core/MutexBuggy", spec: join(FIXTURES_DIR, "Mutex.tla"), cfg: join(FIXTURES_DIR, "Mutex.cfg"), expectedVerdict: "invariant-violation" },
    { id: "core/MutexSafe", spec: join(FIXTURES_DIR, "Mutex.tla"), cfg: join(FIXTURES_DIR, "MutexSafe.cfg"), expectedVerdict: "ok" },
    { id: "core/Deadlock", spec: join(FIXTURES_DIR, "Deadlock.tla"), cfg: join(FIXTURES_DIR, "Deadlock.cfg"), expectedVerdict: "deadlock" },
    { id: "core/DeadlockOff", spec: join(FIXTURES_DIR, "Deadlock.tla"), cfg: join(FIXTURES_DIR, "DeadlockOff.cfg"), expectedVerdict: "ok" },
    { id: "core/LivenessFairness", spec: join(FIXTURES_DIR, "LivenessFairness.tla"), cfg: join(FIXTURES_DIR, "LivenessFairness.cfg"), expectedVerdict: "ok" },
    { id: "core/LivenessFail", spec: join(FIXTURES_DIR, "LivenessFairness.tla"), cfg: join(FIXTURES_DIR, "LivenessFail.cfg"), expectedVerdict: "liveness-violation" },
    { id: "core/Symmetry", spec: join(FIXTURES_DIR, "SymmetryView.tla"), cfg: join(FIXTURES_DIR, "SymmetryView.cfg"), expectedVerdict: "ok" },
    { id: "core/View", spec: join(FIXTURES_DIR, "SymmetryView.tla"), cfg: join(FIXTURES_DIR, "ViewOnly.cfg"), expectedVerdict: "ok" },
    { id: "core/Constraints", spec: join(FIXTURES_DIR, "Constraints.tla"), cfg: join(FIXTURES_DIR, "Constraints.cfg"), expectedVerdict: "ok" },
    { id: "core/StdModules", spec: join(FIXTURES_DIR, "StdModules.tla"), cfg: join(FIXTURES_DIR, "StdModules.cfg"), expectedVerdict: "ok" },
    { id: "core/AssumeFail", spec: join(FIXTURES_DIR, "AssumeFail.tla"), cfg: join(FIXTURES_DIR, "AssumeFail.cfg"), expectedVerdict: "assumption-violation" },
    { id: "core/ParseError", spec: join(FIXTURES_DIR, "ParseError.tla"), cfg: join(FIXTURES_DIR, "ParseError.cfg"), expectedVerdict: "parse-error" },
    { id: "core/ConfigError", spec: join(FIXTURES_DIR, "ConfigError.tla"), cfg: join(FIXTURES_DIR, "ConfigError.cfg"), expectedVerdict: "config-error" },
  ];
  if (!skipBench && existsSync(BENCHMARKS_DIR)) {
    cases.push(
      { id: "core/bench-Queue", spec: join(BENCHMARKS_DIR, "queue/Queue.tla"), cfg: join(BENCHMARKS_DIR, "queue/Queue.cfg"), expectedVerdict: "ok" },
      { id: "core/bench-Philosophers", spec: join(BENCHMARKS_DIR, "philosophers/Philosophers.tla"), cfg: join(BENCHMARKS_DIR, "philosophers/Philosophers.cfg"), expectedVerdict: "ok" },
      { id: "core/bench-Commit", spec: join(BENCHMARKS_DIR, "commit/Commit.tla"), cfg: join(BENCHMARKS_DIR, "commit/Commit.cfg"), expectedVerdict: "ok" },
    );
  }
  return cases;
}

function buildConformanceSuite(limit, categoryFilter) {
  const categories = categoryFilter ? [categoryFilter] : STRATIFIED_CATEGORIES;
  const perCategory = Math.max(1, Math.ceil(limit / categories.length));
  const selected = [];

  for (const cat of categories) {
    const dir = join(CONFORMANCE_TLC_DIR, cat);
    const files = walkTlaFiles(dir);
    // Filter to valid recorded tests (skip plain fixture modules without metadata)
    const parsed = [];
    for (const f of files) {
      const test = parseConformanceFile(f);
      if (test && test.recordings) parsed.push(test);
    }
    if (parsed.length === 0) continue;
    // Deterministic evenly-spaced stratified stride across the sorted category
    const count = Math.min(perCategory, parsed.length);
    const step = parsed.length / count;
    for (let i = 0; i < count; i++) {
      const test = parsed[Math.floor(i * step)];
      const contexts = getConformanceContexts(test);
      // Use the first context (or "model") to stay within `--limit`
      const ctx = contexts[0];
      const rec =
        test.metadata?.correct?.[ctx.name] ??
        test.metadata?.correct?.all ??
        test.recordings[ctx.name] ??
        test.recordings.all;
      if (!rec) continue;
      selected.push({
        id: `conformance/${test.id}${ctx.name === "model" ? "" : `#${ctx.name}`}`,
        test,
        ctx,
        recording: rec,
      });
    }
  }
  return selected.slice(0, limit);
}

function buildStatechartSuite() {
  if (!existsSync(STATECHART_DIR)) return [];
  const specs = readdirSync(STATECHART_DIR, { withFileTypes: true })
    .filter((e) => e.isDirectory())
    .map((e) => e.name)
    .sort();
  const cases = [];
  for (const spec of specs) {
    const callsPath = join(STATECHART_DIR, spec, "calls.json");
    if (!existsSync(callsPath)) continue;
    const calls = JSON.parse(readFileSync(callsPath, "utf8"));
    calls.forEach((call, index) => {
      // Only include tlc2.TLC calls (skip tla2sany.xml.XMLExporter Java XML calls)
      if (!call.args.includes("tlc2.TLC")) return;
      const outPath = join(STATECHART_DIR, spec, `${index}.out`);
      const dotPath = join(STATECHART_DIR, spec, `${index}.dot`);
      cases.push({
        id: `statechart/${spec}#call${index}`,
        spec,
        call,
        index,
        expectedOut: existsSync(outPath) ? readFileSync(outPath, "utf8") : "",
        expectedDot: existsSync(dotPath) ? readFileSync(dotPath, "utf8") : null,
      });
    });
  }
  return cases;
}

// ---------------------------------------------------------------------------
// Executors
// ---------------------------------------------------------------------------

const DETERMINISTIC_TLC_FLAGS = [
  "-tool",
  "-workers",
  "1",
  "-fp",
  "0",
  "-seed",
  "4",
  "-lncheck",
  "final",
  "-noGenerateSpecTE",
];

async function runCoreCase(c, opts) {
  const dir = dirname(c.spec);
  const specFile = basename(c.spec);
  const cfgFile = basename(c.cfg);
  const baseArgs = [...DETERMINISTIC_TLC_FLAGS, "-config", cfgFile, specFile];

  const oracleRun = await runCommand(
    process.execPath,
    ["--max-old-space-size=4096", opts.oracle, ...baseArgs],
    dir,
    opts.timeoutMs,
  );
  const oracleParsed = parseTlcOutput(oracleRun.exitCode, oracleRun.stdout, oracleRun.stderr, oracleRun.timedOut);

  if (opts.oracleOnly) {
    const diffs = [];
    if (c.expectedVerdict && oracleParsed.verdict !== c.expectedVerdict) {
      diffs.push(`oracle verdict: expected ${c.expectedVerdict}, got ${oracleParsed.verdict} (exit ${oracleRun.exitCode})`);
    }
    if (!oracleParsed.traceValid) {
      diffs.push(`oracle trace invalid: ${oracleParsed.traceIssues.join("; ")}`);
    }
    return {
      id: c.id,
      pass: diffs.length === 0,
      diffs,
      oracle: oracleParsed,
      target: null,
      oracleMs: oracleRun.ms,
      targetMs: null,
      rawOracle: oracleRun,
    };
  }

  const targetRun = await runCommand(opts.target, [...opts.extraArgs, ...baseArgs], dir, opts.timeoutMs);
  const targetParsed = parseTlcOutput(targetRun.exitCode, targetRun.stdout, targetRun.stderr, targetRun.timedOut);
  const diffs = compareResults(oracleParsed, targetParsed, {
    isStateSpaceRelevant: true,
    compareViolationCounts: opts.compareViolationCounts,
  });

  return {
    id: c.id,
    pass: diffs.length === 0,
    diffs,
    oracle: oracleParsed,
    target: targetParsed,
    oracleMs: oracleRun.ms,
    targetMs: targetRun.ms,
    rawOracle: oracleRun,
    rawTarget: targetRun,
  };
}

async function runConformanceCase(c, opts) {
  const tmp = realpathSync(mkdtempSync(join(tmpdir(), "tla-lean-conf-")));
  try {
    for (const inc of c.test.metadata?.includes ?? []) {
      const dst = join(tmp, inc);
      mkdirSync(dirname(dst), { recursive: true });
      cpSync(join(dirname(c.test.path), inc), dst, { recursive: true });
    }
    const cfgName = `${c.test.moduleName}.cfg`;
    writeFileSync(join(tmp, c.test.fileName), c.ctx.source);
    writeFileSync(join(tmp, cfgName), c.ctx.config);

    const extraTestArgs = c.test.metadata?.args ?? [];
    const hasCustomConfig = extraTestArgs.includes("-config");
    const tlcArgs = [
      ...(c.test.metadata?.flags?.includes("exit-only") ? [] : ["-tool"]),
      "-workers",
      "1",
      "-fp",
      "0",
      "-seed",
      "4",
      "-lncheck",
      "final",
      "-noGenerateSpecTE",
      "-metadir",
      join(tmp, ".meta"),
      ...extraTestArgs,
      ...(hasCustomConfig ? [] : ["-config", cfgName]),
      c.test.fileName,
    ];

    const recordedParsed = parseTlcOutput(c.recording.exit, c.recording.transcript ?? "", "", false);
    const isStateSpaceRelevant = c.ctx.name === "model";

    if (opts.oracleOnly) {
      const oracleRun = await runCommand(
        process.execPath,
        ["--stack-size=8000", "--max-old-space-size=2048", opts.oracle, ...tlcArgs],
        tmp,
        opts.timeoutMs,
      );
      const oracleParsed = parseTlcOutput(oracleRun.exitCode, oracleRun.stdout, oracleRun.stderr, oracleRun.timedOut);
      const diffs = compareResults(recordedParsed, oracleParsed, {
        isStateSpaceRelevant,
        compareViolationCounts: opts.compareViolationCounts,
      });
      return {
        id: c.id,
        pass: diffs.length === 0,
        diffs,
        oracle: recordedParsed,
        target: oracleParsed,
        oracleMs: 0,
        targetMs: oracleRun.ms,
        rawTarget: oracleRun,
      };
    }

    const targetRun = await runCommand(opts.target, [...opts.extraArgs, ...tlcArgs], tmp, opts.timeoutMs);
    const targetParsed = parseTlcOutput(targetRun.exitCode, targetRun.stdout, targetRun.stderr, targetRun.timedOut);
    const diffs = compareResults(recordedParsed, targetParsed, {
      isStateSpaceRelevant,
      compareViolationCounts: opts.compareViolationCounts,
    });

    let oracleMs = null;
    if (opts.alsoTlaTs) {
      const oracleRun = await runCommand(
        process.execPath,
        ["--stack-size=8000", "--max-old-space-size=2048", opts.oracle, ...tlcArgs],
        tmp,
        opts.timeoutMs,
      );
      oracleMs = oracleRun.ms;
      const oracleParsed = parseTlcOutput(oracleRun.exitCode, oracleRun.stdout, oracleRun.stderr, oracleRun.timedOut);
      const oracleDiffs = compareResults(oracleParsed, targetParsed, {
        isStateSpaceRelevant,
        compareViolationCounts: opts.compareViolationCounts,
      });
      for (const d of oracleDiffs) {
        if (!diffs.includes(d)) diffs.push(`(vs tla-ts) ${d}`);
      }
    }

    return {
      id: c.id,
      pass: diffs.length === 0,
      diffs,
      oracle: recordedParsed,
      target: targetParsed,
      oracleMs,
      targetMs: targetRun.ms,
      rawTarget: targetRun,
    };
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
}

async function runStatechartCase(c, opts) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), "tla-lean-sc-")));
  try {
    const specFolder = join(root, "spec");
    const workFolder = join(root, "work");
    cpSync(join(STATECHART_DIR, c.spec, "spec"), specFolder, { recursive: true });
    mkdirSync(workFolder);
    const recWork = join(STATECHART_DIR, c.spec, "work");
    if (existsSync(recWork)) cpSync(recWork, workFolder, { recursive: true });

    const args = c.call.args.map((a) =>
      a
        .replaceAll("{jar}", "/lib/tla2tools.jar")
        .replaceAll("{spec}", specFolder)
        .replaceAll("{work}", workFolder),
    );
    const tmpProp = args.find((a) => a.startsWith("-Djava.io.tmpdir="));
    if (tmpProp) mkdirSync(tmpProp.slice("-Djava.io.tmpdir=".length), { recursive: true });

    const recordedParsed = parseTlcOutput(c.call.status, c.expectedOut, "", false);

    // Determine dump dot path if `-dump dot... <path>` is present
    const dumpIdx = args.indexOf("-dump");
    const dotOutputPath = dumpIdx !== -1 ? `${args[dumpIdx + 2]}.dot` : null;

    const runTarget = async (cmd, cmdArgs) => {
      if (dotOutputPath && existsSync(dotOutputPath)) rmSync(dotOutputPath, { force: true });
      const res = await runCommand(cmd, cmdArgs, workFolder, opts.timeoutMs);
      const parsed = parseTlcOutput(res.exitCode, res.stdout, res.stderr, res.timedOut);
      const dotText = dotOutputPath && existsSync(dotOutputPath) ? readFileSync(dotOutputPath, "utf8") : null;
      return { res, parsed, dotText };
    };

    const runResult = opts.oracleOnly
      ? await runTarget(process.execPath, [opts.oracle, ...args])
      : await runTarget(opts.target, [...opts.extraArgs, ...args]);

    const diffs = compareResults(recordedParsed, runResult.parsed, {
      isStateSpaceRelevant: true,
      compareViolationCounts: opts.compareViolationCounts,
    });

    if (c.expectedDot !== null) {
      if (runResult.dotText === null) {
        diffs.push(`missing DOT dump at ${basename(dotOutputPath)}`);
      } else {
        const expDot = parseDotStats(c.expectedDot);
        const actDot = parseDotStats(runResult.dotText);
        if (expDot.nodeCount !== actDot.nodeCount) {
          diffs.push(`dot nodes: expected ${expDot.nodeCount}, got ${actDot.nodeCount}`);
        }
        if (expDot.edgeCount !== actDot.edgeCount) {
          diffs.push(`dot edges: expected ${expDot.edgeCount}, got ${actDot.edgeCount}`);
        }
        if (expDot.labels.join(",") !== actDot.labels.join(",")) {
          diffs.push(`dot action labels: expected [${expDot.labels}], got [${actDot.labels}]`);
        }
      }
    }

    return {
      id: c.id,
      pass: diffs.length === 0,
      diffs,
      oracle: recordedParsed,
      target: runResult.parsed,
      oracleMs: null,
      targetMs: runResult.res.ms,
      rawTarget: runResult.res,
    };
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

// ---------------------------------------------------------------------------
// Concurrent pool & Main
// ---------------------------------------------------------------------------

async function runPool(items, concurrency, worker) {
  const results = new Array(items.length);
  let next = 0;
  await Promise.all(
    Array.from({ length: Math.min(concurrency, items.length) }, async () => {
      while (next < items.length) {
        const idx = next++;
        results[idx] = await worker(items[idx], idx);
      }
    }),
  );
  return results;
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));

  if (!opts.oracleOnly && !existsSync(opts.target)) {
    console.error(`Target binary not found: ${opts.target}\nBuild first with \`lake build\`, or pass --oracle-only to smoke-test against tla-ts.`);
    process.exit(1);
  }
  if (!existsSync(opts.oracle)) {
    console.error(`Oracle tla-ts CLI not found: ${opts.oracle}`);
    process.exit(1);
  }

  const tasks = [];
  if (opts.suite === "core" || opts.suite === "all") {
    for (const c of buildCoreSuite(opts.skipBench)) {
      tasks.push({ kind: "core", item: c });
    }
  }
  if (opts.suite === "conformance" || opts.suite === "all") {
    for (const c of buildConformanceSuite(opts.limit, opts.category)) {
      tasks.push({ kind: "conformance", item: c });
    }
  }
  if (opts.suite === "statechart" || opts.suite === "all") {
    for (const c of buildStatechartSuite()) {
      tasks.push({ kind: "statechart", item: c });
    }
  }

  const filtered = opts.filter
    ? tasks.filter((t) => t.item.id.includes(opts.filter))
    : tasks;

  if (filtered.length === 0) {
    console.error(`No tests matched suite=${opts.suite} filter=${opts.filter ?? ""}`);
    process.exit(1);
  }

  const modeLabel = opts.oracleOnly
    ? "ORACLE-ONLY (tla-ts vs expected/recorded TLC)"
    : `DIFF (${basename(opts.target)} vs tla-ts/TLC)`;
  console.log(`Running ${filtered.length} tests [${modeLabel}], suite=${opts.suite}, workers=${opts.workers}`);

  const startedAt = performance.now();
  const results = await runPool(filtered, opts.workers, async (task) => {
    const res =
      task.kind === "core"
        ? await runCoreCase(task.item, opts)
        : task.kind === "conformance"
          ? await runConformanceCase(task.item, opts)
          : await runStatechartCase(task.item, opts);

    const status = res.pass ? "PASS" : "FAIL";
    const info = res.target ?? res.oracle;
    const counts =
      info && info.distinctStates !== null
        ? ` gen=${info.generatedStates} dist=${info.distinctStates} d=${info.depth}`
        : "";
    const timing =
      res.targetMs !== null && res.oracleMs !== null && res.oracleMs > 0
        ? ` [lean=${Math.round(res.targetMs)}ms vs ts=${Math.round(res.oracleMs)}ms]`
        : ` [${Math.round(res.targetMs ?? res.oracleMs ?? 0)}ms]`;
    console.log(
      `  ${status} ${res.id.padEnd(56)} ${(info?.verdict ?? "").padEnd(20)}${counts}${timing}${res.pass ? "" : `\n       -> ${res.diffs.join(" | ")}`}`,
    );
    if (!res.pass && opts.verbose) {
      if (res.rawTarget) {
        console.log(`       --- target stdout (exit ${res.rawTarget.exitCode}) ---\n${res.rawTarget.stdout.slice(0, 1200)}`);
        if (res.rawTarget.stderr) console.log(`       --- target stderr ---\n${res.rawTarget.stderr.slice(0, 600)}`);
      }
      if (res.rawOracle) {
        console.log(`       --- oracle stdout (exit ${res.rawOracle.exitCode}) ---\n${res.rawOracle.stdout.slice(0, 1200)}`);
      }
    }
    return res;
  });

  const elapsed = ((performance.now() - startedAt) / 1000).toFixed(2);
  const passed = results.filter((r) => r.pass).length;
  const failed = results.length - passed;

  // Per-suite / category breakdown
  const groups = new Map();
  for (const r of results) {
    const parts = r.id.split("/");
    const g = parts[0] === "conformance" ? `${parts[0]}/${parts[1]}` : parts[0];
    const entry = groups.get(g) ?? { pass: 0, total: 0 };
    entry.total++;
    if (r.pass) entry.pass++;
    groups.set(g, entry);
  }
  console.log("\nSummary:");
  for (const [g, { pass, total }] of [...groups.entries()].sort()) {
    console.log(`  ${g.padEnd(32)} ${String(pass).padStart(4)}/${total}`);
  }
  console.log(`\nTotal: ${passed}/${results.length} passed, ${failed} failed in ${elapsed}s`);

  if (opts.jsonReport) {
    const clean = results.map(({ rawOracle, rawTarget, ...rest }) => rest);
    writeFileSync(opts.jsonReport, `${JSON.stringify({ mode: modeLabel, suite: opts.suite, passed, failed, elapsedSeconds: Number(elapsed), results: clean }, null, 2)}\n`);
    console.log(`Wrote report to ${opts.jsonReport}`);
  }

  process.exit(failed === 0 ? 0 : 1);
}

main();
