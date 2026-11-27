#!/usr/bin/env node
import { type ChildProcess, spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { parseArgs } from "node:util";
import { killGroup, messageOf } from "./frontends/tla-lean.ts";

const USAGE = `Usage: tla-statechart SPEC.tla [--config FILE] [--view FILE] [--out DIR] [--chart-budget N] [--max-states N]

Checks SPEC.tla with tla-lean (native Lean 4 model checker, zero Java/TLC) and draws its state
graph as Mermaid. Above --chart-budget states (default 500), draws only counterexample paths.

  --config FILE       TLC config. Default: SPEC.cfg beside SPEC.tla (if present).
  --view FILE         JS/MJS/TS module exporting state(vars) and optionally step(action, from, to),
                      group(vars), colors, and title. state() returns a string (flat), an array
                      (parent states), or an object (parallel regions).
  --out DIR           Output folder for report.md, chart.mmd, and tla-lean.out. Must be new or
                      empty. Default: SPEC-chart.
  --chart-budget N    Max distinct states to draw full graph (default: 500).
  --max-states N      Max distinct states to explore before cutting off (default: 100000).

Exit code: 0 when every rule holds, 1 when a rule breaks, 2 on error, 130/143 on SIGINT/SIGTERM.`;

let stop: NodeJS.Signals | undefined;
const stopped = new Promise<void>((resolve) => {
  for (const name of ["SIGINT", "SIGTERM"] as const)
    process.on(name, () => {
      stop ??= name;
      resolve();
    });
});

let flags: {
  config?: string;
  view?: string;
  out?: string;
  "chart-budget"?: string;
  "max-states"?: string;
};
let specFile: string;
try {
  const args = parseArgs({
    allowPositionals: true,
    options: {
      config: { type: "string" },
      view: { type: "string" },
      out: { type: "string" },
      "chart-budget": { type: "string" },
      "max-states": { type: "string" },
    },
  });
  flags = args.values;
  [specFile] = args.positionals;
  if (args.positionals.length !== 1) throw new Error("Give one SPEC.tla.");
} catch (error) {
  console.error(`${messageOf(error)}\n\n${USAGE}`);
  process.exit(2);
}

const parsePositiveInt = (flag: string, value: string | undefined) => {
  if (value === undefined) return "";
  if (!/^\d+$/.test(value) || Number(value) <= 0) {
    throw new Error(`--${flag} must be a positive integer, got ${JSON.stringify(value)}.`);
  }
  return value;
};

const codeOf = (error: unknown) =>
  error instanceof Error && "code" in error ? error.code : undefined;

try {
  if (!fs.existsSync(specFile)) throw new Error(`Cannot find TLA+ spec ${specFile}.`);
  const defaultCfg = specFile.replace(/\.tla$/, ".cfg");
  const configFile = flags.config ?? (fs.existsSync(defaultCfg) ? defaultCfg : "");
  if (flags.config && !fs.existsSync(flags.config)) {
    throw new Error(`Cannot find the TLC config ${flags.config}. Pass --config FILE.`);
  }
  const chartBudget = parsePositiveInt("chart-budget", flags["chart-budget"]);
  const maxStates = parsePositiveInt("max-states", flags["max-states"]);

  const out = flags.out ?? specFile.replace(/\.tla$/, "-chart");
  let entries: string[] = [];
  let dest: string;
  try {
    entries = fs.readdirSync(out);
    dest = fs.realpathSync(out);
  } catch (error) {
    if (codeOf(error) !== "ENOENT")
      throw new Error(
        `${out} cannot be the output folder. ${messageOf(error)}. Pass --out with a new folder.`,
        { cause: error },
      );
    if (fs.lstatSync(out, { throwIfNoEntry: false }))
      throw new Error(
        `${out} cannot be the output folder. It is a broken link. Pass --out with a new folder.`,
        { cause: error },
      );
    dest = path.resolve(out);
  }
  if (entries.length)
    throw new Error(
      `${out} is not empty. It has ${entries.sort()[0]}. The command writes only to a new or empty folder. Pass --out with a new folder.`,
    );

  let base = path.dirname(dest);
  while (!fs.existsSync(base)) base = path.dirname(base);
  const stage = fs.mkdtempSync(path.join(base, `.${path.basename(dest)}.tla-statechart-`));
  const done = path.join(stage, "done");
  let tmp: string | undefined;
  let janitor: ChildProcess | undefined;
  let exitCode: number;
  try {
    tmp = fs.mkdtempSync(path.join(os.tmpdir(), "tla-statechart-"));
    const runtime = process.versions.deno
      ? [
          "run",
          "--quiet",
          "--no-prompt",
          "--allow-read",
          "--allow-write",
          "--allow-run",
          "--allow-env",
        ]
      : process.execArgv;
    const worker = spawn(
      process.execPath,
      [
        ...runtime,
        path.join(import.meta.dirname, "worker.ts"),
        stage,
        specFile,
        configFile,
        flags.view ?? "",
        chartBudget,
        maxStates,
      ],
      {
        detached: true,
        stdio: ["ignore", "inherit", "inherit"],
        env: { ...process.env, TMPDIR: tmp },
      },
    );
    janitor = spawn(
      "/bin/sh",
      [
        "-c",
        'while read -r line; do :; done; kill -s KILL -- "-$1"; rm -rf -- "$2" "$3"',
        "sh",
        String(worker.pid),
        stage,
        tmp,
      ],
      { detached: true, stdio: ["pipe", "ignore", "ignore"] },
    );
    const exited = new Promise<number>((resolve) =>
      worker.on("exit", (code) => resolve(code ?? 2)),
    );
    await Promise.race([stopped, exited]);
    await killGroup(worker.pid as number);
    const verdict = await exited;
    if (stop) {
      console.error(`${stop} stopped the check, so the command wrote nothing.`);
      exitCode = 128 + os.constants.signals[stop];
    } else if (worker.signalCode) {
      console.error(`${worker.signalCode} killed the check, so the command wrote nothing.`);
      exitCode = 2;
    } else if ((verdict === 0 || verdict === 1) && fs.existsSync(done)) {
      fs.mkdirSync(path.dirname(dest), { recursive: true });
      try {
        fs.renameSync(done, dest);
      } catch (error) {
        if (codeOf(error) !== "ENOTEMPTY" && codeOf(error) !== "EEXIST") throw error;
        throw new Error(
          `${path.join(out, fs.readdirSync(dest).sort()[0])} appeared while the check ran, so the command wrote nothing. Pass --out with a new folder.`,
          { cause: error },
        );
      }
      process.stdout.write(fs.readFileSync(path.join(dest, "report.md")));
      console.log(`\nWrote ${out}`);
      exitCode = verdict;
    } else exitCode = 2;
  } finally {
    fs.rmSync(stage, { recursive: true, force: true });
    if (tmp) fs.rmSync(tmp, { recursive: true, force: true });
    janitor?.kill("SIGKILL");
  }
  process.exit(exitCode);
} catch (error) {
  console.error(messageOf(error));
  process.exit(2);
}
