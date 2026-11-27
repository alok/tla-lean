import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";

const skillScripts = path.resolve(import.meta.dirname, "..");
const cli = path.join(skillScripts, "tla-statechart");

const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "tla-statechart-smoke-"));
try {
  // 1. Write a dummy TLA+ spec & cfg
  const specFile = path.join(tmp, "MiniLock.tla");
  const cfgFile = path.join(tmp, "MiniLock.cfg");
  fs.writeFileSync(specFile, "---- MODULE MiniLock ----\n====\n");
  fs.writeFileSync(cfgFile, "INIT Init\nNEXT Next\nINVARIANT Safe\n");

  // 2. Write a pstack-compatible --view module exercising 1-indexed tuples, sets, models, regions
  const viewFile = path.join(tmp, "MiniLock.view.mjs");
  fs.writeFileSync(
    viewFile,
    `export const title = "MiniLock Verification";
export const state = (v) => ({
  Lock: v.holder === "none" ? "Free" : "Held by " + v.holder,
  Workers: "p1=" + v.pc[1] + ", p2=" + v.pc[2],
});
export const step = (action, from, to) => {
  if (action === "Done") return null;
  if (action === "Acquire1") return "p1 acquires lock";
  if (action === "Breach2") return "p2 enters without lock";
  return action;
};
export const group = (v) => (v.holder === "none" ? "idle" : "active");
export const colors = { idle: "teal", active: "blue" };
`,
  );

  // 3. Mock tla-lean binary emitting exact docs/STATECHART_JSON_SPEC.md v1 JSON
  const mockBin = path.join(tmp, "mock-tla-lean");
  const payload = {
    schemaVersion: 1,
    module: "MiniLock",
    variables: ["holder", "pc", "waiters"],
    invariants: ["Safe"],
    properties: ["EventuallyDone"],
    deadlock: true,
    deadlockName: "NoDeadlock",
    writtenSections: ["INIT", "NEXT", "CONSTRAINT"],
    provedInvariants: [],
    statesCount: {
      distinct: 3,
      initial: 1,
      complete: true,
      cut: false,
      overBudget: false,
      chartBudget: 500,
      maxStates: 100000,
    },
    exit: 1,
    states: [
      {
        id: "0",
        vars: {
          holder: { kind: "model", name: "none" },
          pc: { kind: "function", printedAs: "tuple", keys: [1, 2], values: ["idle", "idle"] },
          waiters: { kind: "set", members: [] },
        },
        start: true,
        past: false,
        excluded: false,
        breaks: [],
        ends: [],
      },
      {
        id: "1",
        vars: {
          holder: { kind: "model", name: "p1" },
          pc: { kind: "function", printedAs: "tuple", keys: [1, 2], values: ["crit", "idle"] },
          waiters: { kind: "set", members: [{ kind: "model", name: "p2" }] },
        },
        start: false,
        past: false,
        excluded: false,
        breaks: [],
        ends: [],
      },
      {
        id: "2",
        vars: {
          holder: { kind: "model", name: "p1" },
          pc: { kind: "function", printedAs: "tuple", keys: [1, 2], values: ["crit", "crit"] },
          waiters: { kind: "set", members: [] },
        },
        start: false,
        past: false,
        excluded: false,
        breaks: [{ kind: "invariant", name: "Safe" }],
        ends: [],
      },
    ],
    steps: [
      { from: "0", to: "1", action: "Acquire1" },
      { from: "1", to: "2", action: "Breach2" },
      { from: "2", to: "2", action: "Done" },
    ],
    verdicts: [
      { rule: { kind: "invariant", name: "Safe" }, outcome: "broken", initialOnly: false, proved: false },
      { rule: { kind: "deadlock", name: "NoDeadlock" }, outcome: "holds", initialOnly: false, proved: false },
      { rule: { kind: "property", name: "EventuallyDone" }, outcome: "holds", initialOnly: false, proved: false },
    ],
    bugs: [
      {
        rule: { kind: "invariant", name: "Safe" },
        start: "0",
        path: [
          { action: "Acquire1", state: "1" },
          { action: "Breach2", state: "2" },
        ],
        stutters: false,
      },
    ],
    log: [
      "tla-lean explored 3 distinct state(s), 1 initial state(s), 3 transition(s).",
      "INVARIANT Safe: BROKEN in 2 step(s)",
    ],
  };

  fs.writeFileSync(
    mockBin,
    `#!/usr/bin/env node
console.log(${JSON.stringify(JSON.stringify(payload))});
process.exit(1);
`,
    { mode: 0o755 },
  );

  // 4. Execute the skill wrapper end-to-end (expect exit code 1 because Safe breaks)
  const outDir = path.join(tmp, "out-chart");
  let exitCode = 0;
  try {
    execFileSync(cli, [specFile, "--config", cfgFile, "--view", viewFile, "--out", outDir], {
      env: { ...process.env, TLA_LEAN: mockBin },
      encoding: "utf8",
    });
  } catch (err: unknown) {
    const e = err as { status?: number; stderr?: string };
    exitCode = e.status ?? 2;
    if (exitCode !== 1) throw new Error(`Expected exit 1, got ${exitCode}: ${e.stderr ?? ""}`);
  }
  assert.equal(exitCode, 1, "CLI must exit 1 when an invariant breaks");

  const report = fs.readFileSync(path.join(outDir, "report.md"), "utf8");
  const chart = fs.readFileSync(path.join(outDir, "chart.mmd"), "utf8");
  const log = fs.readFileSync(path.join(outDir, "tla-lean.out"), "utf8");

  assert.match(report, /# MiniLock/);
  assert.match(report, /## Safe breaks/);
  assert.match(report, /p1 acquires lock/);
  assert.match(report, /p2 enters without lock/);
  assert.match(report, /p1=crit, p2=crit/, "1-indexed tuple v.pc[1]/v.pc[2] must project faithfully");
  assert.match(report, /## Rules that hold/);
  assert.match(report, /NoDeadlock/);
  assert.match(chart, /stateDiagram-v2/);
  assert.match(chart, /MiniLock Verification/);
  assert.match(chart, /breaks/);
  assert.match(log, /tla-lean explored 3 distinct state/);

  // 5. Verify over-budget with zero bugs omits chart.mmd cleanly and exits 0
  const cleanOverBudget = {
    ...payload,
    statesCount: { ...payload.statesCount, distinct: 1200, overBudget: true },
    exit: 0,
    states: [],
    steps: [],
    verdicts: [
      { rule: { kind: "invariant", name: "Safe" }, outcome: "holds", initialOnly: false, proved: false },
    ],
    bugs: [],
  };
  const mockClean = path.join(tmp, "mock-tla-lean-clean");
  fs.writeFileSync(
    mockClean,
    `#!/usr/bin/env node
console.log(${JSON.stringify(JSON.stringify(cleanOverBudget))});
process.exit(0);
`,
    { mode: 0o755 },
  );
  const outClean = path.join(tmp, "out-over-budget");
  execFileSync(cli, [specFile, "--config", cfgFile, "--out", outClean], {
    env: { ...process.env, TLA_LEAN: mockClean },
    encoding: "utf8",
  });
  assert.equal(fs.existsSync(path.join(outClean, "chart.mmd")), false, "over-budget clean run writes no chart.mmd");
  const cleanReport = fs.readFileSync(path.join(outClean, "report.md"), "utf8");
  assert.match(cleanReport, /1,200 states/);
  assert.match(cleanReport, /wrote no chart\.mmd/);

  // 6. If the compiled native tla-lean binary exists in this repo, run a real live check too!
  const repoRoot = path.resolve(skillScripts, "..", "..", "..", "..");
  const realBin = path.join(repoRoot, ".lake", "build", "bin", "tla-lean");
  const dieHardSpec = path.join(repoRoot, "bench", "specs", "DieHard.tla");
  const dieHardCfg = path.join(repoRoot, "bench", "specs", "DieHard.cfg");
  if (fs.existsSync(realBin) && fs.existsSync(dieHardSpec) && fs.existsSync(dieHardCfg)) {
    const outLive = path.join(tmp, "out-live-diehard");
    let liveExit = 0;
    try {
      execFileSync(cli, [dieHardSpec, "--config", dieHardCfg, "--out", outLive], {
        env: { ...process.env, TLA_LEAN: realBin },
        encoding: "utf8",
      });
    } catch (err: unknown) {
      const e = err as { status?: number; stderr?: string };
      liveExit = e.status ?? 2;
      if (liveExit !== 1) throw new Error(`Live DieHard expected exit 1, got ${liveExit}: ${e.stderr ?? ""}`);
    }
    assert.equal(liveExit, 1, "Live DieHard must exit 1 (NotSolved breaks)");
    const liveReport = fs.readFileSync(path.join(outLive, "report.md"), "utf8");
    const liveChart = fs.readFileSync(path.join(outLive, "chart.mmd"), "utf8");
    assert.match(liveReport, /# DieHard/);
    assert.match(liveReport, /## NotSolved breaks/);
    assert.match(liveReport, /The shortest path has 6 steps/);
    assert.match(liveChart, /stateDiagram-v2/);
  }

  console.log("PASS: tla-statechart skill smoke test (mock + live tla-lean binary)");
} finally {
  fs.rmSync(tmp, { recursive: true, force: true });
}
