# `tla-lean` `--statechart-json` Contract Specification

This document locks the exact CLI interface, JSON schema, typed value encoding, and model-checking edge-case semantics between:
- **`Tla/Core/Value.lean`** (`TlaValue.toStatechartJson`),
- **`Tla/Engine/Statechart.lean`** (single-pass statechart explorer & JSON serializer),
- **`Tla/Cli.lean`** (`--statechart-json`, `--chart-budget`, `--max-states`), and
- **`.agents/skills/tla-statechart/scripts/frontends/tla-lean.ts`** (Stage 1 adapter feeding `pstack/skills/statechart`'s Stage 2 projection/Mermaid/report pipeline).

---

## 1. CLI Invocation & Exit Codes

Both ergonomic subcommand syntax and TLC-compatible flag syntax MUST be accepted:

```sh
tla-lean check SPEC.tla [--config SPEC.cfg] --statechart-json [--chart-budget 500] [--max-states 100000]
tla-lean --statechart-json [-config SPEC.cfg] [--chart-budget 500] [--max-states 100000] SPEC.tla
```

| Flag | Default | Meaning |
| --- | --- | --- |
| `--config FILE` / `-config FILE` | `SPEC.cfg` adjacent to `SPEC.tla` | TLC `.cfg` file (required unless embedded `---- CONFIG ... ----` is present). |
| `--statechart-json` | off | Run single-pass statechart exploration and emit one compact JSON payload to stdout. |
| `--chart-budget N` | `500` | Maximum non-past distinct states for emitting the full graph (`CHART_STATES` in `ir.ts`). Above `N`, emit only states/edges on counterexample paths (`overBudget: true`). |
| `--max-states N` | `100000` | Hard distinct-state exploration cutoff (`RERUN_STATES` in `ir.ts`). |

### Output & Exit Code Contract

- **Stdout**: A single compact JSON object (valid UTF-8 JSON on one line). Capture TLA+ `Print`/`PrintT` messages into the JSON `"log"` array rather than printing raw text after the JSON.
- **Stderr**: Diagnostic messages on fatal error only (when exiting `2`).
- **Exit Codes** (matches `pstack/skills/statechart` verbatim):
  - `0`: No rule broke (`verdicts` contains zero `"broken"` entries; `"exit": 0` in JSON).
  - `1`: One or more invariants, deadlocks, or temporal properties broke (`"exit": 1` in JSON).
  - `2`: Missing file, TLA+ lex/parse error, `.cfg` error, or runtime evaluation error (stderr explains why; no JSON required).

---

## 2. Typed TLA+ Value Encoding (`TlaValue.toStatechartJson`)

Every variable value in `states[*].vars` MUST match the `Value` discriminated union in `pstack/skills/statechart/scripts/ir.ts` so `frontends/view.ts` (`json()`) projects TLA+ values identically to TLC (in particular: sequences project to 1-indexed JS objects `{ "1": ..., "2": ... }`, sets project to JS arrays `[...]`, and model values project to plain strings).

| TLA+ Value | JSON Encoding | `ir.ts` `show()` | `view.ts` `json()` |
| --- | --- | --- | --- |
| Boolean `TRUE` / `FALSE` | `true` / `false` | `TRUE` / `FALSE` | `true` / `false` |
| Integer `n` (within `±(2^53 - 1)`) | JSON number `n` | `"42"` | `42` |
| Integer `n` (outside JS safe int) | `{"kind":"model","name":"<dec>"}` | `"<dec>"` | `"<dec>"` |
| String `"abc"` | JSON string `"abc"` | `"\"abc\""` | `"abc"` |
| Model value `m1` | `{"kind":"model","name":"m1"}` | `m1` | `"m1"` |
| Interval `lo..hi` | `{"kind":"interval","lo":1,"hi":3}` | `1..3` | `[1, 2, 3]` |
| Finite set `{a, b}` | `{"kind":"set","members":[<a>,<b>]}` | `{a, b}` | `[a, b]` |
| Tuple / Sequence `<<v1, v2>>` | `{"kind":"function","printedAs":"tuple","keys":[1,2],"values":[<v1>,<v2>]}` | `<<v1, v2>>` | `{"1": v1, "2": v2}` |
| Record `[a \|-> v1, b \|-> v2]` | `{"kind":"function","printedAs":"record","keys":["a","b"],"values":[<v1>,<v2>]}` | `[a \|-> v1, b \|-> v2]` | `{"a": v1, "b": v2}` |
| General function `(k1 :> v1 @@ k2 :> v2)` | `{"kind":"function","printedAs":"pairs","keys":[<k1>,<k2>],"values":[<v1>,<v2>]}` | `(k1 :> v1 @@ k2 :> v2)` | `{[k1]: v1, [k2]: v2}` |

**Rules**:
- `set.members`, `record.keys`, and `function.keys` MUST be in canonical sorted order (`TlaValue.cmp`).
- `tuple.keys` MUST be 1-based consecutive integers `[1, 2, ..., n]` (`[]` for the empty sequence `<<>>`).
- Never silently serialize a TLA+ tuple/sequence as a bare JSON array `[]` — `view.ts` treats sets as arrays and tuples as 1-indexed objects (`v.pc[1]`).

---

## 3. Top-Level JSON Payload Schema

```jsonc
{
  "schemaVersion": 1,
  "module": "Counter",
  "variables": ["x", "phase"],
  "invariants": ["TypeOK", "Safe"],
  "properties": ["EventuallyDone"],
  "deadlock": true,
  "deadlockName": "NoDeadlock",
  "writtenSections": ["INIT", "NEXT", "CONSTRAINT"],
  "provedInvariants": [],
  "statesCount": {
    "distinct": 12,
    "initial": 1,
    "complete": true,
    "cut": false,
    "overBudget": false,
    "chartBudget": 500,
    "maxStates": 100000
  },
  "exit": 1,
  "states": [
    {
      "id": "0",
      "vars": { "x": 0, "phase": "idle" },
      "start": true,
      "past": false,
      "excluded": false,
      "breaks": [],
      "ends": []
    },
    {
      "id": "1",
      "vars": { "x": 1, "phase": "bad" },
      "start": false,
      "past": false,
      "excluded": false,
      "breaks": [{ "kind": "invariant", "name": "Safe" }],
      "ends": []
    }
  ],
  "steps": [
    { "from": "0", "to": "1", "action": "StepBad" }
  ],
  "verdicts": [
    { "rule": { "kind": "invariant", "name": "TypeOK" }, "outcome": "holds", "initialOnly": false, "proved": false },
    { "rule": { "kind": "invariant", "name": "Safe" }, "outcome": "broken", "initialOnly": false, "proved": false },
    { "rule": { "kind": "deadlock", "name": "NoDeadlock" }, "outcome": "holds", "initialOnly": false, "proved": false },
    { "rule": { "kind": "property", "name": "EventuallyDone" }, "outcome": "holds", "initialOnly": false, "proved": false }
  ],
  "bugs": [
    {
      "rule": { "kind": "invariant", "name": "Safe" },
      "start": "0",
      "path": [{ "action": "StepBad", "state": "1" }],
      "stutters": false
    }
  ],
  "log": [
    "tla-lean explored 12 distinct state(s), 1 initial state(s), 20 transition(s).",
    "INVARIANT TypeOK: holds",
    "INVARIANT Safe: BROKEN in 1 step(s)"
  ]
}
```

### Field Reference

- **`schemaVersion`**: integer `1`.
- **`module`**: root TLA+ module name.
- **`variables`**: declared state variable names in TLA+ declaration order.
- **`invariants` / `properties`**: ordered names from `.cfg` `INVARIANT(S)` and `PROPERTY`/`PROPERTIES`.
- **`deadlock`**: `false` iff `.cfg` sets `CHECK_DEADLOCK FALSE`; otherwise `true`.
- **`deadlockName`**: `"CHECK_DEADLOCK"` if `"NoDeadlock"` is already in `invariants` or `properties`; else `"NoDeadlock"`.
- **`writtenSections`**: list of distinct `.cfg` section keywords present (excluding `INVARIANT`, `PROPERTY`, `CHECK_DEADLOCK`), specifically preserving `"CONSTRAINT"`, `"ACTION_CONSTRAINT"`, `"VIEW"`, `"SYMMETRY"` so `report.md` renders the exact `pstack/statechart` notes.
- **`provedInvariants`**: optional array of invariant names that also have a kernel/proof certificate (default `[]`).
- **`statesCount`**:
  - `distinct`: count of non-`past` distinct explored states.
  - `initial`: count of distinct initial states satisfying `Init` (including any marked `past` by `CONSTRAINT`).
  - `complete`: `true` iff BFS exhausted all reachable states without hitting `maxStates`.
  - `cut`: `!complete`.
  - `overBudget`: `distinct > chartBudget`.
  - `chartBudget` / `maxStates`: active bounds used for this run.
- **`exit`**: `0` if no rule has `outcome == "broken"`, else `1`.
- **`states`**:
  - `id`: unique string identifier (`"0"`, `"1"`, ...).
  - `vars`: JSON object mapping every variable name in `variables` to its typed `Value`.
  - `start`: `true` iff this state satisfies `Init`.
  - `past`: `true` iff this state is outside `CONSTRAINT` or only reached through an `ACTION_CONSTRAINT`-excluded transition.
  - `excluded`: `true` iff `past == true` AND the state was reached via an `ACTION_CONSTRAINT`-excluded transition (note: `excluded == true` implies `past == true`).
  - `breaks`: all invariant/deadlock `RuleRef`s (`{"kind": "invariant"|"deadlock", "name": "..."}`) violated by this state.
  - `ends`: for `past` states only, the rules whose shortest counterexample path ends at this state (empty `[]` for non-past states).
- **`steps`**: deduplicated array of `{ "from", "to", "action" }` transitions between emitted state IDs.
- **`verdicts`**: one entry per invariant, per deadlock rule (when `deadlock == true`), and per property, in config order:
  - `outcome`: `"holds"` | `"broken"` | `"not checked"`.
  - `initialOnly`: `true` for a `property` that is state-level (no `[]`, `<>`, `~>`, `'`, `WF`, `SF`) so `report.md` emits TLC's warning *"checked only in initial states"*; `false` otherwise.
  - `proved`: `true` iff verified by proof checker / kernel; else `false`.
- **`bugs`**: one shortest counterexample entry per `"broken"` rule:
  - `start`: ID of the initial state (`states[start].start == true`).
  - `path`: array of `{ "action", "state" }` steps from `start` (`[]` if an initial state itself breaks the invariant or immediately deadlocks).
  - `loop` *(optional/nullable)*: for `property` lassos only — 0-based index into `[start, ...path.map(p => p.state)]` where the infinite repeating loop starts.
  - `stutters`: `true` for a `property` counterexample that stutters forever on the final state (deadlock/self-stutter); `false` otherwise.
- **`log`**: array of diagnostic/summary lines written to `tla-lean.out`.

---

## 4. Exact Model-Checking Semantics Required for `pstack/statechart` Parity

1. **Top-Level `Next` Disjunct Action Naming**:
   - When `Next` is defined as `A \/ B \/ C` (or nested `\/` / `\E x \in S : A(x)`), each transition edge MUST record the disjunct operator name (`"A"`, `"B"`, `"C"`). Only fall back to `"Next"` when `Next` is not a disjunction of named operators.
   - This directly drives `view.step(action, from, to)` and `report.md`.
2. **Single-Pass Continue-Past-Violation Exploration**:
   - Unlike default TLC (which stops at the first violation), `--statechart-json` MUST evaluate **all** invariants on every state and **continue** BFS past violating states up to `maxStates`.
   - Record every broken invariant on every violating state (`states[i].breaks`) so `passes/regions.ts` accurately distinguishes `breaks` (all members break) vs `mayBreak` (some members break).
   - Record the **first (shortest BFS)** counterexample trace per broken invariant and for deadlock.
3. **Deadlock Semantics**:
   - A non-`past` state with zero non-`excluded` outgoing transitions breaks `deadlockName` (when `deadlock == true`).
   - A self-loop transition (e.g., `Done == phase = "done" /\ UNCHANGED vars`) counts as an outgoing transition and prevents deadlock.
   - `past` states are **never** marked with deadlock.
4. **`CONSTRAINT` & `ACTION_CONSTRAINT` Semantics**:
   - **Initial state failing `CONSTRAINT`**: insert with `start = true, past = true, excluded = false`, evaluate all invariants on it, do **not** enqueue it for expansion or check it for deadlock.
   - **Transition `(s, act, s')`**: compute `actOk = actionConstraints(s, s')` and `stOk = constraints(s')`. Let `isPast = !(actOk && stOk)` and `isExcluded = !actOk`.
     - Evaluate all invariants on `s'` even when `isPast == true`!
     - If `s'` was already seen with `past == true`, and is now reached with `isPast == false`, **promote** it (`past = false, excluded = false`) and enqueue it for expansion!
     - If `isPast == true` and `s'` is new, record it with `past = true, excluded = isExcluded` and do **not** enqueue it.
     - Only increment `s`'s non-excluded outgoing transition count when `!isExcluded`.
   - **Filtering emitted `past` states (`!overBudget`)**:
     - If a rule's shortest BFS counterexample ends at a `past` state `id`, append that rule to `states[id].ends`.
     - Emit all states where `!st.past || !st.ends.isEmpty`, and only edges whose `from` and `to` are both emitted. (Note: an `excluded` edge ending at an `ends` state IS emitted so the chart draws the excluded step that caused the violation!)
5. **Over-Budget Pruning (`distinct > chartBudget`)**:
   - When `overBudget == true`, emit **only** the states and edges referenced by `bugs` (each bug's `start`, every `step.state`, and every `(cur, step.state, step.action)` transition along `bug.path`).
   - If `overBudget == true` and `bugs` is empty, emit `"states": []` and `"steps": []` (the Stage 2 pipeline then omits `chart.mmd` and writes `report.md` + `tla-lean.out`, matching `pstack/statechart` verbatim).
6. **Cutoff (`distinct >= maxStates`)**:
   - Stop adding new non-`past` states once `distinct >= maxStates` and set `cut = true, complete = false`.
   - Any rule that already recorded a counterexample keeps `outcome = "broken"`.
   - Any invariant or deadlock without a counterexample gets `outcome = "not checked"` (unless in `provedInvariants`, which stays `"holds"`).
   - Any temporal property (except `initialOnly` properties already checked on all initial states) gets `outcome = "not checked"` when `cut == true` (liveness is unsound on a truncated graph).
7. **`VIEW` and `SYMMETRY`**:
   - Key the visited table by the `VIEW` value / canonical symmetry representative, storing the first reached concrete state's `vars` under that ID, and redirect subsequent edges targeting an equivalent state to that ID. Include `"VIEW"` / `"SYMMETRY"` in `writtenSections`.
8. **Liveness / Temporal Properties (`PROPERTY`)**:
   - Check each `PROPERTY` after full graph exploration (when `!cut`).
   - Emit a `BugJson` with `loop` (0-based index into `[start, ...path]`) and `stutters` (`true` iff the lasso terminates by stuttering at the final state, i.e., zero-step stutter or self-loop on the same state ID).
   - Ensure every state and edge on the lasso (including the closing loop step) exists in `states` and `steps` (also when `overBudget == true`).
