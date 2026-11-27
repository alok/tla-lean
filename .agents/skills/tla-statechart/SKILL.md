---
name: tla-statechart
description: "Check a TLA+ model (.tla + .cfg) using tla-lean's native Lean 4 model checker (no Java or TLC required) and draw its verified state graph as a Mermaid statechart with shortest counterexample paths. Use for /tla-statechart, /statechart without Java/TLC, or to visualize and check TLA+ state machines, protocols, and product flows."
---

# TLA Statechart (`tla-lean`)

Check a standard TLA+ specification (`.tla` + `.cfg`) with `tla-lean` (zero Java, zero `tla2tools.jar`) and render its state graph as a Mermaid statechart in the reader's words. Uses the same projection, faithful parallel-region verification, transition lifting, loop check, `--view` API, and Pele SVG pipeline as `pstack`'s `/statechart`.

## Run

Work in a task-owned scratch folder (never write specs, views, or outputs inside this skill directory). Write `SPEC.tla` and `SPEC.cfg`, plus an optional JS/MJS/TS `--view` module, then run:

```sh
<skill dir>/scripts/tla-statechart SPEC.tla [--config FILE] [--view FILE] [--out DIR] [--chart-budget N] [--max-states N]
```

Requirements:
- Node 22.18–22.x / 23.6+, Bun 1.1.5+, or Deno 2.0+.
- `tla-lean` binary: discovered automatically from `$TLA_LEAN`, the workspace `.lake/build/bin/tla-lean`, `PATH`, or `lake exe tla-lean`.
- Zero Java, zero `tla2tools.jar`, zero network downloads.

## Write the spec

- Write each rule the reader agrees to as an `INVARIANT` (or `PROPERTY` for temporal liveness). Never weaken a rule to make it pass.
- Write `Next` as a top-level disjunction of named actions (`A \/ B \/ C`) so arrows carry each action's name rather than `"Next"`.
- Any state without an outgoing step breaks `NoDeadlock` (or `CHECK_DEADLOCK` if another rule uses that name). Add an explicit terminal self-stutter action (`Done == phase \in {"paid", "failed"} /\ UNCHANGED vars`) for valid end states, or set `CHECK_DEADLOCK FALSE` in `.cfg`.
- Keep finite constants small or add `CONSTRAINT` / `ACTION_CONSTRAINT` so the full state space stays within `--chart-budget` (default `500`). Above budget, `tla-lean` checks up to `--max-states` (default `100000`) and draws only the shortest bug paths.

## Pick the chart (`--view`)

Review any `--view` module before running it (it is executable JS/TS). Export pure functions depending only on their arguments:

- `state(vars)` — sets the chart shape:
  - `string` → flat statechart
  - `string[]` → nested hierarchical parent states
  - `{ [region: string]: string | string[] }` → parallel regions (checked for faithfulness by `passes/region-check.ts`; falls back to parent states if regions would lie)
- `step(action, from, to)` — arrow label in the reader's words, or `null` to hide noise (keep every chart state reachable, keep at least one arrow out of every non-terminal state, hide all steps of an arrow or none, and list hidden steps in the hand-off).
- `group(vars)` + `colors` — phase coloring using `blue`, `orange`, `purple`, `yellow`, `teal`, `tan`, or `pink`.
- `title` — chart title string.

In `vars`, TLA+ sets project to JS arrays (`[...]`), sequences/tuples to 1-indexed JS objects (`v.pc[1]` is `pc[1]`), records to plain objects, and model values to strings — identical to `pstack`'s `/statechart`.

Aim for ~20 arrows or fewer by coalescing equivalent states in `state()` while preserving every `breaks`/`mayBreak` mark and every counterexample step. Never merge states that break different rules.

## Show and hand off

1. Show `chart.mmd` as a `mermaid` code block. When asked for an image or when the chart is large, render SVG with `pele@1.9.0` per [references/render.md](references/render.md) (install Pele in scratch only with user approval).
2. Report each broken rule (rule name, plain-English meaning, numbered shortest path or lasso) and each holding rule.
3. State what the model leaves out, list any steps hidden by `step()`, and give the rerun command with a fresh `--out` directory.
4. When modeling real code, replay each bug path against the real codebase before trusting the finding or the model.
