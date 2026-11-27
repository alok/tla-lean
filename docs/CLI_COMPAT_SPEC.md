# `tla-lean` CLI & TLC Conformance Specification

This document defines the exact CLI contract for `tla-lean` (`Tla/Cli.lean` and `Main.lean`) so that:
1. Users and agents have clean, ergonomic subcommands (`tla-lean check`, `tla-lean prove`, `tla-lean parse`).
2. `tla-lean` acts as a drop-in TLC replacement compatible with `aidenybai/tla-ts`'s **`@tla-ts/conformance`** harness (`--host /path/to/tla-lean`) across 61,562 recorded TLC tests, our local `scripts/diff_harness.mjs`, and `pstack`'s `statechart` skill fixtures.

Derived directly from `tla-ts-ref/packages/conformance/scripts/{hosts.ts,test-file.ts,transcript.ts}` and `tla-ts-ref/packages/tla-ts/src/{exit-codes.ts,state-graph.ts,tlc/messages.ts,cli/*}`.

---

## 1. Invocation Forms

`tla-lean` MUST support all four invocation forms:

```text
# 1. Ergonomic subcommands
tla-lean check [options...] <Spec.tla>
tla-lean prove [options...] <Module.tla>
tla-lean parse [options...] <Module.tla>
tla-lean --version | -V
tla-lean --help | -h

# 2. Direct drop-in TLC mode (when argv[0] is a flag or .tla/.cfg/module name)
tla-lean [TLC flags...] <Spec.tla|Spec>

# 3. JVM-wrapped drop-in TLC mode (used by pstack statechart fixtures & legacy scripts)
tla-lean [-cp <jar>] [-DTLA-Library=<dirs>] [-Djava.io.tmpdir=<dir>] [-X...] tlc2.TLC [TLC flags...] <Spec.tla|Spec>

# 4. TLAPM compatibility alias
tla-lean tlapm [options...] <Module.tla>...
```

### Spec & Config Resolution Rules
- `<Spec>` may be `Foo.tla`, `path/to/Foo.tla`, or bare module name `Foo` (resolved to `Foo.tla` in CWD or `-DTLA-Library` search paths).
- If `-config <path>` is omitted, default to `<specDir>/<ModuleName>.cfg`. If `-config Foo` lacks `.cfg` and does not end in `.tla`, append `.cfg`.
- If a `.tla` file contains an embedded `---- CONFIG <Name> ----` ... `====` monolith section and no external `.cfg` exists (or `-config` points to the `.tla`), extract the embedded config.
- Module lookup order for `EXTENDS` / `INSTANCE`:
  1. Directory of the root `.tla` file
  2. Directories in `-DTLA-Library=<dir1>:<dir2>` / `-I <dir>`
  3. Current working directory
  4. Built-in standard modules (`Naturals`, `Integers`, `Sequences`, `FiniteSets`, `Bags`, `TLC`, `TLCExt`, `Randomization`, `Json`, `Reals`, `RealTime`, `Toolbox`, `TransitiveClosure`, `AnySet`).

---

## 2. CLI Flags

### Core TLC Flags (Must Parse & Honor)

| Flag | Arg(s) | Default | Behavior |
| :--- | :--- | :--- | :--- |
| `-config` | `<file>` | `<Spec>.cfg` | Configuration file path (`.cfg` auto-appended if absent and not `.tla`). |
| `-workers` | `<N \| auto>` | `1` (or `auto` via `check`?) | Number of worker threads (`>= 1`). Note: `packages/conformance` always passes `-workers 1`. Default to `1` for exact TLC parity when omitted, or allow `auto` to use available CPU cores. |
| `-deadlock` | — | deadlock checked | **Disables** deadlock checking (overrides `CHECK_DEADLOCK TRUE` in `.cfg`). |
| `-continue` | — | stop on first | Continue exploring after invariant / action-property violations; exit with first violation's status. |
| `-dfid` | `<maxDepth>` | BFS | Run depth-first iterative deepening up to `maxDepth >= 0`. |
| `-simulate` | `[opts]` | model-check | Simulation mode. Optional comma-separated arg containing `num=N`, `file=F`, `stats=basic\|full`, `sched=random\|rl\|rlaction` (only consumed if next token contains one of `stats=`, `file=`, `num=`, `sched`). |
| `-generate` | `[opts]` | model-check | Trace-generation variant of `-simulate`. |
| `-depth` | `<N>` | `100` | Max trace depth for `-simulate` / `-generate`. |
| `-seed` | `<int64>` | `0` / random | RNG seed (64-bit signed integer). |
| `-aril` | `<int64>` | `0` | RNG aril offset for simulation. |
| `-fp` | `<0..130>` | `0` | Index into TLC's 131 FP64 irreducible polynomials. |
| `-lncheck` | `<default\|final\|off>` | `default` | Liveness checking schedule (`final` checks only on complete graph, `off` skips cycle search). |
| `-dump` | `[<format>] <file>` | off | Dump reachable states to `<file>.dump` (1 arg) or Graphviz DOT graph to `<file>.dot` (2 args when first starts with `dot`, e.g. `dot,actionlabels`, `dot,colorize,actionlabels,constrained,strict,snapshot,stuttering`). Auto-append `.dump`/`.dot` if missing. |
| `-difftrace` | — | `false` | Show only variables changed from previous state in traces / DOT labels. |
| `-view` | — | `false` | Print states via configured `VIEW`. |
| `-terse` | — | `false` | Do not expand lazy sets/values when printing. |
| `-tool` | — | `false` | Emit `@!@!@STARTMSG <code>:<level> @!@!@` machine-readable TLC message framing (REQUIRED by `packages/conformance`!). |
| `-maxSetSize` | `<int32>` | `1000000` | Maximum enumerable set cardinality (`>= 1`). |
| `-nowarning` | — | warnings on | Suppress warning messages. |
| `-metadir` | `<dir>` | — | Accept cleanly (no-op / optional metadata dir; `packages/conformance` always passes `-metadir <dir>/.meta`). |
| `-noGenerateSpecTE` / `-noTE` | — | — | Accept cleanly (`packages/conformance` always passes `-noGenerateSpecTE`). |
| `-noGenerateSpecTEBin` / `-noTEBin` | — | — | Accept cleanly. |
| `-teSpecOutDir` | `<dir>` | — | Accept cleanly. |
| `-cleanup`, `-modelcheck`, `-gzip`, `-debug` | — | — | Accept cleanly as TLC no-op/compat flags. |
| `-fpmem`, `-fpbits`, `-coverage`, `-checkpoint`, `-recover` | `<val>` | — | Parse & validate integer/float arg; accept or report unsupported cleanly (`-checkpoint` / `-recover`). |
| `-inv` | `<expr>` | — | Runtime invariant expression. |
| `-invlevel` | `<N>` | — | Stop with trace at BFS depth `N` (`TLCGet("level") < N`). |
| `-postCondition` | `<Mod!Op>` | — | Constant-level postcondition check at end of run. |
| `-dumpTrace` / `-loadTrace` | `<fmt> <file>` | — | Trace export/import (`json`, `tla`, `tlc`, `dot`, etc.). |
| `-userFile` | `<file>` | — | Redirect `Print`/`PrintT` output. |
| `-suppressMessages` / `-messagesAsErrors` | `<codes>` | — | Comma-separated TLC/SANY message codes. |
| `-I` | `<dir>` | — | Additional module search directory (repeatable). |
| `-help` / `-h` / `--help` | — | — | Print usage and exit `0`. |

### `tla-lean` Extension Flags

| Flag | Behavior |
| :--- | :--- |
| `--statechart-json` | Emit `pstack/skills/statechart` `CheckResult` JSON to stdout (see `docs/STATECHART_JSON_SPEC.md`). |
| `--emit-veil` | Print a Veil Lean 4 skeleton for the spec to stdout (zero compile-time dependency on Veil). |
| `--json` | Emit a compact structured JSON check summary `{ status, violation, generatedStates, distinctStates, depth, initialStates, trace }`. |
| `--no-typed` | Force general interpreter BFS (bypass `TypedIR` fast path; critical for differential testing typed tier vs interpreter!). |
| `--version` / `-V` | Print `tla-lean <version>` and exit `0`. |

---

## 3. Exact TLC Exit Codes

Matches `tla-ts/src/exit-codes.ts` and `packages/conformance/scripts/test-file.ts` (`OUTCOME_EXITS`):

| Exit Code | Meaning | Conformance `outcome` |
| :---: | :--- | :--- |
| `0` | Model checking / parsing / proving succeeded (no violation) | `success` |
| `1` | CLI usage error / abort | `usage-error` |
| `10` | `ASSUME` / `POSTCONDITION` / `_PERIODIC` false or assumption eval error | `assumption-violation` |
| `11` | Deadlock reached | `deadlock` |
| `12` | Safety violation (`INVARIANT` or `[]P` invariant violated) | `safety-violation` |
| `13` | Temporal / liveness / action-property (`[][A]_v`) violation | `liveness-violation` |
| `14` | `TLC!Assert(FALSE, msg)` failure | `assertion-failure` |
| `75` | Spec evaluation failure (runtime eval error in `Init`/`Next`/incomplete successor) | `evaluation-failure` |
| `76` | Safety evaluation failure (non-boolean invariant / invalid invariant level) | `evaluation-failure` |
| `77` | Liveness evaluation failure (tautology / unsupported temporal formula) | `evaluation-failure` |
| `150` | TLA+ lex / parse / semantic (SANY) error | `parse-error` |
| `151` | `.cfg` parse / missing config / missing config operator error | `config-error` |
| `152` | State space too large / `maxSetSize` overflow | `state-space-too-large` |
| `255` | General / unexpected TLC runtime error | `tlc-error` |

---

## 4. Exact Stdout Format & `-tool` Message Framing

### Framing Function
Each message has `(code : Nat, severity : Nat, text : String)` where `severity`:
- `0` = `none` (plain prefix: `""`)
- `1` = `error` (plain prefix: `"Error: "`)
- `2` = `tlcBug` (plain prefix: `"TLC Bug: "`)
- `3` = `warning` (plain prefix: `"Warning: "`)
- `4` = `state` (plain prefix: `"State "`)

**Plain mode (`-tool` off)**:
```text
<prefix><text>
```
**Tool mode (`-tool` on)** — MUST match this exact delimiter format (parsed by `transcript.ts`):
```text
@!@!@STARTMSG <code>:<severity> @!@!@
<text>
@!@!@ENDMSG <code> @!@!@
```
Note: `Print` / `PrintT` user output is written as raw lines outside `STARTMSG`/`ENDMSG` (which `transcript.ts` preserves prefixed with `| `).

### Key Message Codes & Exact Templates

The conformance harness (`packages/conformance/scripts/transcript.ts`) strips volatile banner codes (`2185, 2186, 2187, 2188, 2189, 2200, 2219, 2220, 2262, 2271, 2401`) and normalizes timestamps (`YYYY-MM-DD HH:MM:SS` → `<date>`), durations, and paths. It compares **every remaining `(code:severity, text)` pair in exact order**:

| Event | Code:Sev | Exact Text Template |
| :--- | :---: | :--- |
| **Init states (all distinct)** | `2190:0` | `Finished computing initial states: <D> distinct state(s) generated at <YYYY-MM-DD HH:MM:SS>.` *(singular `state` iff `D == 1`)* |
| **Init states (duplicates)** | `2191:0` | `Finished computing initial states: <G> state(s) generated, with <D> of them distinct at <YYYY-MM-DD HH:MM:SS>.` |
| **Success** | `2193:0` | `Model checking completed. No error has been found.\n  Estimates of the probability that TLC did not check all reachable states\n  because two distinct states had the same fingerprint:\n  calculated (optimistic):  val = <prob>` |
| **Stats (always emitted at end except fatal parse/config/illegal-init)** | `2199:0` | `<generated> states generated, <distinct> distinct states found, <queued> states left on queue.` |
| **Search depth** | `2194:0` | `The depth of the complete state graph search is <depth>.` |
| **Assumption false** | `2104:1` | `Assumption <name> is false.` |
| **Deadlock** | `2114:1` | `Deadlock reached.` |
| **Invariant violated (initial state)** | `2107:1` | `Invariant <name> is violated by the initial state:\n<formattedState>` |
| **Invariant violated (later state)** | `2110:1` | `Invariant <name> is violated.` |
| **Action property violated** | `2112:1` | `Action property <name> is violated.` |
| **Temporal property violated** | `2116:1` | `Temporal property <name> was violated.\n` *(plural: `Temporal properties A and B were violated.\n`)* |
| **Behavior trace header (safety/deadlock)** | `2121:1` | `The behavior up to this point is:` |
| **Counterexample header (liveness)** | `2264:1` | `The following behavior constitutes a counter-example:\n` |
| **Trace step `k` (1-indexed)** | `2217:4` | `<k>: <<label>>\n<formattedState>` *(where `<label>` is `Initial predicate` for step 1, or `<ActionName>` / `<ActionName line L, col C to ...>`)* |
| **Liveness lasso stuttering** | `2218:4` | `<k>: Stuttering` |
| **Liveness lasso back-edge** | `2122:4` | Tool mode: `<loopStep>: Back to state: <<label>>\n` (Plain mode: `Back to state <loopStep>: <<label>>`) |
| **Liveness branches / check** | `2212:0` / `2192:0` / `2267:0` | `Implied-temporal checking--satisfiability problem has <B> branches.` / `Checking temporal properties for the complete state space with <N> total distinct states at (<date>)` / `Finished checking temporal properties in <dur> at <date>` |
| **Parse / semantic error** | `3002:1` | `Parsing or semantic analysis failed.` |
| **Config error** | `5001:1` | `TLC found an error in the configuration file ...` / `File not found.` |
| **Assert violation** | `2132:1` | `The first argument of Assert evaluated to FALSE; the second argument was:\n<val>` |

### State Value Formatting (`formatState` / `formatValue`)
- **Single variable**: `x = 0`
- **Multiple variables**:
  ```text
  /\ a = 1
  /\ b = <<2, 3>>
  ```
- **TLA+ value printing**:
  - Booleans: `TRUE`, `FALSE`
  - Integers: decimal (`0`, `-5`, `42`)
  - Strings: `"escaped"` (`\"`, `\\`, `\n`, `\t`, `\r`, `\f`)
  - Model values: bare identifier (`p1`, `a`)
  - Sets: `{}`, `{1, 2, 3}` (comma-space separated, canonical TLC order)
  - Tuples / Sequences: `<<>>`, `<<1, 2>>`
  - Records: `[a |-> 1, b |-> 2]`
  - Functions: `(k1 :> v1 @@ k2 :> v2)` (or `<<>>` if empty)

---

## 5. `-dump dot,actionlabels` Exact Format

Matches `tla-ts/src/state-graph.ts` and `tests/fixtures/statechart/Counter/2.dot`:

```dot
strict digraph DiskGraph {
node [shape=box,style=rounded]
nodesep=0.35;
subgraph cluster_graph {
color="white";
<initFpSigned64> [label="<escapedState>",style = filled]
<srcFpSigned64> -> <dstFpSigned64> [label="<ActionName>",color="black",fontcolor="black"];
<nextFpSigned64> [label="<escapedState>",tooltip="<escapedState>"];
{rank = same; <fp1>; <fp2>;}
}
}
```
- Node IDs are signed 64-bit integer fingerprints (TLC FP64 when exact parity is needed, or 64-bit state hash).
- Multi-line state labels escape `\` → `\\`, `"` → `\"`, newline → `\n`.
- With `colorize`, emit `edge [colorscheme="paired12"]` in the header and assign distinct integer colors per action name.
- Without `dot` (`-dump file`), write plain text states to `<file>.dump`:
  ```text
  State 1:
  <formattedState>

  ```

---

## 6. How `@tla-ts/conformance` Invokes a Custom `--host` Binary

In `tla-ts-ref/packages/conformance/scripts/hosts.ts`:
- `getHost(name)` accepts **any executable path** (absolute or on `PATH`), constructing `{ tlc: command, tlapm: command, backend: command }`.
- For every TLC test (`.tla` with `(*--- ... ---*)` YAML metadata and `(*--- recorded ... ---*)` ground-truth TLC recordings), `runTlc()` creates an isolated temp directory, writes `<Module>.tla` and `<Module>.cfg`, and spawns:
  ```bash
  <tla-lean> -tool -workers 1 -fp 0 -seed 4 -lncheck final -noGenerateSpecTE \
    -metadir <tmp>/.meta [extra test.metadata.args...] -config <Module>.cfg <Module>.tla
  ```
- Expression-flagged tests (`flags: [expression]`) automatically expand into up to 5 contexts (`assume`, `init`, `next`, `invariant`, `property`) by appending a wrapper harness before `====`.
- Verdicts are graded hierarchically: `crash` → `exit-mismatch` → `message-mismatch` (TLC `code:` list) → `text-mismatch` (normalized `-tool` transcript) → `file-mismatch` → `pass`.

### Running `@tla-ts/conformance` Directly Against `tla-lean`

```bash
cd /Users/alokbeniwal/.gemini/antigravity/scratch/tla-ts-ref/packages/conformance
bun scripts/run.ts conformance \
  --host /Users/alokbeniwal/.gemini/antigravity/scratch/tla-lean/.lake/build/bin/tla-lean \
  --time-limit 10 \
  test/tlc/checker/
```
*(Can filter by any subdirectory or file path such as `test/tlc/expressions/`, `test/tlc/standard/`, `test/tlc/config/`, `test/tlc/temporal/`, or shard with `--shard 0/16`.)*

### Running Our Differential Harness (`scripts/diff_harness.mjs`)

For faster, semantic-first differential comparison (comparing **verdict, generated states, distinct states, depth, and counterexample validity** against BOTH `tla-ts` and recorded TLC transcripts, without failing on cosmetic wording diffs early in development):
```bash
node /Users/alokbeniwal/.gemini/antigravity/scratch/tla-lean/scripts/diff_harness.mjs \
  --suite core
node /Users/alokbeniwal/.gemini/antigravity/scratch/tla-lean/scripts/diff_harness.mjs \
  --suite conformance --limit 100
node /Users/alokbeniwal/.gemini/antigravity/scratch/tla-lean/scripts/diff_harness.mjs \
  --suite statechart
```
Pass `--oracle-only` to smoke-test the harness against `tla-ts` before `tla-lean` is built, or `--target /path/to/tla-lean` to test a custom binary.
