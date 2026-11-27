# `tla-lean`

**Fast, formally verified TLA+ interpreter, model checker, and proof checker in Lean 4.**

`tla-lean` is a zero-dependency Lean 4 (`v4.36.0`) reimplementation of TLA+ model checking inspired by [`aidenybai/tla-ts`](https://github.com/aidenybai/tla-ts) and [`verse-lab/veil`](https://github.com/verse-lab/veil). It combines:

- **Blistering native speed**: A typed unboxed IR (`TypedIR` / `TypedExec`) using kernel-verified 64-bit bitmask sets (`BitSet64`), flat open-addressing 63-bit tagged-scalar fingerprint tables, and persistent-worker BSP parallel BFS — **2.45×–31.8× faster** than `tla-ts` with **7.3×–14.1× less peak memory** across all 8 benchmark specs (100% exact state/transition/depth parity).
- **Kernel-checked soundness proofs**: **50+ Lean 4 theorems** (`Tla/Proofs/`) with **zero `sorry`** and **zero custom axioms** covering `BitSet64` + SWAR popcount, BFS counterexample soundness & completeness, invariant parent-skip soundness, 63-bit unboxed fingerprint bounds, lasso liveness refutation, canonical value ordering/`EXCEPT` domain preservation, and decision procedures for `tla-lean prove`.
- **Drop-in TLC CLI compatibility**: Supports ergonomic subcommands (`tla-lean check`, `prove`, `parse`), direct TLC flags (`-config`, `-workers`, `-deadlock`, `-continue`, `-dfid`, `-simulate`, `-fp`, `-lncheck`, `-dump dot,actionlabels`, `-tool`), JVM-wrapped `tlc2.TLC`, and `--host` conformance testing.
- **Zero-Java `pstack` `tla-statechart` skill**: Built-in `--statechart-json` exporter and bundled `.agents/skills/tla-statechart/` skill for sub-second Mermaid statecharts without Java/JVM/`tla2tools.jar`.
- **Optional `--emit-veil` & `--emit-cert`**: Export starter Veil skeletons (zero compile-time dependency on Veil) or standalone kernel-checkable Lean 4 proof certificates from TLA+ `THEOREM` obligations.

---

## Benchmarks vs `tla-ts`

Measured on Apple M4 Max (16 CPUs, macOS arm64), Node.js `v26.13.0` (`tla-ts v0.0.10`), Lean `v4.36.0` native compiled binary (`.lake/build/bin/tla-lean`), via `hyperfine 2.0.0` (3 warmups, 5 interleaved runs, `-fp 0 -seed 0`). Pre-timing parity checks confirm identical verdict, generated states, distinct states, and search depth on every spec.

| Spec | Verdict | Generated | Distinct | Depth | `tla-ts` 1w (s) | `tla-lean` 1w (s) | `tla-lean` 8w (s) | Peak RSS (TS / Lean 1w) | Speedup (best) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Commit` | ok | 2,304,538 | 282,251 | 23 | 0.6033 (0.5997–0.6083) | 0.2884 (0.2865–0.2903) | **0.2162** (0.2147–0.2205) | 130.6 / 17.9 MiB (7.3× less) | **2.79×** |
| `Philosophers` | ok | 524,551 | 128,889 | 51 | 0.2544 (0.2513–0.2582) | 0.1212 (0.1190–0.1216) | **0.1038** (0.1014–0.1065) | 117.8 / 15.9 MiB (7.4× less) | **2.45×** |
| `Queue` | ok | 87,361 | 44,044 | 15 | 0.1559 (0.1536–0.1588) | **0.0184** (0.0177–0.0187) | 0.0192 (0.0188–0.0196) | 111.2 / 10.5 MiB (10.6× less) | **8.47×** |
| `Bakery` | ok | 67,362 | 26,334 | 80 | 0.1594 (0.1564–0.1605) | **0.0406** (0.0395–0.0413) | 0.0471 (0.0469–0.0485) | 111.7 / 10.1 MiB (11.1× less) | **3.93×** |
| `TwoPhaseCommit` | ok | 8,258 | 1,568 | 14 | 0.1335 (0.1315–0.1343) | **0.0056** (0.0052–0.0056) | 0.0073 (0.0072–0.0075) | 104.3 / 9.0 MiB (11.6× less) | **23.95×** |
| `EWD840` | ok | 9,374 | 1,046 | 12 | 0.1352 (0.1329–0.1364) | 0.0422 (0.0398–0.0586) | **0.0411** (0.0402–0.0586) | 107.1 / 7.6 MiB (14.1× less) | **3.29×** |
| `Peterson` | ok | 45 | 26 | 8 | 0.1231 (0.1215–0.1249) | **0.0040** (0.0037–0.0041) | 0.0047 (0.0045–0.0051) | 93.1 / 8.8 MiB (10.6× less) | **30.81×** |
| `DieHard` | inv-viol | 73 | 14 | 7 | 0.1225 (0.1199–0.1242) | **0.0039** (0.0036–0.0039) | 0.0045 (0.0045–0.0049) | 93.6 / 8.8 MiB (10.6× less) | **31.81×** |

*On wide specs (`Commit`, `Philosophers`), multi-worker BSP BFS (`-workers 8`) reaches **10.7M generated states/sec** and **1.31M distinct states/sec**. On small or narrow-frontier specs (`Queue`, `Bakery`, `Peterson`), `-workers 1` avoids per-level barrier overhead. Re-run locally with `./bench/run_bench.sh`.*

---

## Differential Testing & Conformance

Tested directly against `aidenybai/tla-ts` and recorded TLC transcripts (`scripts/diff_harness.mjs`):

| Suite | Scope | Pass | Rate | Wall Time |
| --- | --- | ---: | ---: | ---: |
| `lake test` | Pure Lean unit, parser, FP64, proof & engine suite | **95/95 + CLI/Engine** | **100%** | < 1s |
| `--suite core` (typed-tier) | 18 curated fixtures + 3 `tla-ts` benchmarks | **21/21** | **100%** | 1.56s |
| `--suite core --no-typed` | 18 curated fixtures (general interpreter parity) | **18/18** | **100%** | 0.65s |
| `--suite statechart` | All 98 `pstack` statechart TLC calls (35 specs + DOT dumps) | **98/98** | **100%** | 0.25s |
| `--suite conformance --limit 140` | Stratified TLC recordings (20/category across 7 categories) | **125/140** | **89.3%** | 0.13s |
| `--suite conformance --limit 700` | Stratified TLC recordings (100/category; ~1,320 specs/sec) | **572/700** | **81.7%** | 0.53s |
| `.agents/skills/tla-statechart` | Live zero-Java statechart pipeline (`DieHard`, `Peterson`, etc.) | **11/11 + smoke** | **100%** | < 1s |

---

## Quick Start

### Add from Reservoir (or Git)

In `lakefile.toml`:
```toml
[[require]]
name = "tla-lean"
scope = "alok"
```

Or via Git directly:
```toml
[[require]]
name = "tla-lean"
git = "https://github.com/alok/tla-lean"
rev = "main"
```

### Build & Run the CLI

```bash
lake build                          # Build Tla library and native tla-lean binary
lake test                           # Run full Lean 4 test suite (tla-test)

# Ergonomic subcommands
.lake/build/bin/tla-lean check Tests/fixtures/Peterson.tla
.lake/build/bin/tla-lean check -workers 8 -config Commit.cfg Commit.tla
.lake/build/bin/tla-lean check --json Tests/fixtures/DieHard.tla
.lake/build/bin/tla-lean check --statechart-json Tests/fixtures/Counter.tla
.lake/build/bin/tla-lean check --emit-veil Tests/fixtures/Counter.tla
.lake/build/bin/tla-lean parse Tests/fixtures/Counter.tla
.lake/build/bin/tla-lean prove MyProofs.tla --emit-cert

# Drop-in TLC compatibility mode (including -tool framing and -dump dot,actionlabels)
.lake/build/bin/tla-lean -tool -workers 1 -fp 0 -config Peterson.cfg Peterson.tla
.lake/build/bin/tla-lean -dump dot,actionlabels graph Tests/fixtures/Counter.tla
```

### Bundled `pstack` `tla-statechart` Skill (Zero Java)

The repository ships a self-contained agent skill at [`.agents/skills/tla-statechart/`](.agents/skills/tla-statechart/SKILL.md) (symlinked at `.claude/skills`):

```bash
.agents/skills/tla-statechart/scripts/tla-statechart Tests/fixtures/DieHard.tla --out /tmp/diehard-sc
```

It replaces Java/SANY/TLC with native `tla-lean check --statechart-json`, remaining 100% compatible with `pstack` `--view` projection modules, parallel regions, over-budget pruning, and Mermaid statechart rendering.

---

## Architecture & Formal Proofs

```text
Tla/
├── Syntax/     Lexer (ByteArray, ASCII+Unicode), SANY layout-sensitive Parser, .cfg Parser, Pretty
├── Core/       Canonical TlaValue, bit-exact TLC FP64 (131 polynomials) & 63-bit tagged Nat fp63,
│               StdModules (Naturals, Integers, Sequences, FiniteSets, Bags, TLC, TLCExt, Json,
│               Randomization, Warshall, AnySet), Env (EXTENDS/INSTANCE/WITH), Eval (lazy infinite fns)
├── Proofs/     Zero-sorry, zero-custom-axiom kernel proofs:
│               • Bitmask.lean           — BitSet64 algebra & SWAR popcount refinement
│               • BfsSoundness.lean      — BFS soundness/completeness, parent_skip_sound, fp63 < 2^63
│               • LivenessSoundness.lean — Lasso refutation for <>P, []<>P, <>[]P, P ~> Q
│               • ValueOrder.lean        — Canonical sorting/dedup, mkSet, EXCEPT domain preservation
│               • Tlapm.lean             — Verified decision procedures + .lean certificate emitter
├── Engine/     FastFp63Set & sharded open-addressing tables, TypedIR/TypedExec (single + BSP parallel),
│               Bfs (typed + interpreter + DFID + simulate), Tarjan SCC & Manna-Pnueli Liveness,
│               Statechart (--statechart-json, -dump dot,actionlabels, --emit-veil)
└── Cli.lean    TLC/ergonomic CLI parser, exact exit codes, plain & -tool message formatter
```

Companion directories (kept outside root `lakefile.toml` so the Reservoir package stays strictly zero-dependency):
- [`bench/`](bench/) — Isolated Lake workspace with `lean-dojo/LeanProfiler` (`ProfileMain.lean`), `hyperfine` benchmark suite (`run_bench.sh`), and standard TLA+ benchmark specs.
- [`scripts/diff_harness.mjs`](scripts/diff_harness.mjs) — Stratified differential test runner against `tla-ts` and recorded TLC transcripts.
- [`docs/`](docs/) — [`DEV_GUIDE.md`](docs/DEV_GUIDE.md) (deep architecture & rebuild-from-scratch guide with Mermaid diagrams), [`CLI_COMPAT_SPEC.md`](docs/CLI_COMPAT_SPEC.md), and [`STATECHART_JSON_SPEC.md`](docs/STATECHART_JSON_SPEC.md).

---

## Development & Reservoir Checks

```bash
lake reservoir-config 1.0.0   # Validate Reservoir metadata JSON
lake check-build && lake build
lake check-test && lake test
```

See [CLAUDE.md](CLAUDE.md) for the Lean 4 Speed & Proof-First Engineering Checklist, Veil-inspired fingerprinting/trace-recovery rules, and benchmarking standards.

---

## License

Apache-2.0 — see [LICENSE](LICENSE).
