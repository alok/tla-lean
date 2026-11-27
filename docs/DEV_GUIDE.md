# `tla-lean` Developer Guide: Architecture, Proofs, and Performance from Scratch

This guide explains **why** `tla-lean` is architected the way it is, **how** every subsystem works down to exact files, types, memory layouts, and proofs, and **how** a Lean 4 developer can extend or rebuild the entire system from scratch.

- **Repository**: `https://github.com/alok/tla-lean` (`Apache-2.0`, Lean `v4.36.0`, zero external dependencies in root `lakefile.toml`)
- **Scale**: 26 pure Lean 4 modules under `Tla/`, 50 audited kernel-checked theorems with zero `sorry` and zero custom axioms, 95/95 unit tests (`Tests/Suite.lean`), 21/21 core differential tests, 98/98 `pstack` statechart differential tests, 8/8 benchmarks undefeated against `tla-ts` (`2.45x–31.81x` faster, `7.3x–14.1x` lower peak RSS).

---

## Table of Contents

1. [System Context: TLC vs `tla-ts` vs Veil vs `tla-lean`](#1-system-context-tlc-vs-tla-ts-vs-veil-vs-tla-lean)
2. [End-to-End Architecture & Module Dependency Graph](#2-end-to-end-architecture--module-dependency-graph)
3. [`Tla/Syntax/`: SANY Layout-Sensitive Parsing, Precedence Ranges & `.cfg`](#3-tlasyntax-sany-layout-sensitive-parsing-precedence-ranges--cfg)
4. [`Tla/Core/`: Canonical Values, Lazy Sets, TLC FP64, Veil `fp63` & Action Solving](#4-tlacore-canonical-values-lazy-sets-tlc-fp64-veil-fp63--action-solving)
5. [`Tla/Proofs/`: 50 Kernel-Checked Theorems Wired into the Runtime](#5-tlaproofs-50-kernel-checked-theorems-wired-into-the-runtime)
6. [`Tla/Engine/`: Unboxed `TypedIR`, `FastFp63Set`, Persistent BSP Parallel BFS, Tarjan Liveness & Statecharts](#6-tlaengine-unboxed-typedir-fastfp63set-persistent-bsp-parallel-bfs-tarjan-liveness--statecharts)
7. [Case Study: Flipping `Bakery` from 5.5x Slower to 3.93x Faster with `LeanProfiler`](#7-case-study-flipping-bakery-from-55x-slower-to-393x-faster-with-leanprofiler)
8. [Reservoir Packaging Checklist & Extension Cookbook](#8-reservoir-packaging-checklist--extension-cookbook)

---

## 1. System Context: TLC vs `tla-ts` vs Veil vs `tla-lean`

Explicit-state TLA+ model checking lives in a four-corner design space:

| System | Runtime & Language | Primary Verification Mode | Startup & Memory | Multi-Core BFS | Formal Soundness Proofs |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **TLC (`tla2tools.jar`)** | JVM (Java) | Explicit-state BFS/DFS/Sim + liveness | ~0.5–1.5s JVM cold start, 150–400+ MiB RSS | Shared-memory lock-striped FPSet | None (trusted Java code) |
| **`aidenybai/tla-ts`** | Node.js / V8 (TypeScript) | Explicit-state BFS + JIT typed tier (31-bit sets) | ~120–160ms V8 cold start, 93–131 MiB RSS | Typed tier is single-threaded | None (differential tests vs TLC) |
| **Veil (`verse-lab/veil`)** | Lean 4 + SMT solvers | Unbounded inductive invariant proofs + bounded check | Lean elaborator + external SMT | N/A (SMT-backed) | Mechanized in Lean 4 (SMT trusted) |
| **`tla-lean`** | Native AOT Lean 4 (C/LLVM, **zero deps**) | Explicit-state BFS (typed tier + interpreter), DFID, Sim, Tarjan liveness, native TLAPM prover, `--statechart-json` | **~4ms** cold start, **7–18 MiB** RSS | Persistent-worker double-buffered BSP (`Std.Barrier`) | **50 kernel-checked theorems** (zero `sorry`, zero custom axioms) |

### Why Zero-Dep Native Lean 4 + Borrowed Veil Techniques Wins

1. **Zero runtime tax**: Lean 4 compiles pure monomorphic code via LCNF -> C -> native ARM64/x86_64 binaries. Starting `.lake/build/bin/tla-lean` on `DieHard` or `Peterson` finishes full parsing, exploration, and trace formatting in **3.9–4.0 ms** — before V8 (`tla-ts`, ~122 ms) or the JVM (`tlc`, >500 ms) has even finished loading its standard library.
2. **Perceus reference counting (FBIP) beats GC on state-space workloads**: Model checkers churn millions of short-lived candidate states while mutating a giant visited set and frontier. With Perceus, when a `ByteArray` or `Array` has reference count `m_rc == 1`, Lean's runtime mutates it **in place** with zero garbage collector pause and `7.3x–14.1x` lower peak RSS than V8.
3. **Veil's runtime insights without Veil's dependency weight**: Rather than pulling Veil + Mathlib + SMT binaries into root `lakefile.toml` (which would bloat builds and break lightweight Reservoir consumption), `tla-lean` borrows Veil's two sharpest systems tricks directly in pure `Init`/`Std` Lean 4:
   - **63-bit unboxed tagged-scalar `Nat` fingerprints (`fp63`)** so visited sets never heap-box `UInt64` keys inside polymorphic arrays/maps.
   - **Compact `LogEntry` / parent-index trace recovery** so fast BFS does not retain decoded `TlaValue` objects for every explored state.
   - And for users who want to escalate a finite check to unbounded inductive SMT proofs, `tla-lean --emit-veil` generates a starter Veil module (`Tla.Engine.emitVeilSkeleton`) with zero compile-time dependency on Veil.
4. **Proofs live alongside and *inside* the hot path**: `Tla/Engine/TypedExec.lean` and `Tla/Engine/TypedIR.lean` directly import kernel-verified `Tla.Proofs.BitSet64` (with SWAR popcount proved equivalent to exact bit count) and rely on `Tla.Proofs.parent_skip_disjoint_sound` to skip unchanged invariant conjuncts on every successor transition.

### Verified Benchmark Snapshot (`hyperfine 2.0.0`, Apple M4 Max 16-core, Node v26.13.0)

Protocol: `--warmup 3 --runs 5` interleaved, `-fp 0 -seed 0`, 100% exact parity gated on `verdict`, `generated`, `distinct`, and `depth` before timing (`bench/run_bench.sh`):

| Spec | Verdict | Generated | Distinct | Depth | `tla-ts` 1w (s) | `tla-lean` 1w (s) | `tla-lean` 8w (s) | Peak RSS (TS / Lean 1w) | Best Speedup |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Commit` | ok | 2,304,538 | 282,251 | 23 | 0.6033 | 0.2884 | **0.2162** | 130.6 / 17.9 MiB (7.3x) | **2.79x** |
| `Philosophers` | ok | 524,551 | 128,889 | 51 | 0.2544 | 0.1212 | **0.1038** | 117.8 / 15.9 MiB (7.4x) | **2.45x** |
| `Queue` | ok | 87,361 | 44,044 | 15 | 0.1559 | **0.0184** | 0.0192 | 111.2 / 10.5 MiB (10.6x) | **8.47x** |
| `Bakery` | ok | 67,362 | 26,334 | 80 | 0.1594 | **0.0406** | 0.0471 | 111.7 / 10.1 MiB (11.1x) | **3.93x** |
| `TwoPhaseCommit` | ok | 8,258 | 1,568 | 14 | 0.1335 | **0.0056** | 0.0073 | 104.3 / 9.0 MiB (11.6x) | **23.95x** |
| `EWD840` | ok | 9,374 | 1,046 | 12 | 0.1352 | 0.0422 | **0.0411** | 107.1 / 7.6 MiB (14.1x) | **3.29x** |
| `Peterson` | ok | 45 | 26 | 8 | 0.1231 | **0.0040** | 0.0047 | 93.1 / 8.8 MiB (10.6x) | **30.81x** |
| `DieHard` | inv-viol | 73 | 14 | 7 | 0.1225 | **0.0039** | 0.0045 | 93.6 / 8.8 MiB (10.6x) | **31.81x** |

---

## 2. End-to-End Architecture & Module Dependency Graph

The library is strictly layered in `Tla.lean` so lower layers never import upper layers, proofs sit alongside the layers they verify, and dev/profiling dependencies stay isolated in `bench/`:

```mermaid
flowchart TD
    Main["Main.lean + Tla/Cli.lean (CLI & TLC Framing)"]
    Syntax["Tla/Syntax/ (Ast, Token, Lexer, Parser, Config, Pretty)"]
    Core["Tla/Core/ (Value, Fingerprint, StdModules, Env, Eval)"]
    ProofsBase["Tla/Proofs/ (Bitmask, BfsSoundness, LivenessSoundness)"]
    ProofsTop["Tla/Proofs/ (ValueOrder, Tlapm)"]
    EngineLow["Tla/Engine/ (StateTable, Tarjan, TypedExec, TypedIR)"]
    EngineHigh["Tla/Engine/ (Liveness, Bfs, Statechart)"]
    Skill[".agents/skills/tla-statechart/ (pstack Stage 2 Pipeline)"]
    Bench["bench/ (Isolated LeanProfiler + hyperfine Workspace)"]

    Main --> EngineHigh
    Main --> ProofsTop
    Main --> Syntax
    EngineHigh --> EngineLow
    EngineHigh --> Core
    EngineLow --> ProofsBase
    EngineLow --> Core
    ProofsTop --> Core
    ProofsTop --> Syntax
    ProofsTop --> ProofsBase
    Core --> Syntax
    Skill --> Main
    Bench --> Main
```

### Complete Module Map

| Layer | Files | Responsibility |
| :--- | :--- | :--- |
| **Root & CLI** | `Tla.lean`, `Tla/Version.lean`, `Tla/Cli.lean`, `Main.lean` | Umbrella export, TLC + `tla-lean` CLI parser, exact TLC exit codes (`0/1/10/11/12/13/14/75/76/77/150/151/152/255`), `-tool` `@!@!@STARTMSG`/`@!@!@ENDMSG` framing, JSON summaries. |
| **Syntax** | `Tla/Syntax/{Ast,Token,Lexer,Parser,Config,Pretty}.lean` | `ByteArray`-backed lexer, SANY layout-sensitive Pratt parser, full `.cfg` parser, round-trip pretty printer. |
| **Core** | `Tla/Core/{Value,Fingerprint,StdModules,Env,Eval}.lean` | Canonical `TlaValue`, lazy sets, TLC `FP64` + Veil `fp63`, 12 standard modules, `EXTENDS`/`INSTANCE` loader, call-by-name expression & action solver. |
| **Proofs** | `Tla/Proofs/{Bitmask,BfsSoundness,LivenessSoundness,ValueOrder,Tlapm}.lean` | Kernel-checked `BitSet64`, BFS soundness/completeness & parent-skip, lasso refutation, `ValueOrder`/`EXCEPT` domain preservation, native `tla-lean prove` prover + `.lean` certificate emitter. |
| **Engine** | `Tla/Engine/{StateTable,Tarjan,TypedExec,TypedIR,Liveness,Bfs,Statechart}.lean` | Open-addressing `FastFpSet`/`FastFp63Set`, unboxed `TypedIR` compiler & persistent BSP parallel BFS, iterative Tarjan SCC + Manna-Pnueli liveness, `--statechart-json`, `-dump dot,actionlabels`, `--emit-veil`. |
| **Verification & Tooling** | `Tests/Suite.lean`, `scripts/diff_harness.mjs`, `bench/`, `.agents/skills/tla-statechart/` | 95 pure Lean unit tests, Node differential harness vs `tla-ts` & 61k TLC recordings, isolated `LeanProfiler` + `hyperfine` suite, zero-Java `pstack` statechart skill. |

---

## 3. `Tla/Syntax/`: SANY Layout-Sensitive Parsing, Precedence Ranges & `.cfg`

TLA+ is famously tricky to parse because it combines **2D indentation-sensitive bullet lists** with **partial-order precedence ranges** (not a flat total order of numeric precedences!). `Tla/Syntax/` reproduces SANY's exact rules in pure, computable Lean 4.

### 3.1 `ByteArray` Lexing & Tab-Width-8 Columns (`Token.lean`, `Lexer.lean`)

- `Lexer.tokenizeModule` and `Lexer.tokenizeExpr` scan raw UTF-8 `ByteArray` bytes by index (no `String.toList` allocations).
- Tracks 1-based `Pos` (`line`, `column`, `offset`), advancing `column` to the next multiple of 8 on `\t` (matching SANY's tab-width-8 visual column convention required by bulleted junction lists).
- Normalizes both ASCII and Unicode operators (`\in`/`∈`, `\A`/`∀`, `\E`/`∃`, `<<`/`⟨`, `[]`/`□`, `<>`/`◇`, `~>`/`↝`, `=>`/`⇒`, `<=>`/`⇔`) into canonical tokens, supports nested `(* ... *)` and `\*` comments, `\b`/`\o`/`\h` numerals, proof step tokens (`<1>2.`, `<*>`, `<+>`), and extracts embedded monolith `---- CONFIG ... ----` blocks into `Module.embeddedConfig`.
- Enforces SANY lexical edge cases verified against 210 negative SANY tests (e.g., rejecting tabs between `----` and `MODULE`).

### 3.2 Layout-Sensitive `/\` and `\/` Junction Lists (`Parser.lean`)

In TLA+, an aligned column of `/\` or `\/` tokens creates an implicit parenthesized block whose items extend until a token appears at or to the left of the bullet's visual column:

```tla
Next == /\ x < 10
        /\ \/ /\ y = 0
              /\ y' = 1
           \/ /\ y = 1
              /\ y' = 0
```

`ParserState` (`Tla/Syntax/Parser.lean`) implements this cleanly with an **offside column stack**:

```lean
structure ParserState where
  tokens          : Array Token
  cursor          : Nat := 0
  offsideCols     : Array Nat := #[]
  recursiveScopes : Array (Array Ident) := #[#[]]
  proofLevels     : Array Int := #[]
  lastOp          : Option Prec := none
  precedingOp     : Option Prec := none
```

- When a bulleted `/\` or `\/` list begins at column `col`, the parser pushes `col` onto `offsideCols`.
- `peek` checks the top of `offsideCols`: if the next raw token is strictly to the left of (or at, depending on context) the active bullet column, `peek` synthesizes a virtual end-of-item boundary so inner expressions terminate cleanly without consuming the sibling bullet or outer declaration.
- Nested junction lists simply push a strictly larger column onto `offsideCols` and pop on exit.

### 3.3 SANY Precedence Ranges `(low, high)` & Conflict Detection (`Parser.lean`, `Pretty.lean`)

Unlike C or Lean where every operator has a single precedence number, SANY assigns each operator a **precedence interval `[low, high]`** (`Parser.Prec`, `Parser.InfixInfo` in `Tla/Syntax/Parser.lean`):

| Operator(s) | SANY Range `(low, high)` | Associativity | Example Conflict |
| :--- | :---: | :--- | :--- |
| `=>` | `(1, 1)` | non-assoc | `a => b => c` |
| `<=>`, `~>`, `-+->` | `(2, 2)` | non-assoc | `a <=> b <=> c` |
| `/\`, `\/` | `(3, 3)` | left-assoc | — |
| Prefix `[]`, `<>`, `ENABLED`, `UNCHANGED` | `(4, 15)` | prefix | `<>x = 3` (overlaps `=` at `(5, 5)`!) |
| Relations `=`, `#`, `<`, `\in`, `\subseteq` | `(5, 5)` | non-assoc | `a = b = c` |
| `\cdot` | `(5, 14)` | left-assoc | overlaps relations & arithmetic |
| `\cup`, `\cap`, `\` | `(8, 8)` | `cup`/`cap` assoc, `\` non-assoc | — |
| Prefix `SUBSET`, `UNION`, `DOMAIN` | `(10, 13)` | prefix | `SUBSET A \cup B` vs `SUBSET (A \cup B)` |
| `+`, `++`, `\oplus` | `(10, 10)` | left-assoc | — |
| `%` | `(10, 11)` | non-assoc | overlaps `+` (`10`) and `-` (`11`) |
| `\X` | `(10, 13)` | non-assoc | — |
| `-` | `(11, 11)` | left-assoc | — |
| `*`, `\o`, `\div`, `/` | `(13, 13)` | `*`/`\o` assoc | — |
| `^` | `(14, 14)` | non-assoc | — |

**Why ranges matter for both parsing AND pretty-printing**:
- Two operators with overlapping intervals (`a.low ≤ b.high ∧ b.low ≤ a.high`) are **incomparable** and must raise a SANY `Precedence conflict` parse error unless parenthesized (tracked via `lastOp` / `precedingOp` in `ParserState`).
- Consequently, `Tla/Syntax/Pretty.lean` uses full `(low, high)` tables (`unaryPrecRange`, `binaryPrecRange`): when printing `<>(x = 3)`, `<>` has `high = 15`, so any operand with `low ≤ 15` (like `=` at `5`) **must** be wrapped in parentheses to guarantee round-trip parsing `parseModule (prettyModule m) == ok m`. (This exact bug was caught live by `Tests/Suite.lean` on `LivenessFairness.tla` and fixed in `Pretty.lean`!)

### 3.4 TLC `.cfg` Parser (`Tla/Syntax/Config.lean`)

`parseConfig : String → (tlc174 : Bool := false) → Except ConfigError ModelConfig` parses every TLC configuration directive into `ModelConfig`:
- `INIT`, `NEXT`, `SPECIFICATION`
- `INVARIANT` / `INVARIANTS`, `PROPERTY` / `PROPERTIES`
- `CONSTRAINT` / `CONSTRAINTS`, `ACTION_CONSTRAINT` / `ACTION_CONSTRAINTS`
- `CONSTANT` / `CONSTANTS`: value assignments (`C = val`, `C = [Mod] val`, `Op(a, b) = val` with nested sets, model values, strings, ints, bools) AND operator overrides (`Op <- Target`, `Op <- [Mod] Target`)
- `SYMMETRY`, `VIEW`, `ALIAS`, `CHECK_DEADLOCK TRUE|FALSE`, `POSTCONDITION`, `POSSIBLE`, `PERIODIC`

---

## 4. `Tla/Core/`: Canonical Values, Lazy Sets, TLC FP64, Veil `fp63` & Action Solving

### 4.1 Canonical `TlaValue` & Equivalence-Class Ordering (`Tla/Core/Value.lean`)

In TLA+, mathematical equality equates distinct syntactic representations:
- Tuple `<<10, 20>>` equals function `(1 :> 10 @@ 2 :> 20)` (domain `1..2`).
- Record `[a |-> 1, b |-> 2]` equals function `("a" :> 1 @@ "b" :> 2)`.
- Empty tuple `<<>>`, empty record `[]`, and empty function all equal each other.
- Interval `1..3` equals `{1, 2, 3}`, and `BOOLEAN` equals `{FALSE, TRUE}`.

`TlaValue` keeps fast specialized constructors (`tuple`, `record`, `fn`, `set`, `interval`, `lazySet`) while `TlaValue.cmp` unifies them via **equivalence-class `kindTag`s**:

| `kindTag` | Constructors in Class | Canonical Comparison Key |
| :---: | :--- | :--- |
| `0` | `.modelVal` | Name string (TLC orders model values first) |
| `1` | `.bool` | `false < true` |
| `2` | `.int` | Arbitrary-precision `Int` order |
| `3` | `.str` | UTF-8 lexicographical order |
| `4` | `.set`, `.interval`, `.lazySet .boolean` | `(cardinality, sortedElements)` via zero-alloc `cmpIntervalVsArray` / `cmpBooleanVsArray` |
| `5` | `.tuple`, `.record`, `.fn` | `(domainSize, sortedDomainKeys, rangeValues)` via `cmpTupleKeysVsFn` / `cmpRecordKeysVsFn` |
| `6` | Other `.lazySet` (`nat`, `int`, `string`, `subset`, `funcSet`, `recSet`, `product`, `seqSet`, `union`, `setOp`) | `(lazySetTag, structural args)` |
| `7` | `.opVal` | `(name, arity, id)` |

**Key invariants maintained by smart constructors** (all total and kernel-checkable so `Tla/Proofs/ValueOrder.lean` verifies them directly):
- `.set elems`: strictly sorted by `TlaValue.cmp`, deduplicated (`mkSet`, `insertSorted`, `dedupSorted`, binary search via `lowerBound` / `findSortedIdx` / `setMem`).
- `.record fields`: strictly sorted by field name (`mkRecord`, `dedupSortedRecord`, binary search via `findRecordFieldIdx`).
- `.fn entries`: strictly sorted by domain key (`mkFn`, `dedupSortedFn`, binary search via `findFnKeyIdx`).
- `hashValue` mirrors the exact same equivalence classes so `tlaEqual a b = true` implies `hashValue a = hashValue b` across `tuple`/`record`/`fn` and `set`/`interval`/`BOOLEAN`.

### 4.2 Lazy vs Eager Sets & Infinite-Domain Functions (`Value.lean`, `Eval.lean`)

Eagerly materializing `SUBSET S`, `[D -> R]`, `S \X T`, `Nat`, `Int`, `STRING`, or `Seq(S)` would either OOM or fail on infinite domains. `tla-lean` handles them lazily at two levels:
1. **`LazySet` in `TlaValue`**: `isMember` checks membership in `O(1)` or structural recursion without materializing (e.g., `f \in [D -> R]` checks `DOMAIN f = D` and `∀ k, f[k] \in R`; `x \in (A \cap B)` checks both sides; finite ∩ infinite enumerates only the finite side!). Enumeration (`toSetArray`) enforces `maxSetSize` (default `1,000,000`).
2. **Closure-backed lazy functions & filters in `Eval.lean`** (`ClosureEntry.lazyFn`, `ClosureEntry.lazyFilter`): Enables infinite-domain recursive definitions like `F[n \in Nat] == IF n = 0 THEN 0 ELSE F[n - 1] + 1` and `{x \in Nat : x < 10}` without modifying `TlaValue` constructors (keeping `Tla/Proofs/ValueOrder.lean`'s proofs untouched!).
3. **Canonicalization at BFS boundaries (`normalizeState` in `Bfs.lean`)**: Before hashing/comparing full states in the general interpreter, finite enumerable `.lazySet`s (like `S \ {x}`) are materialized into canonical `.set` arrays so two states containing equal sets represented differently never split into duplicate BFS states.

### 4.3 Dual Fingerprinting: Bit-Exact TLC `FP64` vs Veil's 63-Bit Tagged-Scalar `fp63` (`Tla/Core/Fingerprint.lean`)

`tla-lean` implements **two** fingerprinting engines for two different jobs:

1. **Bit-exact TLC `FP64` Rabin polynomial fingerprinting (`FP64Table`, `fp64ExtendValue`, `fp64State`)**:
   - Contains all 131 irreducible degree-64 polynomials (`fp64Polynomials`, matching TLC `-fp 0..130`).
   - Uses 4-way slice-by-4 lookup tables (`slice0..slice3`, 256 entries each) to process 32 bits per iteration (`fp64ExtendUInt32`) with exact TLC tag bytes (`0=Bool`, `1=Int`, `3=String`, `5=SetEnum`, `9=FcnRcd`, `21=ModelVal`) and signed-64 decimal formatting (`fp64ToSignedString`) for DOT node IDs and `TLCFP`.
2. **Veil's 63-bit unboxed tagged-scalar `Nat` fingerprint (`fp63`)**:
   ```lean
   @[inline] def fp63 (h : UInt64) : Nat :=
     (h &&& 0x7fffffffffffffff).toNat
   ```
   **Why this matters on 64-bit Lean 4**:
   ```
   64-bit lean_object* word layout:
   ┌───────────────────────────────────────────────────────────────┬───┐
   │  63-bit unsigned integer value (for Nat < 2^63)               │ 1 │  ← ZERO heap allocation!
   └───────────────────────────────────────────────────────────────┴───┘
   ┌───────────────────────────────────────────────────────────────┬───┐
   │  64-bit pointer to heap lean_object (for UInt64 in Array α)   │ 0 │  ← 16B malloc + atomic RC!
   └───────────────────────────────────────────────────────────────┴───┘
   ```
   In Lean 4, polymorphic containers (`Array α`, `Std.HashMap α β`, `Std.HashSet α`) store elements as `lean_object*`. A `UInt64` stored inside `Array UInt64` or `Std.HashSet UInt64` must be **boxed on the heap** (`lean_box_uint64`) — allocating 16 bytes + reference-count traffic per entry! By contrast, any `Nat < 2^63` is stored directly inside the pointer word itself (`(val << 1) | 1`, `lean_is_scalar == true`) with **zero heap allocation and zero RC operations**. Masking a 64-bit SplitMix64 hash to 63 bits (`fp63_lt_bound`) keeps collision probability negligible (~`n^2 / 2^64`) while making `Array Nat` in `FastFp63Set` as tight as a C `uint64_t[]` array!

### 4.4 Call-by-Name Action Solving & Standard Modules (`Env.lean`, `Eval.lean`, `StdModules.lean`)

Evaluating a TLA+ action `Next` is not simple expression evaluation — it is **nondeterministic relational solving** for primed variables `x'`:
- `evalInit` and `evalAction` maintain partial next-state assignments (`Array (Option TlaValue)`), branching on disjunctions `\/`, `\E x \in S`, `x' \in S`, `x' \subseteq S`, `IF`/`CASE`, and deferring primed guard conjuncts (`x' > 0`) until `x'` is bound.
- **Call-by-name action thunks (`LocalBinding` in `solveOpAction` / `solveSubexprAction`)**: When a spec writes `M == INSTANCE Moves; Jump == M!Jump(x, x')` where `Moves.Jump(a, b) == b = a + 3`, eagerly evaluating argument `x'` would fail with `[UNASSIGNED_VAR]`. Instead, `solveOpAction` binds `b` to a call-by-name thunk referencing `x'`, so `b = a + 3` solves `x' := x + 3` cleanly.
- **Strictly sequential `UNCHANGED` (`solveUnchanged`)**: `UNCHANGED <<x, x + 1>>` processes tuple elements strictly left-to-right, assigning `x' := x` before verifying `(x + 1)' = x + 1` (while `UNCHANGED <<x + 1, x>>` errors, matching TLC).
- **Top-level action splitting (`splitNextActions` in `Env.lean`)**: Decomposes `Next` into named `ActionDisjunct`s (preserving operator names and `\E` parameter bindings like `RMPrepare(r1)`) for both `-dump dot,actionlabels` and `pstack` `--statechart-json`.
- **12 Standard Modules (`StdModules.lean`)**: `Naturals`, `Integers` (floor `\div`, Euclidean `%`), `Sequences` (including TLC string `Len`/`\o`/`Tail`/`SubSeq`), `FiniteSets`, `Bags`, `TLC` (with Java-compatible 48-bit LCG RNG for `-simulate -seed`), `TLCExt`, `Randomization`, `Json`, `TransitiveClosure` (`Warshall`), `AnySet`.

---

## 5. `Tla/Proofs/`: 50 Kernel-Checked Theorems Wired into the Runtime

Every single proof in `Tla/Proofs/` obeys three hard rules enforced in CI:
1. `autoImplicit = false` and `relaxedAutoImplicit = false`.
2. **Zero `sorry`**, zero `axiom`, zero `implemented_by`, zero `unsafe`.
3. **Zero extra axioms** under `#print axioms` — no `bv_decide`, no `native_decide`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`. Every theorem depends exclusively on standard Lean axioms (`[]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]`).

### How the 5 Proof Modules Connect to the Engine

```mermaid
flowchart LR
    Bitmask["Tla/Proofs/Bitmask.lean (BitSet64 + SWAR card_eq_count)"]
    BfsProof["Tla/Proofs/BfsSoundness.lean (bfsCheck + parent_skip_disjoint_sound + fp63_lt_bound)"]
    LiveProof["Tla/Proofs/LivenessSoundness.lean (Lasso + 4 Refutation Theorems)"]
    ValProof["Tla/Proofs/ValueOrder.lean (dedupSorted + insertSorted + EXCEPT Domain)"]
    Tlapm["Tla/Proofs/Tlapm.lean (Verified Prop + Set + LIA Prover + .lean Certs)"]

    TypedIR["Tla/Engine/TypedExec.lean + TypedIR.lean"]
    CoreVal["Tla/Core/Value.lean + Fingerprint.lean"]
    Tarjan["Tla/Engine/Tarjan.lean + Liveness.lean"]
    MainProve["Main.lean (tla-lean prove --emit-cert)"]

    Bitmask -- "imported directly at runtime" --> TypedIR
    BfsProof -- "justifies activeInvs bitmask skip + fp63" --> TypedIR
    ValProof -- "verifies runtime functions directly" --> CoreVal
    LiveProof -- "specifies GraphLasso soundness" --> Tarjan
    Tlapm -- "executed directly by CLI" --> MainProve
```

### Module-by-Module Breakdown

1. **`Tla/Proofs/Bitmask.lean` (Imported Directly by `TypedExec` & `TypedIR`)**:
   - Defines `structure BitSet64 where bits : UInt64` with `@[inline]` bit operations (`empty`, `singleton`, `insert`, `erase`, `mem`, `union`, `inter`, `diff`, `isSubset`, `isEmpty`, `disjoint`, `popcount64`, `card`, `ofFinList`, `toFinList`, `fold`, plus `*Nat` helpers).
   - Proves exact refinement to `Fin 64 -> Bool` (`mem_empty`, `mem_singleton`, `mem_insert`, `mem_erase`, `mem_union`, `mem_inter`, `mem_diff`, `isSubset_iff`, `isEmpty_iff`, `disjoint_iff`) and Boolean algebra laws (`union_comm`, `union_assoc`, `inter_comm`, `inter_assoc`, `inter_union_distrib`, `subset_antisymm`).
   - **Kernel-checked 64-bit SWAR popcount (`card_eq_count`) without `bv_decide`**:
     Instead of trusting an external SAT solver or `Lean.ofReduceBool`, the proof splits `x : UInt64` into 8 independent bytes `pack8 b0..b7`, verifies the 3-stage single-byte SWAR formula over all 256 byte values in a **16x16 kernel `decide` grid** (recursion depth 16, ~2 ms), proves zero cross-byte borrow/carry via `a + 256 * q` splitting (`swar1_byte_step`, `swar2_shift_step`, `swar3_byte_step`), and closes the `x3 * 0x0101010101010101 >>> 56` horizontal sum with explicit quotient-remainder linear arithmetic (`nat_swar4_mul`) + `Nat.add_assoc`.

2. **`Tla/Proofs/BfsSoundness.lean`**:
   - Defines abstract labeled transition system `TS S A`, inductive `Reachable ts s`, inductive `ValidTrace ts s0 trace sEnd`, and total computable `bfsCheck`.
   - Maintains a **tri-color BFS invariant (`BfsInv`)**: every visited state is either still queued (gray) or expanded (black: `inv s = true` and all `ts.next s` successors are visited).
   - Proves `validTrace_reachable`, `bfs_visited_reachable`, `bfs_counterexample_sound` (both invariant violation and deadlock), and `bfs_complete_safe` (`bfsCheck ... = .safe vis -> ∀ s, Reachable ts s -> inv s = true`).
   - Proves **`parent_skip_sound`** and **`parent_skip_disjoint_sound`**: if invariant `inv` reads only variable slots in `M : BitSet64` (`DependsOnlyOn inv M`), an action writes only slots in `W : BitSet64` (`ModifiesOnly W parent child`), and `M.disjoint W = true` (`(M &&& W) == 0`), then `inv parent = true -> inv child = true`. This directly justifies `TypedExec`'s `precomputeActiveInvs` optimization!
   - Proves **`fp63_lt_bound`**: `∀ h : UInt64, (h &&& 0x7fffffffffffffff).toNat < 2 ^ 63`.

3. **`Tla/Proofs/LivenessSoundness.lean`**:
   - Defines `InfiniteRun S`, `ValidRun ts run`, `Lasso S` (`prefix_`, `cycle`, `cycle_ne`), `Lasso.toRun`, `ValidLasso`, and temporal operators `Always`, `Eventually`, `AlwaysEventually`, `EventuallyAlways`, `LeadsTo`.
   - Proves `lasso_validRun`, `lasso_refutes_eventually`, `lasso_refutes_always_eventually`, `lasso_refutes_eventually_always`, and `lasso_refutes_leads_to` (+ `_cycle` and `_prefix` corollaries).

4. **`Tla/Proofs/ValueOrder.lean` (Directly Verifies `Tla.Core.Value` & `Fingerprint`)**:
   - Proves `cmp_refl`, `tlaValue_beq_refl`, `lowerBound_le_size`, `lowerBound_spec`, `findSortedIdx_sound`, `setMem_sound`, `setMem_iff`, `insertSorted_size`, `insertSorted_mem_self`, `insertSorted_mem_preserved`, `insertSorted_preserves_strictSorted`.
   - Proves `dedupSorted_size_le`, `dedupSorted_subset`, `dedupSorted_covers`, `dedupSorted_adj_ne`, `dedupSorted_preserves_sorted`, `dedupSorted_strictSorted`, `dedupSorted_mem_iff`, `mkSet_is_set`, `mkSetCanonical_mem_iff`, and `mkSetByInsert_spec`.
   - Proves **unconditional `EXCEPT` domain & key preservation**: `exceptSingle_record_keys_eq`, `exceptSingle_fn_keys_eq`, `exceptSingle_tuple_size_eq`, `exceptSingle_preserves_domain`, and multi-level `exceptUpdate_preserves_domain` (`DOMAIN out = DOMAIN fnVal` for any non-empty update path), plus `core_fp63_lt_bound`.

5. **`Tla/Proofs/Tlapm.lean` (Powers `tla-lean prove` & `--emit-cert`)**:
   - Extracts proof obligations (`extractObligations`) from `THEOREM`/`LEMMA`/`PROPOSITION`/`COROLLARY`, `ASSUME ... PROVE`, `NEW x \in S`, `OMITTED`, and hierarchical TLAPS `ProofStep` trees (`<1>1.`, `HAVE`, `TAKE`, `CASE`, `SUFFICES`, `QED`).
   - Discharges obligations via 4 backends backed by kernel-checked soundness theorems:
     - **Propositional Shannon-splitting tableau**: `PropForm.checkTaut_sound` & `PropForm.checkEntails_sound`.
     - **Set-algebraic reducer** (`A \cap (B \cup C) = (A \cap B) \cup (A \cap C)`, `(A \cap B) \subseteq A`): translates to membership `PropForm`, proved over arbitrary universe `U` by `SetExpr.checkEq_sound` & `SetExpr.checkSubset_sound`.
     - **Linear integer arithmetic normalizer + conic Farkas witness**: `LinExpr.eval_normalize`, `eq_of_sub_zero`, `le_of_sub_nonneg`, `lt_of_sub_pos`, `nonneg_of_comb`.
     - **Finite-domain exact evaluator (`evalSimple`)**: discharges or refutes closed ground & bounded-quantifier obligations (`\A x \in 1..5 : ...`).
   - `emitLeanCertificate` emits a standalone `.lean` proof certificate invoking `PropForm.checkTaut_sound ... (by decide)` that independently typechecks under `lake env lean`.

---

## 6. `Tla/Engine/`: Unboxed `TypedIR`, `FastFp63Set`, Persistent BSP Parallel BFS, Tarjan Liveness & Statecharts

### 6.1 Unboxed Flat State Layout & `TypedIR` (`TypedExec.lean`, `TypedIR.lean`)

When `checkModel` (`Tla/Engine/Bfs.lean`) starts, it tries `compileTypedSpec` (`Tla/Engine/TypedIR.lean`) whenever the spec is pure (no `Print`/`TLCSet`/`RandomElement`/`ENABLED`), has ≤64 variables, no `SYMMETRY`/`VIEW`, and no `-dump`/`-coverage`. If compilation returns `none` — or if any runtime op hits `EvalStatus.deopt` (e.g., sequence length > 7 or division by zero) — `checkModel` transparently falls back to the general `TlaValue` interpreter with zero semantic drift!

#### Fixed-Stride `ByteArray` State Layout (`StateLayout`)

Instead of an `Array TlaValue` of heap-allocated trees, every state is packed into a single fixed-stride `ByteArray` (stride padded to a multiple of 8 bytes) stored contiguously in a `StateArena`:

| `SlotKind` | Byte Size | Alignment | Physical Encoding |
| :--- | :---: | :---: | :--- |
| `.u8Bool` | 1 | 1 | `0` or `1` |
| `.u8Atom atoms` | 1 | 1 | Interned ID `0..255` via `AtomTable` |
| `.i64` | 8 | 8 | Two's-complement `Int64` (little-endian `UInt64`) |
| `.bitset64 univ` | 8 | 8 | Kernel-verified `BitSet64.bits` (**up to 64 elements** — 2x wider than `tla-ts`'s 31-bit sets!) |
| `.smallSeq8 atoms` | 8 | 8 | Packed in ONE `UInt64`: byte 0 = length (`0..7`), bytes 1..7 = up to 7 byte-atom IDs (triggers `.deopt` if len > 7) |
| `.denseU8 dom ...` | `dom.size` | 1 | Contiguous array of `Bool`/`u8Atom` indexed by static domain slot `0..dom.size-1` |
| `.denseI64 dom` | `dom.size * 8` | 8 | Contiguous array of LE `Int64` |
| `.denseBitSet64 dom univ` | `dom.size * 8` | 8 | Contiguous array of `BitSet64` (powers `Bakery`'s `unchecked \in [Procs -> SUBSET Procs]`!) |

#### Compile-Time Optimizations in `TypedIR`
- **Type & universe inference (`collectVarHints`)**: Scans initial states, `TypeOK`-like invariant conjuncts (`v \in S`, `v \subseteq S`, `v \in [D -> R]`, `v \in Seq(S)`), and `Next` AST to build closed `AtomTable`s (e.g., `Messages` in `Commit`, `Items` in `Queue`, `{"thinking", "hungry", "eating"}` in `Philosophers`).
- **Operator inlining & existential unrolling**: Inlines non-recursive operators and unrolls constant `\E p \in Procs` into flat straight-line `TAction`s (`guards : Array TGuard`, `updates : Array TUpdate`, optional `nonDet` choice, `writeMask : BitSet64`).
- **Parent-skip invariant specialization (`precomputeActiveInvs`)**: Splits invariants into conjuncts, computes each conjunct's `readMask : BitSet64` via `exprDependsOnVars`, and precomputes `act.activeInvs` = only conjuncts where `!inv.readMask.disjoint act.writeMask` — justified sound by `Tla.Proofs.parent_skip_disjoint_sound`!
- **Peephole opcodes**: Specialized `TGuard` (`bitSet`, `allOf`, `eqU8`, `eqU64`, ...) and `TUpdate` (`.andNotU64Const`, `.orU64Const`, constant-folded `.readU8`/`.readU64` instead of `.readDenseU8`/`.readDenseU64`) execute straight out of the `ByteArray` without allocating intermediate `TExpr` values.

### 6.2 Zero-Allocation Open-Addressing Fingerprint Sets (`Tla/Engine/StateTable.lean`)

`StateTable.lean` provides two zero-bounds-check linear-probing hash sets (load factor `5/8 = 62.5%`, power-of-2 capacity up to `2^27`):
- **`FastFpSet`**: Backed by a flat `ByteArray` storing packed little-endian `UInt64` keys via `readUInt64LESlot`/`writeUInt64LESlot` using proof-carried unchecked `ByteArray.uget`/`uset`.
- **`FastFp63Set`** (used by both single-threaded and parallel typed BFS): Backed by `Array Nat` storing Veil 63-bit tagged-scalar `Nat`s (`fp63OfUInt64 h < 2^63`).
  - Carries structural proof witnesses `hMaskSize : mask.toNat < slots.size` and `hCapMask : mask.toNat + 1 = cap`, enabling **zero-bounds-check** `slots.uget`/`slots.uset` (compiling to single `ldr`/`str` instructions).
  - Separates **`probeIfAbsent : FastFp63Set -> Nat -> USize`** from **`insertAbsentAt : FastFp63Set -> USize -> Nat -> FastFp63Set`**:
    - If `fp63` is already seen (~80–90% of transitions!), `probeIfAbsent` returns unboxed sentinel `s.capU` with **zero heap allocation and zero memory writes** — and we skip evaluating invariants on already-visited states!
    - If absent, `probeIfAbsent` returns the exact empty slot `USize`, we check only `act.activeInvs`, and `insertAbsentAt` writes directly to `slot` without re-probing!
- **Compact trace storage**: `CompactTraceLog` / `BitTraceLog` store compact parent links instead of decoded `TlaValue`s; on violation, `reconstructTypedTrace` replays only the winning path and decodes states with `StateLayout.decodeState` strictly on the cold error path.

### 6.3 Persistent-Worker Double-Buffered BSP Parallel BFS (`runTypedBfsParallel`)

Early parallel BFS prototypes that spawn fresh `IO.asTask`s per level or share a global `ShardedFpSet` suffer from two Lean-specific bottlenecks: thread-pool wakeups and **Perceus copy-on-write cascades** whenever an object's `m_rc > 1` across threads.

`runTypedBfsParallel` + `runBspWorker` (`Tla/Engine/TypedExec.lean`) eliminates both with a **persistent-worker Bulk Synchronous Parallel (BSP)** design over `Std.Barrier` (`Std.Sync.Barrier`):

```mermaid
sequenceDiagram
    participant W0 as "Worker 0 (Main Thread, Shard 0)"
    participant W1 as "Worker k (Dedicated Thread, Shard k)"
    participant S0 as "BspRoundSlot curSlot (Double-Buffered)"
    participant B as "Std.Barrier (W threads)"

    Note over W0,W1: Spawn W-1 dedicated threads ONCE; each clones TypedSpec & owns ST (m_rc=1) FastFp63Set + 512 KiB L2 recentCache
    loop Each BFS Level (alternating slot0 / slot1)
        W0->>W0: "MAP: expand myCurLevel; local shard -> ST mySeen directly; remote shard -> 512 KiB L2 recentCache -> outBuckets[dest]"
        W1->>W1: "MAP: expand myCurLevel; local shard -> ST mySeen directly; remote shard -> 512 KiB L2 recentCache -> outBuckets[dest]"
        W0->>S0: "Publish outBuckets + error refs"
        W1->>S0: "Publish outBuckets + error refs"
        W0->>B: "Barrier 1 (all MAP finished)"
        W1->>B: "Barrier 1 (all MAP finished)"
        W0->>W0: "Clear prevSlot safely; REDUCE: drain srcBuckets[0] into ST mySeen + myNextLevel"
        W1->>W1: "Clear prevSlot safely; REDUCE: drain srcBuckets[k] into ST mySeen + myNextLevel"
        W0->>B: "Barrier 2 (all REDUCE finished)"
        W1->>B: "Barrier 2 (all REDUCE finished)"
        Note over W0,W1: Check global stop/anyWork in curSlot; swap myCurLevel := myNextLevel
    end
```

#### Four Crucial Systems Tricks Inside `runBspWorker`
1. **100% `m_rc == 1` ST ownership forever**: Every worker owns its own `mySpec` (via `cloneTypedSpec`), `mySeen : FastFp63Set`, `myCurLevel : ByteArray`, `childBuf : ByteArray`, and `myCache : Array Nat`. None of these objects are ever shared with another thread, so Perceus mutates every single one in place with zero atomic refcount instructions (`lean_inc_ref` / `lean_dec_ref` stay non-atomic!).
2. **Swap-out `dummyShardBucket` trick for in-place bucket pushes** (`emitBspCandidateFast`, lines 1517–1520):
   ```lean
   let b := outBuckets[dest]!
   let bks := outBuckets.set! dest dummyShardBucket
   let b' := b.push fp64 cb 0 stride
   (seen, nextLevel, cache', bks.set! dest b', none, none)
   ```
   Without swapping `dummyShardBucket` into `outBuckets[dest]` before `b.push`, both `b` and `outBuckets` hold a reference to the bucket (`m_rc == 2`), forcing Lean to copy the entire `ShardBucket` on every single push! Swapping out drops `b`'s RC to `1`, making `b.push` an O(1) in-place `memcpy`.
3. **512 KiB L2 `recentCache` per worker** (`Array.replicate 65536 0`, indexed by `fp63 &&& 65535`): Before serializing a remote-shard successor into `outBuckets[dest]`, the worker probes its thread-local 65,536-entry direct-mapped cache. Because TLA+ state graphs have high local reconvergence, this filters **~80–90% of remote duplicates** inside L2 cache before cross-thread exchange!
4. **Double-buffered `BspRoundSlot` (`slot0` / `slot1`)**: Even and odd BFS depths alternate between `slot0` and `slot1`. After Barrier 1, every worker is guaranteed done reading `prevSlot`, so clearing `prevSlot` requires no third barrier!

#### Why 1w Wins on Deep/Small Specs While 8w Wins on Wide Specs
- Every BFS level incurs **2 barrier synchronizations** plus cross-shard bucket sweeps (`W × W` mailboxes) plus one-time `W - 1` thread spawn + `cloneTypedSpec`.
- On **wide specs** (`Commit`: 282k distinct / 2.30M generated over 23 levels ≈ **100k transitions/level**; `Philosophers`: 525k generated over 51 levels ≈ **10k transitions/level**), parallel MAP + REDUCE work dominates barrier overhead, making **8w fastest** (`Commit`: 216ms vs 288ms; `Philosophers`: 104ms vs 121ms).
- On **deep/narrow or small specs** (`Bakery`: 67k generated across **80 levels** ≈ 840 transitions/level; `Queue`: 44k distinct in 18ms; `TwoPhaseCommit`: 1.5k distinct in 5.6ms), 160 barrier waits or 8-thread spin-up exceed the few milliseconds of single-core work, so **1w wins** (`Bakery`: 40.6ms vs 47.1ms; `Queue`: 18.4ms vs 19.2ms).

### 6.4 Iterative Tarjan SCC & Temporal Liveness (`Tarjan.lean`, `Liveness.lean`)

- **`classifyProperties` (`Liveness.lean`)** assigns every expression an `exprLevel` (`0=const`, `1=state`, `2=action`, `3=temporal`) and splits `.cfg` `PROPERTY` entries into:
  1. `initialPreds` (level ≤ 1, checked only on initial states)
  2. `stateInvs` (`[]P` where `P` has level ≤ 1, unwrapping `[]NamedInv` to report TLC's `NamedInv` while preserving the `.cfg` property name for `--statechart-json`)
  3. `actionProps` (`[][A]_v` where `A` has level 2)
  4. `safetyTemporal` (safety-like `[](P => []Q)`, checked via 2-phase BFS even under `-lncheck off`)
  5. `liveness` (`<>P`, `[]<>P`, `<>[]P`, `P ~> Q`, and general Manna-Pnueli tableau formulas under `WF_v(A)` / `SF_v(A)` with full TLA+ stuttering semantics and `edgeNextStates` tracking for `VIEW`-merged self-loops).
- **`Tla/Engine/Tarjan.lean`**: Stack-safe iterative `tarjanScc` (explicit `(node, nextEdgeIdx)` call stack — no stack overflow on deep graphs!) plus `findAcceptingLasso` over generalized Büchi `AcceptanceSpec` (`allowedNodes`, `reqStateSets`, `reqEdgePreds`). For every non-trivial accepting SCC, it finds the minimum-distance entry node `c0` via `bfsShortestPaths`, stitches a shortest witness-visiting cycle (`shortestPathInComp` / `shortestPathToEdgeInComp`), and returns a `GraphLasso` directly corresponding to `Tla.Proofs.LivenessSoundness.Lasso`.

### 6.5 `pstack` Statechart Pipeline (`Statechart.lean`, `.agents/skills/tla-statechart/`) & `--emit-veil`

- **`runStatechartJson` (`Tla/Engine/Statechart.lean`)**: Implements `docs/STATECHART_JSON_SPEC.md` (v1) for the bundled `.agents/skills/tla-statechart/` skill (with `.claude/skills -> ../.agents/skills`).
  - Runs a **single-pass** all-rules BFS that continues past violations, records `past` / `excluded` / `ends` for `CONSTRAINT` & `ACTION_CONSTRAINT`, encodes typed `TlaValue`s matching `ir.ts` (`model`, `set`, `interval`, `function` with `printedAs: "tuple" | "record" | "pairs"`), handles `VIEW`/`SYMMETRY`, checks liveness lassos, and prunes to report-only mode above the 500-state Mermaid rendering budget — with **zero Java/JVM/`tla2tools.jar`**!
- **`exportDotGraph`**: Produces TLC-compatible `-dump dot,actionlabels` graphs (including partial flushes on evaluation errors and parameterized action labels like `RMPrepare(r1)`), verified **98/98 (100%)** against `pstack`'s recorded TLC fixture suite.
- **`emitVeilSkeleton`**: Emits a starter `veil module` with `type`, `individual`, `after_init`, `action`, `safety`, `#gen_spec`, and `#check_invariants` directly from the parsed TLA+ module and top-level `Next` disjuncts.

---

## 7. Case Study: Flipping `Bakery` from 5.5x Slower to 3.93x Faster with `LeanProfiler`

One of the cleanest demonstrations of `CLAUDE.md`'s measure-first workflow happened on `bench/specs/Bakery.tla` (`67,362` generated / `26,334` distinct / depth `80`):

1. **Initial Measurement (`dc3bd76`)**:
   - `tla-lean` beat `tla-ts` on 7 of 8 benchmarks (`2.5x–31x` faster), **except `Bakery`**: `tla-lean` took **0.8843 s** vs `tla-ts`'s **0.1610 s** (`5.5x` slower!).
2. **In-Process Phase Attribution via `bench/ProfileMain.lean` (`lean-dojo/LeanProfiler`)**:
   Running `LEAN_PROFILE=1 lake exe tla-profile Bakery` inside the isolated `bench/` Lake workspace produced an exact Perfetto trace and span summary:
   - `compileTypedSpec` returned `none` -> deopted to `interpreterBfs`.
   - `interpreterBfs` consumed **879.73 ms (99.9% of runtime)** and **58,944,256 Lean heartbeats**!
   - Root cause named directly in source: `Bakery` declares `unchecked \in [Procs -> SUBSET Procs]` (a function with set-valued codomain, `.denseBitSet64`), quantifies `\E j \in unchecked[i]`, updates `[unchecked EXCEPT ![i] = @ \ {j}]`, and checks multi-bound `\A` invariants.
3. **Targeted `TypedIR` Fix (`91cb29f`, `Tla/Engine/TypedIR.lean`)**:
   - Added `.denseBitSet64` slot lowering (each process's `SUBSET Procs` stored in one kernel-verified `BitSet64`).
   - Added dynamic bitset-domain `\E j \in unchecked[i]` unrolling guarded by `TGuard.bitSet` (checking bit `j` inside `unchecked[i]` with a single shift + mask!).
   - Added constant-index dense array folding (`.readDenseU8`/`.readDenseU64` -> direct `.readU8`/`.readU64`), `.denseBitSet64` `EXCEPT` bitmask peepholes (`.andNotU64Const` / `.orU64Const`), and multi-bound `\A` unrolling to `TGuard.allOf`.
4. **Before vs After Verified Results**:

| Metric (`bench/specs/Bakery.tla`) | Before (`dc3bd76`, `interpreterBfs`) | After (`91cb29f`, `typedBfs` 1w) | Delta |
| :--- | ---: | ---: | ---: |
| `LeanProfiler` BFS span | 879.73 ms (`99.9%`) | **36.79 ms** (`93.9%`) | **23.9x faster BFS** |
| Lean Heartbeats | 58,944,256 | **1,042,589** | **56.5x fewer heartbeats** |
| `hyperfine` End-to-End Wall Time | 0.8843 s (`0.18x` vs `tla-ts`) | **0.0406 s** (`3.93x` vs `tla-ts`) | **21.8x faster end-to-end** |
| Peak RSS | 16.8 MiB | **10.1 MiB** (`11.1x` < `tla-ts`'s 111.7 MiB) | **1.66x less RAM** |

---

## 8. Reservoir Packaging Checklist & Extension Cookbook

### 8.1 Reservoir & Zero-Dep Packaging Policy

Root `lakefile.toml` maintains strict Reservoir hygiene:
- **Zero external `[[require]]` entries** in root `lakefile.toml` -> guarantees `requiredUpdate: false` fast builds across Lean toolchains.
- **Dev/profiling isolation**: `lean-dojo/LeanProfiler` lives exclusively inside companion `bench/lakefile.toml` (which references `..` via path dependency).
- **`platformIndependent = true`** (pure Lean, zero C/FFI stubs) and **`reservoir = true`**.
- **Hyphenated `testDriver` guillemets**: `testDriver = "«tla-test»"` in `lakefile.toml` because Lake resolves `testDriver` via `String.toName`.
- **Pre-push & Release Gate**:
  ```bash
  # 1. Verify zero real `sorry` / custom axioms
  lake reservoir-config 1.0.0 && lake check-build && lake build && lake check-test && lake test
  # 2. Verify barrel packaging
  lake pack /tmp/tla-lean-v010.barrel && rm -f /tmp/tla-lean-v010.barrel
  # 3. Verify release tag discovery
  git tag -a v0.1.0 -m "tla-lean v0.1.0" && git push origin v0.1.0 && lake version-tags
  ```

### 8.2 Running Differential Conformance & `@tla-ts/conformance --host`

1. **Stratified differential runner (`scripts/diff_harness.mjs`)**:
   ```bash
   # Core 21 specs (18 fixtures + Commit/Philosophers/Queue) — 21/21 (100%)
   node scripts/diff_harness.mjs --suite core
   # Typed-tier vs interpreter parity — 18/18 (100%)
   node scripts/diff_harness.mjs --suite core --no-typed
   # All 98 pstack statechart TLC calls across 35 specs — 98/98 (100%)
   node scripts/diff_harness.mjs --suite statechart
   # Stratified sample across 61,562 recorded TLC conformance tests (~1,320 specs/sec)
   node scripts/diff_harness.mjs --suite conformance --limit 350
   ```
2. **Direct byte-exact `-tool` conformance host**:
   ```bash
   bun scripts/run.ts conformance --host "/path/to/tla-lean/.lake/build/bin/tla-lean" test/tlc/expressions/
   ```
3. **Profiling a slow spec with `LeanProfiler`**:
   ```bash
   cd bench && LEAN_PROFILE=1 lake exe tla-profile <SpecName>
   # Inspect JSON summary + load Perfetto trace in https://ui.perfetto.dev
   ```

### 8.3 How to Add a New Typed-Tier Lowering Pattern

Follow the exact `Bakery` blueprint:
1. **Profile first**: Run `LEAN_PROFILE=1 lake exe tla-profile <Spec>` to confirm `compileTypedSpec` returned `none` (or hit `.deopt`) and identify the missing `SlotKind`, `TExpr`, `TGuard`, or `TUpdate` pattern.
2. **Keep `TypedExec.lean` monomorphic & unboxed**: Add any new physical layout to `SlotKind` (defining `byteSize`, `alignment`, `encodeState`, `decodeState`), and keep hot evaluators (`evalTExpr`, `evalGuards`, `applyUpdates`) operating purely on `ByteArray` + unboxed `UInt64`/`UInt8` — inspect IR via `set_option trace.compiler.ir.result true` to verify zero `box`/`ctor`/closure allocations.
3. **Lower cleanly in `TypedIR.lean`**: Extend `collectVarHints` / `inferStateLayout` and expression/action lowering, always returning `none` (never guessing!) when static bounds are not guaranteed.
4. **Gate semantic parity**: Run `node scripts/diff_harness.mjs --suite core` and `--no-typed` to verify 100% typed-vs-interpreter parity, then benchmark with `bench/run_bench.sh` (`--warmup 3 --runs 5`).

### 8.4 How to Add New Kernel-Checked Proofs

1. Place proofs in `Tla/Proofs/` and export from `Tla.lean`.
2. Respect `autoImplicit = false` and `relaxedAutoImplicit = false`.
3. Never use `sorry`, `axiom`, `bv_decide`, `native_decide`, or `implemented_by` — prefer direct algebraic/inductive proofs, `omega`, or bounded kernel `decide` (split into small grids like `Bitmask.lean`'s `forall_byte_of_grid` 16x16 grid to stay well under default `maxRecDepth`).
4. Audit every new public theorem with `#print axioms <TheoremName>` and verify only `[propext, Classical.choice, Quot.sound]` (or a subset) appear.
5. Link the theorem in `Tests/Suite.lean` so `lake test` continuously typechecks the theorem signature and exercises any executable counterpart.
