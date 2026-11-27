# `tla-lean` Engineering Guide (`CLAUDE.md`)

- **Repository**: `https://github.com/alok/tla-lean` (default branch: `main`, license: `Apache-2.0`)
- **Linear Project**: `tla-lean` (`P-ALOK-239`, Team: Alok)
- **Toolchain**: `leanprover/lean4:v4.36.0` (pinned in `lean-toolchain`)
- **Tooling**: Always use `rg` and `fd` over `grep` and `find`; use `uv` (`uv run` / `uv add`) for any Python helper scripts; make atomic commits and use branches liberally.

---

## 1. Reservoir & Dependency Policy

- **Zero external dependencies in root `lakefile.toml`**: Keeps `lake build` fast and guarantees clean `requiredUpdate: false` builds on Reservoir across Lean toolchains.
- **Isolate dev/profiling/fuzzing dependencies**: Put `lean-dojo/LeanProfiler`, `alok/hegel-lean`, or heavy benchmark harnesses in companion `bench/` and `fuzz/` Lake workspaces — never in root `lakefile.toml`.
- **Keep `lake-manifest.json` committed and synced** via `lake update`.
- **Keep `Tla/` free of `sorry`** (enforced in CI). Keep all runtime definitions computable (`Fin` over `Finset`, since `Finset.toList` is noncomputable).
- **Keep `platformIndependent = true`** as long as `Tla` is pure Lean; if any C/native FFI is ever introduced, remove `platformIndependent = true` (or set `false`).
- **Lake hyphenated driver quirk**: Lake resolves `testDriver` / `lintDriver` via `String.toName`, so hyphenated targets require guillemets in `lakefile.toml` (`testDriver = "«tla-test»"`), while `lake exe tla-test` and `lake test` work normally.
- **Pre-push Reservoir gate**:
  ```bash
  lake reservoir-config 1.0.0 && lake check-build && lake build && lake check-test && lake test
  ```

---

## 2. Architecture & Veil-Inspired Hot-Path Rules

1. **63-bit Tagged-Scalar `Nat` Fingerprints (from Veil)**:
   - Store state fingerprints as 63-bit `Nat` scalars: `(fp64 &&& 0x7fffffffffffffff).toNat`.
   - On 64-bit Lean 4, `Nat` values `< 2^63` are unboxed tagged immediates (`lean_box`), whereas `UInt64` is heap-boxed whenever stored inside polymorphic `Std.HashMap`, `Std.HashSet`, or `Array`! Using 63-bit tagged `Nat` fingerprints eliminates per-state heap allocation in visited sets and parent maps.
2. **Compact `LogEntry` Trace Recovery (from Veil)**:
   - Do **not** store full parent `State` objects in the BFS visited/parent map.
   - Store compact `LogEntry` records (`parentFp : Nat`, `actionIdx : UInt32`, `succIdx : UInt32`) and reconstruct counterexample traces backward from the violating state by replaying only the single winning successor transition per step.
3. **Sharded MapReduce Parallel BFS**:
   - Design state-space exploration so visited sets can be sharded by fingerprint prefix (comparing `Std.HashMap` / `Std.TreeMap` / `Lean.PersistentHashMap` shards on real specs) without global lock contention.
4. **`pstack` `statechart` Compatibility**:
   - Support `--statechart-json` emitting `pstack/skills/statechart`'s `CheckResult` IR (`ir.ts`) with exact typed TLA+ values, top-level `Next` disjunct action labels, single-pass all-rules checking, `CONSTRAINT`/`ACTION_CONSTRAINT` `past`/`excluded` tracking, and over-budget path pruning.
   - Bundle the in-repo agent skill at `.agents/skills/tla-statechart/` (with `.claude/skills -> ../.agents/skills`).

---

## 3. Lean 4 Speed & Proof-First Engineering Checklist

### A. Data Structures & Memory Layout (`lean4-perf-data-structures`)
- **Prefer `Array` over `List` in loops**: `Array.push` is amortized `O(1)` and mutates in-place when refcount = 1 (Perceus/FBIP). Avoid holding extra references to arrays/maps across updates.
- **Avoid boxed primitives**:
  - Use `ByteArray` for packed buffers / serialized keys (never `Array UInt8`).
  - Use `FloatArray` if floats are needed (never `List Float` / `Array Float`).
  - Use unboxed `UInt8/16/32/64`, `Int64`, `BitVec` in tight monomorphic loops; reserve arbitrary-precision `Int`/`Nat` for unbounded TLA+ integer semantics (or pair an `Int64` fast path with `Int` overflow fallback).
- **Unpack loop accumulators**: Pass scalar loop state as separate parameters (`go i a b`) rather than allocating a pair/struct each iteration.
- **Monomorphize hot paths**: Eliminate `[BEq α]` / `[Hashable α]` / `[Add α]` dictionary dispatch inside lexer, evaluator, canonicalizer, fingerprinter, and BFS loops.
- **Inspect generated IR** on hot functions:
  ```lean
  set_option trace.compiler.ir.result true in  -- also ir.init, inline, specialize, simp
  ```
  Hunt for unexpected `ctor`, `box`/`unbox`, `closure`, and un-inlined `call` nodes.

### B. Proof-First Compiler Attribute Escalation Ladder (`lean4-compiler-attrs`)
Climb strictly in order — never jump straight to `unsafe` or `@[implemented_by]`:
1. **Algorithm & data-structure optimization** in ordinary, provable Lean 4.
2. **Targeted inlining** (`@[inline]`, `@[inline_if_reduce]`, `@[macro_inline]` for non-recursive exposed defs, `@[noinline]` on cold error/formatting paths) — only after measuring hot call sites.
3. **`@[csimp]` with a kernel-checked proof** (strictly preferred over `@[implemented_by]`):
   ```lean
   @[csimp] theorem specFn_eq_fastFn : @specFn = @fastFn := by ...
   ```
   Requires parameter-free constant replacement (`@f = @g`). Preserves zero-TCB soundness.
4. **`@[implemented_by impl]` ONLY as a last resort**: Trusted code boundary (unchecked by kernel). Keep public wrapper stable, exact type + universe match, document why `@[csimp]` could not be used, and test both interpreted and compiled paths.
5. **`@[never_extract]`**: Use narrowly when closed-term extraction / CSE would hoist away intended repeated effects (e.g., benchmark loops or fresh mutable buffers).

### C. Specialization Discipline (`lean4-specialization`)
- Start **without** specialization attributes; add only when profiling or traces justify it.
- Add `@[specialize]` (or targeted `@[specialize f g]` / 1-based indices) on recursive higher-order or typeclass-heavy hot helpers.
- Add `@[nospecialize]` on heavily reused cold/polymorphic boundaries (error printers, `Inhabited`, diagnostic formatters) to prevent compile-time and code-size bloat.
- Verify with `trace.Compiler.specialize.info`, `.candidate`, `.step` (read in that order). Note `implemented_by` runs *before* `specialize` in LCNF. Guard against `Exceeded recursive specialization limit` with `compiler.maxRecSpecialize`.

### D. Compile & Elaboration Profiling (`lean-profiling` / `lean4-profiling`)
- Diagnose slow builds/tactics locally by scoping options near the slow declaration (remove before commit):
  ```lean
  set_option trace.profiler true
  set_option trace.profiler.threshold 20          -- ms (or heartbeats if useHeartbeats=true)
  -- set_option trace.profiler.useHeartbeats true -- deterministic under CI/laptop noise
  -- set_option trace.profiler.output "/tmp/lean-profile.json"
  ```
- Use `set_option profiler true` for exclusive subsystem timings; merge profiles with `~/lean4/script/collideProfiles.lean`.

### E. Rigorous Benchmarking Protocol (`benchmark-checklist`)
Before reporting **any** speedup vs `tla-ts` or TLC:
- Write the exact claim first, inspect the harness, check `uptime` & `nproc`, and **always benchmark compiled native binaries** (`.lake/build/bin/tla-lean`, NEVER `lake env lean --run`).
- Verify all 7 checklist questions with evidence:
  1. **Why not double?** Profile in a *separate* unreported run (`sample`/`xctrace`, `LeanProfiler`, IR traces) and name the limiter mapped to source.
  2. **Was it tuned?** Compare production/release builds and matched settings (workers, flags, warm/cold caches, identical `.tla`/`.cfg` specs) on every side.
  3. **Did it break limits?** Check throughput arithmetic (states/sec, bytes/state, Amdahl's law).
  4. **Did it error?** Assert exact semantic parity: **distinct states, total transitions, deadlock/invariant verdict, and counterexample trace** match `tla-ts` / TLC with 0 unexpected errors.
  5. **Does it reproduce?** ≥5 **interleaved** runs (`A, B, A, B, ...` or `hyperfine`); report **median and min–max range**.
  6. **Does it matter?** Pair every microbenchmark with end-to-end model-checking time on real specs (DieHard, Paxos, TwoPhase, Raft, Bakery, etc.).
  7. **Did it even happen?** Print and verify the computed state/transition counts inside the timed work; prevent dead-code elimination (`@[never_extract]`).
- Lead every report with the verdict (`faster`, `slower`, `no measurable difference`, or `inconclusive`), primary number + unit, run count, range, and limiter.
