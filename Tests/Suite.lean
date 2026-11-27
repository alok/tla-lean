import Tla

/-!
# Comprehensive Unit Test Suite (`Tests.Suite`)

Pure Lean 4 unit tests exercising `Tla.Syntax`, `Tla.Core`, and `Tla.Proofs`
(intended to be wired into `Tests.lean` for `lake test` / Reservoir `tested: true`).
Zero `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`.
-/

namespace Tests.Suite

open Tla.Syntax
open Tla.Core
open Tla.Proofs

private structure SuiteCounters where
  passed : Nat := 0
  failed : Nat := 0

private abbrev SuiteM := StateT SuiteCounters IO

private def recordCheck (label : String) (ok : Bool) (detail : String := "") : SuiteM Unit := do
  if ok then
    modify fun s => { s with passed := s.passed + 1 }
  else
    modify fun s => { s with failed := s.failed + 1 }
    if detail.isEmpty then
      IO.eprintln s!"FAIL [{label}]"
    else
      IO.eprintln s!"FAIL [{label}]: {detail}"

private def checkEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : SuiteM Unit := do
  if actual == expected then
    recordCheck label true
  else
    recordCheck label false s!"actual={repr actual}, expected={repr expected}"

private def checkTrue (label : String) (cond : Bool) (detail : String := "") : SuiteM Unit :=
  recordCheck label cond detail

/-! ### 1. Syntax: Lexer, Parser, Pretty-Printer, Config -/

private def testSyntax : SuiteM Unit := do
  -- 1a. Lexer: Unicode operators, based numerals, nested comments, string escapes
  let unicodeSrc :=
    "---- MODULE Uni ----\n" ++
    "(* outer (* nested *) comment *)\n" ++
    "\\* line comment\n" ++
    "Op == ∀ x ∈ {\\b1010, \\o17, \\hFF} : (x ≥ 10 ∧ x ≠ 0) ∨ (\"a\\nb\" = \"c\")\n" ++
    "====\n"
  match parseModule unicodeSrc with
  | .error e => recordCheck "syntax/unicode+numerals+comments" false (toString e)
  | .ok m =>
    checkEq "syntax/unicode module name" m.name "Uni"
    checkEq "syntax/unicode decl count" m.decls.size 1
    let reprinted := prettyModule m
    match parseModule reprinted with
    | .error e => recordCheck "syntax/unicode round-trip" false (toString e)
    | .ok m2 => checkEq "syntax/unicode round-trip name" m2.name "Uni"

  -- 1b. Parse & pretty-print round-trip across all valid fixtures
  let fixtures := #[
    "Counter", "DieHard", "TwoPhase", "Peterson", "Bakery",
    "Mutex", "Deadlock", "LivenessFairness", "SymmetryView",
    "Constraints", "StdModules", "AssumeFail", "ConfigError"
  ]
  for name in fixtures do
    let src ← IO.FS.readFile s!"Tests/fixtures/{name}.tla"
    match parseModule src with
    | .error e => recordCheck s!"syntax/parse/{name}" false (toString e)
    | .ok m =>
      checkEq s!"syntax/name/{name}" m.name name
      match parseModule (prettyModule m) with
      | .error e => recordCheck s!"syntax/roundtrip/{name}" false (toString e)
      | .ok m2 => checkEq s!"syntax/roundtrip-name/{name}" m2.name name

  -- 1c. Negative parse test
  let badSrc ← IO.FS.readFile "Tests/fixtures/ParseError.tla"
  match parseModule badSrc with
  | .error _ => recordCheck "syntax/ParseError rejected" true
  | .ok _ => recordCheck "syntax/ParseError rejected" false "expected parse error"

  -- 1d. Config parser: all major directives
  let fullCfg :=
    "SPECIFICATION Spec\n" ++
    "CONSTANTS\n" ++
    "  N = 3\n" ++
    "  Nodes = {n1, n2, n3}\n" ++
    "  Flag = TRUE\n" ++
    "  Msg = \"hello\"\n" ++
    "  Op <- MyOp\n" ++
    "  Scoped = [M] 42\n" ++
    "INVARIANTS TypeOK Safety\n" ++
    "PROPERTY Liveness\n" ++
    "CONSTRAINT StateBound\n" ++
    "ACTION_CONSTRAINT ActBound\n" ++
    "SYMMETRY Perms\n" ++
    "VIEW MyView\n" ++
    "ALIAS MyAlias\n" ++
    "CHECK_DEADLOCK FALSE\n" ++
    "POSTCONDITION PostOK\n"
  match parseConfig fullCfg with
  | .error e => recordCheck "syntax/config full" false (toString e)
  | .ok cfg =>
    checkEq "syntax/config spec" cfg.specification (some "Spec")
    checkEq "syntax/config constants count" cfg.constants.size 5
    checkEq "syntax/config overrides count" cfg.overrides.size 1
    checkEq "syntax/config invariants" cfg.invariants #["TypeOK", "Safety"]
    checkEq "syntax/config properties" cfg.properties #["Liveness"]
    checkEq "syntax/config constraints" cfg.constraints #["StateBound"]
    checkEq "syntax/config actionConstraints" cfg.actionConstraints #["ActBound"]
    checkEq "syntax/config symmetry" cfg.symmetry (some "Perms")
    checkEq "syntax/config view" cfg.view (some "MyView")
    checkEq "syntax/config alias" cfg.alias (some "MyAlias")
    checkEq "syntax/config checkDeadlock" cfg.checkDeadlock false
    checkEq "syntax/config postconditions" cfg.postconditions #["PostOK"]

  -- 1e. Monolith embedded ---- CONFIG ---- extraction
  let monolithSrc :=
    "---- MODULE Mono ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n" ++
    "---- CONFIG Mono ----\nINIT Init\nNEXT Next\n====\n"
  match Lexer.tokenizeModule monolithSrc with
  | .error e => recordCheck "syntax/monolith config" false (toString e)
  | .ok (_, embeddedCfg?) =>
    match embeddedCfg? with
    | none => recordCheck "syntax/monolith config" false "missing embedded config"
    | some cfgText =>
      match parseConfig cfgText with
      | .error e => recordCheck "syntax/monolith parseConfig" false (toString e)
      | .ok cfg =>
        checkEq "syntax/monolith init" cfg.init (some "Init")
        checkEq "syntax/monolith next" cfg.next (some "Next")

/-! ### 2. Core: Canonical Values, TLC FP64 Parity, StdModules & Evaluator -/

private def testValuesAndFingerprints : SuiteM Unit := do
  -- 2a. Canonical set / record / function constructors & formatting
  let s := TlaValue.mkSet #[.int 3, .int 1, .int 2, .int 1, .int 3]
  checkEq "core/mkSet dedup+sort" (TlaValue.formatValue s) "{1, 2, 3}"

  let r := TlaValue.mkRecord #[("b", .int 2), ("a", .int 1)]
  checkEq "core/mkRecord sorted" (TlaValue.formatValue r) "[a |-> 1, b |-> 2]"

  -- Equivalence across TLA+ representations
  let iv := TlaValue.interval 1 3
  match TlaValue.tlaEqual s iv with
  | .ok eq => checkEq "core/tlaEqual set vs interval" eq true
  | .error e => recordCheck "core/tlaEqual set vs interval" false e.message

  let tup := TlaValue.tuple #[.int 10, .int 20]
  let fnTup := TlaValue.mkFn #[(.int 1, .int 10), (.int 2, .int 20)]
  match TlaValue.tlaEqual tup fnTup with
  | .ok eq => checkEq "core/tlaEqual tuple vs fn" eq true
  | .error e => recordCheck "core/tlaEqual tuple vs fn" false e.message

  -- apply & exceptUpdate
  match TlaValue.apply r (.str "a") with
  | .ok v => checkEq "core/apply record" (TlaValue.formatValue v) "1"
  | .error e => recordCheck "core/apply record" false e.message

  match TlaValue.exceptUpdate r [.str "b"] (fun _ => .ok (.int 99)) with
  | .ok r' => checkEq "core/exceptUpdate record" (TlaValue.formatValue r') "[a |-> 1, b |-> 99]"
  | .error e => recordCheck "core/exceptUpdate record" false e.message

  -- Typed statechart JSON serialization check
  let scJson := TlaValue.toStatechartJsonPure (TlaValue.modelVal "p1")
  checkTrue "core/toStatechartJson model" (scJson.contains "model" && scJson.contains "p1") scJson

  -- 2b. Bit-exact TLC FP64 polynomial 0 parity vs `tla-ts` oracle
  checkEq "core/fp64Polynomials count" fp64Polynomials.size 131
  let fpVectors : Array (String × TlaValue × String) := #[
    ("int42",  .int 42,                                             "-2742038087752478854"),
    ("boolT",  .bool true,                                          "7428136956887566935"),
    ("boolF",  .bool false,                                         "-2804987920503738510"),
    ("strHi",  .str "hi",                                           "-3964377418871026101"),
    ("set123", TlaValue.mkSet #[.int 1, .int 2, .int 3],            "7175557092693787900"),
    ("tup12",  .tuple #[.int 10, .int 20],                          "4809743087721018588"),
    ("recAB",  TlaValue.mkRecord #[("a", .int 1), ("b", .int 2)],   "-6303269859057291178")
  ]
  for (name, val, expectedFp) in fpVectors do
    match fp64State #[val] with
    | .error e => recordCheck s!"core/fp64/{name}" false e.message
    | .ok fp => checkEq s!"core/fp64/{name}" (fp64ToSignedString fp) expectedFp
    let h63 := fp63State #[val]
    checkTrue s!"core/fp63-bound/{name}" (decide (h63 < (1 <<< 63)))

private def evalFixtureBfs (tlaPath cfgPath : String) :
    IO (Except String (Nat × Nat × Option String)) := do
  let src ← IO.FS.readFile tlaPath
  let cfgSrc ← IO.FS.readFile cfgPath
  match parseModule src, parseConfig cfgSrc with
  | .error e, _ => return .error s!"parseModule: {e}"
  | _, .error e => return .error s!"parseConfig: {e}"
  | .ok m, .ok cfg =>
    let parseMod := fun s => (parseModule s).mapError toString
    match ← buildEnvIO m #["Tests/fixtures"] parseMod cfg with
    | .error e => return .error s!"buildEnvIO: {e.message}"
    | .ok env =>
      match resolveInitNext env with
      | .error e => return .error s!"resolveInitNext: {e.message}"
      | .ok (initExpr, nextExpr, _, _) =>
        match evalInit env initExpr with
        | .error e => return .error s!"evalInit: {e.message}"
        | .ok (inits, _) =>
          let actions := splitNextActions env nextExpr
          let mut seen : Std.HashMap Nat (Array (Array TlaValue)) := {}
          let mut queue : Array (Array TlaValue) := #[]
          let mut generated : Nat := 0
          let mut distinct : Nat := 0
          let mut violated : Option String := none

          let checkInvs (st : Array TlaValue) : Except String (Option String) := do
            for invName in cfg.invariants do
              match lookupZeroArityOp env invName with
              | none => throw s!"missing inv {invName}"
              | some defn =>
                match evalStateExpr env defn.body st with
                | .error e => throw e.message
                | .ok (.bool true, _) => pure ()
                | .ok (.bool false, _) => return some invName
                | .ok (v, _) => throw s!"non-bool inv: {TlaValue.formatValue v}"
            return none

          for st in inits do
            generated := generated + 1
            let fp := fp63State st
            let bucket := seen.getD fp #[]
            if !bucket.any (fun prev => prev == st) then
              seen := seen.insert fp (bucket.push st)
              distinct := distinct + 1
              queue := queue.push st
              match checkInvs st with
              | .error e => return .error e
              | .ok (some inv) =>
                violated := some inv
                break
              | .ok none => pure ()

          let mut head : Nat := 0
          while violated.isNone && head < queue.size do
            let cur := queue[head]!
            head := head + 1
            match evalNext env actions cur with
            | .error e => return .error s!"evalNext: {e.message}"
            | .ok (succs, _) =>
              for succ in succs do
                generated := generated + 1
                let fp := fp63State succ.state
                let bucket := seen.getD fp #[]
                if !bucket.any (fun prev => prev == succ.state) then
                  seen := seen.insert fp (bucket.push succ.state)
                  distinct := distinct + 1
                  queue := queue.push succ.state
                  match checkInvs succ.state with
                  | .error e => return .error e
                  | .ok (some inv) =>
                    violated := some inv
                    break
                  | .ok none => pure ()
          return .ok (generated, distinct, violated)

private def testCoreEval : SuiteM Unit := do
  -- 2c. Full standard modules fixture (`StdModules.tla`: Naturals, Integers, Sequences, FiniteSets, Bags, TLC)
  match ← evalFixtureBfs "Tests/fixtures/StdModules.tla" "Tests/fixtures/StdModules.cfg" with
  | .error e => recordCheck "core/eval/StdModules" false e
  | .ok (gen, dist, viol) =>
    checkEq "core/eval/StdModules violated" viol none
    checkEq "core/eval/StdModules distinct" dist 2
    checkEq "core/eval/StdModules generated" gen 2

  -- 2d. Exact BFS parity on Peterson (26 distinct / 45 generated)
  match ← evalFixtureBfs "Tests/fixtures/Peterson.tla" "Tests/fixtures/Peterson.cfg" with
  | .error e => recordCheck "core/eval/Peterson" false e
  | .ok (gen, dist, viol) =>
    checkEq "core/eval/Peterson violated" viol none
    checkEq "core/eval/Peterson distinct" dist 26
    checkEq "core/eval/Peterson generated" gen 45

  -- 2e. Exact invariant violation detection on Counter & DieHard
  match ← evalFixtureBfs "Tests/fixtures/Counter.tla" "Tests/fixtures/Counter.cfg" with
  | .error e => recordCheck "core/eval/Counter" false e
  | .ok (_, _, viol) =>
    checkEq "core/eval/Counter violated" viol (some "Small")

  match ← evalFixtureBfs "Tests/fixtures/DieHard.tla" "Tests/fixtures/DieHard.cfg" with
  | .error e => recordCheck "core/eval/DieHard" false e
  | .ok (_, _, viol) =>
    checkEq "core/eval/DieHard violated" viol (some "NotSolved")

  -- 2f. Advanced operators: RECURSIVE, LAMBDA, Json!ToJson, Warshall, ENABLED
  let advSrc :=
    "---- MODULE AdvEval ----\n" ++
    "EXTENDS Naturals, Sequences, FiniteSets, Json, TransitiveClosure\n" ++
    "VARIABLE x\n" ++
    "RECURSIVE Fact(_)\n" ++
    "Fact(n) == IF n = 0 THEN 1 ELSE n * Fact(n - 1)\n" ++
    "Inc == x < 2 /\\ x' = x + 1\n" ++
    "CheckAdv ==\n" ++
    "  /\\ Fact(5) = 120\n" ++
    "  /\\ SelectSeq(<<1, 2, 3, 4>>, LAMBDA v : v > 2) = <<3, 4>>\n" ++
    "  /\\ ToJson([a |-> 1, b |-> TRUE]) = \"{\\\"a\\\":1,\\\"b\\\":true}\"\n" ++
    "  /\\ Warshall({<<1, 2>>, <<2, 3>>}) = {<<1, 2>>, <<1, 3>>, <<2, 3>>}\n" ++
    "  /\\ (x < 2 => ENABLED Inc)\n" ++
    "Init == x = 0\n" ++
    "Next == Inc\n" ++
    "====\n"
  match parseModule advSrc, parseConfig "INIT Init\nNEXT Next\nINVARIANT CheckAdv\n" with
  | .ok m, .ok cfg =>
    let parseMod := fun s => (parseModule s).mapError toString
    match ← buildEnvIO m #["Tests/fixtures"] parseMod cfg with
    | .error e => recordCheck "core/eval/AdvEval env" false e.message
    | .ok env =>
      match lookupZeroArityOp env "CheckAdv" with
      | none => recordCheck "core/eval/AdvEval lookup" false "missing CheckAdv"
      | some defn =>
        match evalStateExpr env defn.body #[.int 0] with
        | .error e => recordCheck "core/eval/AdvEval eval" false e.message
        | .ok (val, _) => checkEq "core/eval/AdvEval result" val (.bool true)
  | _, _ => recordCheck "core/eval/AdvEval parse" false "parse failed"

/-! ### 3. Proofs: BitSet64, Tlapm Prover & Kernel Theorem Smoke References -/

private def testProofs : SuiteM Unit := do
  -- 3a. BitSet64 operations & SWAR popcount edge cases
  let e := BitSet64.empty
  checkEq "proofs/BitSet64 empty card" e.card 0
  checkEq "proofs/BitSet64 empty isEmpty" e.isEmpty true

  let s1 := ((e.insertNat 0).insertNat 31).insertNat 63
  let s2 := ((e.insertNat 31).insertNat 32).insertNat 63
  checkEq "proofs/BitSet64 s1 card" s1.card 3
  checkEq "proofs/BitSet64 union card" (s1.union s2).card 4
  checkEq "proofs/BitSet64 inter card" (s1.inter s2).card 2
  checkEq "proofs/BitSet64 diff card" (s1.diff s2).card 1
  checkEq "proofs/BitSet64 diff mem 0" ((s1.diff s2).memNat 0) true
  checkEq "proofs/BitSet64 isSubset" ((s1.inter s2).isSubset s1) true
  checkEq "proofs/BitSet64 disjoint" ((s1.diff s2).disjoint s2) true
  checkEq "proofs/BitSet64 erase" ((s1.erase ⟨31, by omega⟩).card) 2

  let full : BitSet64 := ⟨0xffffffffffffffff⟩
  let half : BitSet64 := ⟨0x00000000ffffffff⟩
  checkEq "proofs/BitSet64 full card" full.card 64
  checkEq "proofs/BitSet64 half card" half.card 32

  let finList : List (Fin 64) := [⟨0, by omega⟩, ⟨5, by omega⟩, ⟨42, by omega⟩, ⟨63, by omega⟩]
  checkEq "proofs/BitSet64 ofFinList/toFinList" (BitSet64.ofFinList finList).toFinList finList
  let sumFold := (BitSet64.ofFinList finList).fold 0 (fun acc i => acc + i.val)
  checkEq "proofs/BitSet64 fold sum" sumFold (0 + 5 + 42 + 63)

  -- 3b. Native Tlapm obligation prover across all backends + certificate emission
  let proofSrc :=
    "---- MODULE ProofSuite ----\n" ++
    "EXTENDS Naturals\n" ++
    "THEOREM TProp == \\A P, Q : (P /\\ Q) => (Q \\/ P)\n" ++
    "THEOREM TSet  == \\A A, B : (A \\cap B) \\subseteq (A \\cup B)\n" ++
    "THEOREM TLia  == ASSUME NEW x, NEW y, x <= y, y <= 10 PROVE x <= 10\n" ++
    "THEOREM TFin  == \\A x \\in {1, 2, 3, 4} : x + 1 >= 2\n" ++
    "THEOREM TOmit == 1 = 1\n" ++
    "  PROOF OMITTED\n" ++
    "THEOREM TBad  == \\A x \\in {1, 2} : x = 1\n" ++
    "====\n"
  match parseModule proofSrc with
  | .error e => recordCheck "proofs/Tlapm parse" false (toString e)
  | .ok pm =>
    let res := Tla.Proofs.Tlapm.checkModule pm
    checkEq "proofs/Tlapm proved count" res.proved 4
    checkEq "proofs/Tlapm omitted count" res.omitted 1
    checkEq "proofs/Tlapm failed count" res.failed 1
    checkEq "proofs/Tlapm allProved false" res.allProved false
    let cert := Tla.Proofs.Tlapm.emitLeanCertificate pm res
    checkTrue "proofs/Tlapm certificate non-empty" (cert.contains "ProofSuite") cert

  -- 3c. Compile-time references to kernel-checked soundness theorems
  let _hCard := @Tla.Proofs.BitSet64.card_eq_count
  let _hBfsSound := @Tla.Proofs.bfs_counterexample_sound.{0, 0}
  let _hBfsSafe := @Tla.Proofs.bfs_complete_safe.{0, 0}
  let _hSkip := @Tla.Proofs.parent_skip_sound.{0}
  let _hFp63 := @Tla.Proofs.core_fp63_lt_bound
  let _hLasso := @Tla.Proofs.lasso_refutes_eventually.{0}
  let _hExcept := @Tla.Proofs.exceptUpdate_preserves_domain
  recordCheck "proofs/kernel-theorems-linked" true

/-- Run the complete `Tests.Suite` unit test suite. Returns `true` iff all checks pass. -/
def runAll : IO Bool := do
  let (_, st) ← (do
    testSyntax
    testValuesAndFingerprints
    testCoreEval
    testProofs
  ).run {}
  if st.failed == 0 then
    IO.println s!"OK: Tests.Suite passed ({st.passed}/{st.passed} checks)"
    return true
  else
    IO.eprintln s!"FAIL: Tests.Suite had {st.failed} failure(s) out of {st.passed + st.failed} checks"
    return false

end Tests.Suite
