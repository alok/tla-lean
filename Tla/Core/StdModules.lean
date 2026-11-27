import Std.Data.HashMap
import Std.Data.HashSet
import Tla.Core.Value
import Tla.Core.Fingerprint

/-!
# TLA+ Standard & Extension Modules (`Tla.Core.StdModules`)

Implements full runtime semantics for TLC standard and community modules:
- Core builtins (`TRUE`, `FALSE`, `BOOLEAN`, `STRING`, logic, sets, `DOMAIN`, `SUBSET`, `UNION`)
- `Naturals` & `Integers` (floor `\div`, Euclidean `%`, `^`, `..`, comparisons, unary `-.`)
- `Sequences` (`Seq`, `Len`, `\o`, `Append`, `Head`, `Tail`, `SubSeq`, `SelectSeq` — with TLC string support)
- `FiniteSets` (`IsFiniteSet`, `Cardinality`)
- `Bags` (`EmptyBag`, `IsABag`, `BagToSet`, `SetToBag`, `BagIn`, `CopiesIn`, `\oplus`/`(+)`, `\ominus`/`(-)`, `BagUnion`, `\sqsubseteq`, `SubBag`, `BagOfAll`, `BagCardinality`)
- `TLC` (`Print`, `PrintT`, `Assert`, `JavaTime`, `:>`, `@@`, `ToString`, `TLCEval`, `Permutations`, `SortSeq`, `TLCGet`, `TLCSet`, `RandomElement`, `Any`)
- `TLCExt` (`AssertEq`, `TLCGetOrDefault`, `TLCGetAndSet`, `TLCModelValue`, `TLCNoOp`, `TLCDefer`, `TLCCache`, `PickSuccessor`, `TLCFP`, `CounterExample`, `ToTrace`, `Trace`)
- `Randomization` (`RandomSubset`, `RandomSetOfSubsets`, `RandomSubsetSet`)
- `Json` (`ToJson`, `ToJsonArray`, `ToJsonObject`, JSON parser/deserializer)
- `TransitiveClosure` (`Warshall`)
- `AnySet` (`ANY`)
-/

namespace Tla.Core

open TlaValue

/-! ### TLC Runtime State & Java-Compatible LCG RNG -/

/-- Mutable/threaded runtime state for TLC registers, prints, RNG, and checker statistics. -/
structure TlcRuntime where
  registers      : Std.HashMap Nat TlaValue := {}
  namedRegisters : Std.HashMap String TlaValue := {}
  properties     : Std.HashMap String String := {}
  prints         : Array String := #[]
  rngState       : UInt64 := 0x5deece66d
  level          : Nat := 0
  diameter       : Nat := 0
  generated      : Nat := 0
  distinct       : Nat := 0
  queueSize      : Nat := 0
  initialStates  : Nat := 0
  workers        : Nat := 1
  checkDeadlock  : Bool := true
  fpIndex        : Nat := 0
  maxSetSize     : Nat := defaultMaxSetSize
  strictInt32    : Bool := false
  stopped        : Bool := false
  modelRanks     : Std.HashMap String UInt32 := {}
  deriving Inhabited

private def javaLcgMult : UInt64 := 0x5deece66d
private def javaLcgAdd  : UInt64 := 0xb
private def javaLcgMask : UInt64 := ((1 : UInt64) <<< 48) - 1

/-- Initialize a `java.util.Random`-compatible 48-bit LCG state from an integer seed. -/
@[inline] def javaRandomInit (seed : Int) : UInt64 :=
  (intToUInt64 seed ^^^ javaLcgMult) &&& javaLcgMask

/-- Advance Java LCG and extract top `bits` (`1 ≤ bits ≤ 32`). -/
@[inline] def javaRandomNextBits (state : UInt64) (bits : Nat) : UInt32 × UInt64 :=
  let next := (state * javaLcgMult + javaLcgAdd) &&& javaLcgMask
  let out := (next >>> (48 - bits).toUInt64).toUInt32
  (out, next)

/-- Uniform integer in `[0, bound)` matching `java.util.Random.nextInt(int bound)`. -/
def javaRandomNextInt (state : UInt64) (bound : Nat) : Nat × UInt64 :=
  if bound ≤ 1 then
    (0, state)
  else if (bound &&& (bound - 1)) == 0 then
    -- Power of two fast path matching Java Random
    let (r, st') := javaRandomNextBits state 31
    let v := ((bound.toUInt64 * r.toUInt64) >>> 31).toNat
    (v, st')
  else
    let rec loop (st : UInt64) (fuel : Nat) : Nat × UInt64 :=
      match fuel with
      | 0 =>
        let (r, st') := javaRandomNextBits st 31
        (r.toNat % bound, st')
      | fuel' + 1 =>
        let (bits, st') := javaRandomNextBits st 31
        let b := bits.toNat
        let val := b % bound
        if b + bound ≤ val + 0x7fffffff then
          (val, st')
        else
          loop st' fuel'
    loop state 64

/-- Uniform `Float` in `[0.0, 1.0)` matching `java.util.Random.nextDouble()`. -/
def javaRandomNextDouble (state : UInt64) : Float × UInt64 :=
  let (hi, st1) := javaRandomNextBits state 26
  let (lo, st2) := javaRandomNextBits st1 27
  let combined : UInt64 := (hi.toUInt64 <<< 27) ||| lo.toUInt64
  let denom : Float := (9007199254740992.0 : Float) -- 2^53
  (combined.toNat.toFloat / denom, st2)

/-! ### Standard Module Registry -/

/-- Set of built-in / standard / community module names recognized without external `.tla` files. -/
def standardModuleSet : Std.HashSet String :=
  Std.HashSet.ofList [
    "Naturals", "Integers", "Reals", "Sequences", "FiniteSets", "Bags",
    "TLC", "TLCExt", "Randomization", "Json", "TransitiveClosure", "AnySet",
    "RealTime", "Toolbox", "IOUtils",
    "_Possible", "_TLCTrace", "_JsonTrace", "_DotTrace",
    "TLAPS", "NaturalsInduction", "FiniteSetTheorems", "SequenceTheorems",
    "Functions", "FunctionTheorems", "BagsTheorems", "WellFoundedInduction", "Folds"
  ]

@[inline] def isStandardModule (name : String) : Bool :=
  standardModuleSet.contains name

/-- Transitive standard module dependencies (`EXTENDS`). -/
def stdModuleDeps (name : String) : Array String :=
  match name with
  | "Integers"      => #["Naturals"]
  | "Reals"         => #["Integers", "Naturals"]
  | "Sequences"     => #["Naturals"]
  | "FiniteSets"    => #["Naturals", "Sequences"]
  | "Bags"          => #["Naturals", "FiniteSets"]
  | "TLC"           => #["Naturals", "Sequences", "FiniteSets"]
  | "TLCExt"        => #["TLC", "Integers", "Naturals", "Sequences", "FiniteSets"]
  | "Randomization" => #["Naturals", "FiniteSets", "Sequences"]
  | "Json"          => #["Sequences", "FiniteSets", "TLC", "Naturals"]
  | "_Possible"     => #["TLC", "TLCExt", "Naturals", "Sequences", "FiniteSets", "Integers"]
  | _               => #[]

/-- Built-in constant values (0-arity standard identifiers). -/
def stdConstant? (name : String) : Option TlaValue :=
  match name with
  | "TRUE"     => some (.bool true)
  | "FALSE"    => some (.bool false)
  | "BOOLEAN"  => some booleanSet
  | "STRING"   => some (.lazySet .string)
  | "Nat"      => some (.lazySet .nat)
  | "Int"      => some (.lazySet .int)
  | "EmptyBag" => some (.fn #[])
  | "Any"      => some (.lazySet .any)
  | "ANY"      => some (.lazySet .any)
  | _          => none

/-- Arity of standard/builtin operators (used when passed as higher-order values). -/
def stdOpArity? (name : String) : Option Nat :=
  match name with
  -- Core
  | "~" | "\\lnot" | "\\neg" | "SUBSET" | "UNION" | "DOMAIN" | "-." => some 1
  | "=" | "#" | "/=" | "<=>" | "/\\" | "\\/" | "=>" | "\\in" | "\\notin"
  | "\\subseteq" | "\\subset" | "\\supseteq" | "\\supset"
  | "\\cup" | "\\union" | "\\cap" | "\\intersect" | "\\" => some 2
  -- Naturals / Integers
  | "+" | "-" | "*" | "^" | "\\div" | "%" | ".." | "<" | ">" | "<=" | "=<" | ">=" => some 2
  -- Sequences
  | "Seq" | "Len" | "Head" | "Tail" => some 1
  | "\\o" | "\\circ" | "Append" | "SelectSeq" => some 2
  | "SubSeq" => some 3
  -- FiniteSets
  | "IsFiniteSet" | "Cardinality" => some 1
  -- Bags
  | "IsABag" | "BagToSet" | "SetToBag" | "BagUnion" | "BagCardinality" | "SubBag" => some 1
  | "BagIn" | "CopiesIn" | "\\oplus" | "(+)" | "\\ominus" | "(-)"
  | "\\sqsubseteq" | "SqSubseteq" | "BagOfAll" => some 2
  -- TLC
  | "JavaTime" => some 0
  | "PrintT" | "ToString" | "TLCEval" | "Permutations" | "TLCGet" | "RandomElement" => some 1
  | "Print" | "Assert" | ":>" | "@@" | "SortSeq" | "TLCSet" => some 2
  -- TLCExt
  | "Trace" | "CounterExample" => some 0
  | "ToTrace" | "TLCModelValue" | "TLCDefer" | "TLCNoOp" | "PickSuccessor"
  | "TLCFP" | "TLCEvalDefinition" => some 1
  | "AssertEq" | "AssertError" | "TLCGetOrDefault" | "TLCCache" => some 2
  | "TLCGetAndSet" => some 4
  -- Randomization
  | "RandomSubset" => some 2
  | "RandomSetOfSubsets" | "RandomSubsetSet" => some 3
  -- Json
  | "ToJson" | "ToJsonArray" | "ToJsonObject" => some 1
  -- TransitiveClosure
  | "Warshall" => some 1
  | _ => none

/-! ### Arithmetic Helpers -/

@[inline] def checkInt32 (n : Int) (rt : TlcRuntime) (desc : String) : EvalM Int :=
  if rt.strictInt32 && (n < minTlcInt || n > maxTlcInt) then
    evalErr s!"Overflow when computing {desc}" .moduleError
  else
    .ok n

/-- TLA+ integer exponentiation `base ^ exp` (`exp ≥ 0`, `0^0` undefined). -/
def tlaPow (base exp : Int) (rt : TlcRuntime) : EvalM Int := do
  if exp < 0 then
    return ← evalErr s!"The second argument of ^ should be a natural number, got {exp}" .moduleError
  if base == 0 && exp == 0 then
    return ← evalErr "0^0 is undefined." .moduleError
  let res := base ^ exp.toNat
  checkInt32 res rt s!"{base}^{exp}"

/-- TLA+ floor division `a \div b` (`b ≠ 0`). -/
def tlaDiv (a b : Int) (rt : TlcRuntime) : EvalM Int := do
  if b == 0 then
    return ← evalErr "The second argument of \\div is 0." .moduleError
  let q := Int.fdiv a b
  checkInt32 q rt s!"{a} \\div {b}"

/-- TLA+ Euclidean modulo `a % b` (`b > 0`, result in `0 .. b-1`). -/
def tlaMod (a b : Int) : EvalM Int := do
  if b ≤ 0 then
    return ← evalErr s!"The second argument of % should be a positive number, got {b}" .moduleError
  return Int.emod a b

/-! ### String Slicing Helper (1-based Character Indexing) -/

private def stringSliceChars (s : String) (startZero endZero : Nat) : String :=
  let chars := s.toList
  String.ofList ((chars.drop startZero).take (endZero - startZero))

/-! ### Permutations (`TLC!Permutations`) -/

/-- Generate all permutations of `elems` as canonical functions `elems[i] |-> perm[i]`. -/
partial def evalPermutations (s : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM TlaValue := do
  let elems ← toSetArray s maxSetSize
  let n := elems.size
  -- Check n! ≤ maxSetSize before materializing
  let mut fact : Nat := 1
  for i in [1:n+1] do
    fact := fact * i
    if fact > maxSetSize then
      return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
  let rec genPerms (avail : Array TlaValue) : Array (Array TlaValue) :=
    if avail.isEmpty then
      #[#[]]
    else Id.run do
      let mut out : Array (Array TlaValue) := #[]
      for i in [:avail.size] do
        let picked := avail[i]!
        let rest := avail.extract 0 i ++ avail.extract (i + 1) avail.size
        for sub in genPerms rest do
          out := out.push (#[picked] ++ sub)
      return out
  let perms := genPerms elems
  let mut fns : Array TlaValue := Array.mkEmpty perms.size
  for p in perms do
    let mut entries : Array (TlaValue × TlaValue) := Array.mkEmpty n
    for i in [:n] do
      entries := entries.push (elems[i]!, p[i]!)
    fns := fns.push (.fn entries)
  return mkSet fns

/-! ### Transitive Closure (`TransitiveClosure!Warshall`) -/

/-- Floyd-Warshall transitive closure over a finite set of 2-tuples `<<u, v>>`. -/
def evalWarshall (rel : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM TlaValue := do
  let pairs ← toSetArray rel maxSetSize
  let mut nodes : Array TlaValue := #[]
  let mut nodeIdx : Std.HashMap TlaValue Nat := {}
  let mut edges : Array (Nat × Nat) := Array.mkEmpty pairs.size
  for p in pairs do
    let seq ← asSequence p
    if seq.size != 2 then
      return ← evalErr s!"Warshall expects a set of 2-tuples, got element {formatValue p}" .moduleError
    let u := seq[0]!
    let v := seq[1]!
    let ui ← match nodeIdx.get? u with
      | some idx => pure idx
      | none =>
        let idx := nodes.size
        nodes := nodes.push u
        nodeIdx := nodeIdx.insert u idx
        pure idx
    let vi ← match nodeIdx.get? v with
      | some idx => pure idx
      | none =>
        let idx := nodes.size
        nodes := nodes.push v
        nodeIdx := nodeIdx.insert v idx
        pure idx
    edges := edges.push (ui, vi)
  let n := nodes.size
  let mut mat : Array Bool := Array.replicate (n * n) false
  for (u, v) in edges do
    mat := mat.set! (u * n + v) true
  for k in [:n] do
    for i in [:n] do
      if mat[i * n + k]! then
        for j in [:n] do
          if mat[k * n + j]! then
            mat := mat.set! (i * n + j) true
  let mut out : Array TlaValue := #[]
  for i in [:n] do
    for j in [:n] do
      if mat[i * n + j]! then
        if out.size ≥ maxSetSize then
          return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
        out := out.push (.tuple #[nodes[i]!, nodes[j]!])
  return mkSet out

/-! ### Bags Helpers (`Bags` Module) -/

private def bagIsValid (entries : Array (TlaValue × TlaValue)) : Bool :=
  entries.all fun (_, v) =>
    match v with
    | .int n => n > 0
    | _ => false

private def bagAdd (a b : TlaValue) : EvalM TlaValue := do
  let ae ← toFnEntries a
  let be ← toFnEntries b
  if !bagIsValid ae then
    return ← evalErr s!"First argument of (+) is not a bag: {formatValue a}" .moduleError
  if !bagIsValid be then
    return ← evalErr s!"Second argument of (+) is not a bag: {formatValue b}" .moduleError
  let mut out : Array (TlaValue × TlaValue) := Array.mkEmpty (ae.size + be.size)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < ae.size && j < be.size do
    let (ka, va) := ae[i]!
    let (kb, vb) := be[j]!
    match cmp ka kb with
    | .lt => out := out.push (ka, va); i := i + 1
    | .gt => out := out.push (kb, vb); j := j + 1
    | .eq =>
      let na ← asInt va
      let nb ← asInt vb
      out := out.push (ka, .int (na + nb))
      i := i + 1; j := j + 1
  while i < ae.size do
    out := out.push ae[i]!; i := i + 1
  while j < be.size do
    out := out.push be[j]!; j := j + 1
  return .fn out

private def bagSub (a b : TlaValue) : EvalM TlaValue := do
  let ae ← toFnEntries a
  let be ← toFnEntries b
  let mut out : Array (TlaValue × TlaValue) := Array.mkEmpty ae.size
  for (k, va) in ae do
    let na ← asInt va
    let nb ← match findFnKeyIdx be k with
      | none => pure (0 : Int)
      | some idx => asInt be[idx]!.2
    let diff := na - nb
    if diff > 0 then
      out := out.push (k, .int diff)
  return .fn out

private def bagSqSubseteq (a b : TlaValue) : EvalM Bool := do
  let ae ← toFnEntries a
  let be ← toFnEntries b
  for (k, va) in ae do
    let na ← asInt va
    let nb ← match findFnKeyIdx be k with
      | none => pure (0 : Int)
      | some idx => asInt be[idx]!.2
    if na > nb then return false
  return true

private def bagSubBag (b : TlaValue) (maxSetSize : Nat) : EvalM TlaValue := do
  let entries ← toFnEntries b
  if !bagIsValid entries then
    return ← evalErr s!"Argument of SubBag is not a bag: {formatValue b}" .moduleError
  let n := entries.size
  if n == 0 then
    return .set #[.fn #[]]
  let mut limits : Array Nat := Array.mkEmpty n
  let mut total : Nat := 1
  for (_, v) in entries do
    let c ← asInt v
    let lim := c.toNat + 1
    total := total * lim
    if total > maxSetSize then
      return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
    limits := limits.push lim
  let mut out : Array TlaValue := Array.mkEmpty total
  let mut idxs : Array Nat := Array.replicate n 0
  for _ in [:total] do
    let mut sub : Array (TlaValue × TlaValue) := #[]
    for k in [:n] do
      let cnt := idxs[k]!
      if cnt > 0 then
        sub := sub.push (entries[k]!.1, .int (Int.ofNat cnt))
    out := out.push (.fn sub)
    let mut pos := n
    while pos > 0 do
      pos := pos - 1
      let nxt := idxs[pos]! + 1
      if nxt < limits[pos]! then
        idxs := idxs.set! pos nxt
        break
      else
        idxs := idxs.set! pos 0
  return mkSet out

/-! ### `Json` Module Serializer & Pure JSON Parser -/

/-- Convert a `TlaValue` to TLC `Json!ToJson` format. -/
partial def tlcToJson (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM String := do
  match v with
  | .bool true => return "true"
  | .bool false => return "false"
  | .int n => return toString n
  | .str s => return quoteJson s
  | .modelVal name => return quoteJson name
  | .record fields =>
    let parts ← fields.mapM fun (k, val) => do
      return quoteJson k ++ ":" ++ (← tlcToJson val maxSetSize)
    return "{" ++ String.intercalate "," parts.toList ++ "}"
  | .tuple elems =>
    let parts ← elems.mapM (fun e => tlcToJson e maxSetSize)
    return "[" ++ String.intercalate "," parts.toList ++ "]"
  | .fn entries =>
    if isTupleDomain entries then
      let parts ← entries.mapM (fun (_, val) => tlcToJson val maxSetSize)
      return "[" ++ String.intercalate "," parts.toList ++ "]"
    else
      let parts ← entries.mapM fun (k, val) => do
        let ks := match k with
          | .str s => s
          | _ => formatValue k
        return quoteJson ks ++ ":" ++ (← tlcToJson val maxSetSize)
      return "{" ++ String.intercalate "," parts.toList ++ "}"
  | .set _ | .interval _ _ | .lazySet _ =>
    let elems ← toSetArray v maxSetSize
    let parts ← elems.mapM (fun e => tlcToJson e maxSetSize)
    return "[" ++ String.intercalate "," parts.toList ++ "]"
  | .opVal _ _ _ =>
    evalErr s!"Cannot convert value: unsupported value type {formatValue v}"

/-- `Json!ToJsonArray` -/
def tlcToJsonArray (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM String := do
  match v with
  | .tuple elems =>
    let parts ← elems.mapM (fun e => tlcToJson e maxSetSize)
    return "[" ++ String.intercalate "," parts.toList ++ "]"
  | .fn _ => tlcToJson v maxSetSize
  | .set _ | .interval _ _ | .lazySet _ =>
    let elems ← toSetArray v maxSetSize
    let parts ← elems.mapM (fun e => tlcToJson e maxSetSize)
    return "[" ++ String.intercalate "," parts.toList ++ "]"
  | _ => evalErr s!"Cannot convert value to JSON array: {formatValue v}"

/-- `Json!ToJsonObject` -/
def tlcToJsonObject (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM String := do
  match v with
  | .record _ => tlcToJson v maxSetSize
  | .tuple elems =>
    let mut parts : Array String := Array.mkEmpty elems.size
    for i in [:elems.size] do
      parts := parts.push (s!"\"{i}\":" ++ (← tlcToJson elems[i]! maxSetSize))
    return "{" ++ String.intercalate "," parts.toList ++ "}"
  | .fn _ => tlcToJson v maxSetSize
  | _ => evalErr s!"Cannot convert value to JSON object: {formatValue v}"

/-- Minimal recursive-descent JSON parser returning `TlaValue` (for `JsonDeserialize`). -/
partial def parseJsonToTlaValue (input : String) : EvalM TlaValue := do
  let bytes := input.toUTF8
  let n := bytes.size
  let skipWs (i : Nat) : Nat := Id.run do
    let mut p := i
    while p < n do
      let c := bytes.get! p
      if c == 32 || c == 9 || c == 10 || c == 13 then p := p + 1
      else break
    return p
  let parseStr (start : Nat) : EvalM (String × Nat) := do
    let mut p := start + 1
    let mut out := ""
    while p < n do
      let c := bytes.get! p
      if c == 34 then return (out, p + 1) -- '"'
      else if c == 92 then -- '\\'
        p := p + 1
        if p ≥ n then return ← evalErr "Unterminated JSON string escape"
        let esc := bytes.get! p
        let ch : Char :=
          if esc == 34 then '"'
          else if esc == 92 then '\\'
          else if esc == 47 then '/'
          else if esc == 98 then '\x08'
          else if esc == 102 then '\x0c'
          else if esc == 110 then '\n'
          else if esc == 114 then '\r'
          else if esc == 116 then '\t'
          else Char.ofNat esc.toNat
        out := out.push ch
        p := p + 1
      else
        out := out.push (Char.ofNat c.toNat)
        p := p + 1
    evalErr "Unterminated JSON string"
  let rec parseVal (start : Nat) : EvalM (TlaValue × Nat) := do
    let p := skipWs start
    if p ≥ n then return ← evalErr "Unexpected end of JSON input"
    let c := bytes.get! p
    if c == 34 then
      let (s, p') ← parseStr p
      return (.str s, p')
    else if c == 123 then -- '{'
      let mut q := skipWs (p + 1)
      let mut fields : Array (String × TlaValue) := #[]
      if q < n && bytes.get! q == 125 then
        return (.record #[], q + 1)
      while q < n do
        if bytes.get! q != 34 then return ← evalErr "Expected JSON object key string"
        let (k, q1) ← parseStr q
        let q2 := skipWs q1
        if q2 ≥ n || bytes.get! q2 != 58 then return ← evalErr "Expected ':' in JSON object"
        let (v, q3) ← parseVal (q2 + 1)
        fields := fields.push (k, v)
        let q4 := skipWs q3
        if q4 < n && bytes.get! q4 == 44 then q := skipWs (q4 + 1)
        else if q4 < n && bytes.get! q4 == 125 then return (mkRecord fields, q4 + 1)
        else return ← evalErr "Expected ',' or '}' in JSON object"
      evalErr "Unterminated JSON object"
    else if c == 91 then -- '['
      let mut q := skipWs (p + 1)
      let mut elems : Array TlaValue := #[]
      if q < n && bytes.get! q == 93 then
        return (.tuple #[], q + 1)
      while q < n do
        let (v, q1) ← parseVal q
        elems := elems.push v
        let q2 := skipWs q1
        if q2 < n && bytes.get! q2 == 44 then q := skipWs (q2 + 1)
        else if q2 < n && bytes.get! q2 == 93 then return (.tuple elems, q2 + 1)
        else return ← evalErr "Expected ',' or ']' in JSON array"
      evalErr "Unterminated JSON array"
    else if c == 116 then -- true
      if p + 4 ≤ n then return (.bool true, p + 4)
      else evalErr "Invalid JSON literal"
    else if c == 102 then -- false
      if p + 5 ≤ n then return (.bool false, p + 5)
      else evalErr "Invalid JSON literal"
    else if c == 110 then -- null
      evalErr "Cannot convert value: unsupported JSON value null"
    else if c == 45 || (c ≥ 48 && c ≤ 57) then
      let mut q := p
      let isNeg := c == 45
      if isNeg then q := q + 1
      let mut acc : Int := 0
      let mut digits := 0
      while q < n do
        let d := bytes.get! q
        if d ≥ 48 && d ≤ 57 then
          acc := acc * 10 + Int.ofNat (d.toNat - 48)
          digits := digits + 1
          q := q + 1
        else
          break
      if digits == 0 then return ← evalErr "Invalid JSON integer"
      return (.int (if isNeg then -acc else acc), q)
    else
      evalErr s!"Unexpected character in JSON at offset {p}"
  let (val, _) ← parseVal 0
  return val

/-! ### `Randomization` Helpers -/

private def parseProbFloat (s : String) : Option Float :=
  -- Simple decimal probability parser (e.g. "0.5", "0.25", "1", "0", "1.0")
  let t := s.trimAscii.toString
  if t == "0" || t == "0.0" then some 0.0
  else if t == "1" || t == "1.0" then some 1.0
  else
    match t.splitOn "." with
    | [intPart] =>
      match intPart.toNat? with
      | some n => if n ≤ 1 then some n.toFloat else none
      | none => none
    | [intPart, fracPart] =>
      let iOpt := if intPart.isEmpty then some 0 else intPart.toNat?
      match iOpt, fracPart.toNat? with
      | some i, some f =>
        let scale : Float := (10.0 : Float) ^ fracPart.length.toFloat
        let v := i.toFloat + f.toFloat / scale
        if v ≥ 0.0 && v ≤ 1.0 then some v else none
      | _, _ => none
    | _ => none

private def evalRandomSubset (k : Nat) (s : TlaValue) (rt : TlcRuntime) : EvalM (TlaValue × TlcRuntime) := do
  let elems ← toSetArray s rt.maxSetSize
  let n := elems.size
  if k ≥ n then
    return (.set elems, rt)
  -- Partial Fisher-Yates shuffle choosing k elements
  let mut pool := elems
  let mut st := rt.rngState
  let mut picked : Array TlaValue := Array.mkEmpty k
  for i in [:k] do
    let rem := n - i
    let (offset, st') := javaRandomNextInt st rem
    st := st'
    let j := i + offset
    let chosen := pool[j]!
    pool := pool.set! j pool[i]!
    picked := picked.push chosen
  return (mkSet picked, { rt with rngState := st })

private def evalTossSubsets (elems : Array TlaValue) (picks : Nat) (prob : Float) (rt : TlcRuntime) :
    EvalM (TlaValue × TlcRuntime) := do
  let mut st := rt.rngState
  let mut sets : Array TlaValue := Array.mkEmpty picks
  for _ in [:picks] do
    let mut sub : Array TlaValue := #[]
    for e in elems do
      let (u, st') := javaRandomNextDouble st
      st := st'
      if u < prob then
        sub := sub.push e
    sets := sets.push (.set sub)
  return (mkSet sets, { rt with rngState := st })

/-! ### `TLC` Register & Runtime Queries -/

private def evalTlcGet (key : TlaValue) (rt : TlcRuntime) : EvalM TlaValue := do
  match key with
  | .int n =>
    if n < 0 then
      evalErr s!"The argument of TLCGet should be a nonnegative integer, got {n}" .moduleError
    else
      match rt.registers.get? n.toNat with
      | some v => return v
      | none => evalErr s!"TLCGet({n}) was undefined." .moduleError
  | .str s =>
    match s with
    | "level"     => return .int (Int.ofNat rt.level)
    | "diameter"  => return .int (Int.ofNat rt.diameter)
    | "generated" => return .int (Int.ofNat rt.generated)
    | "distinct"  => return .int (Int.ofNat rt.distinct)
    | "queue"     => return .int (Int.ofNat rt.queueSize)
    | "duration"  => return .int 0
    | "stats" =>
      return mkRecord #[
        ("diameter", .int (Int.ofNat rt.diameter)),
        ("distinct", .int (Int.ofNat rt.distinct)),
        ("duration", .int 0),
        ("generated", .int (Int.ofNat rt.generated)),
        ("initial", .int (Int.ofNat rt.initialStates)),
        ("queue", .int (Int.ofNat rt.queueSize)),
        ("worker", .int 0)
      ]
    | "config" =>
      return mkRecord #[
        ("deadlock", .bool rt.checkDeadlock),
        ("fingerprint", .str (fp64ToSignedString (FP64Table.ofIndex rt.fpIndex).poly)),
        ("install", .str "tla-lean"),
        ("mode", .str "bfs"),
        ("seed", .str "0"),
        ("worker", .int (Int.ofNat rt.workers))
      ]
    | "action" =>
      return mkRecord #[
        ("location", mkRecord #[
          ("beginColumn", .int 0), ("beginLine", .int 0),
          ("endColumn", .int 0), ("endLine", .int 0),
          ("module", .str "--TLA+ BUILTINS--")
        ]),
        ("name", .str "UnnamedAction")
      ]
    | _ =>
      if s.startsWith "s:" then
        match rt.namedRegisters.get? s with
        | some v => return v
        | none => evalErr s!"TLCGet({s}) was undefined." .moduleError
      else if s.startsWith "-D" then
        let prop := (s.drop 2).toString
        return .str (rt.properties.getD prop s)
      else
        evalErr s!"TLCGet({s}) was undefined." .moduleError
  | _ =>
    evalErr s!"The argument of TLCGet should be a nonnegative integer or string, got {formatValue key}" .moduleError

private def evalTlcSet (key val : TlaValue) (rt : TlcRuntime) : EvalM (TlaValue × TlcRuntime) := do
  match key with
  | .int n =>
    if n < 0 then
      evalErr s!"The first argument of TLCSet should be a nonnegative integer, got {n}" .moduleError
    else
      return (.bool true, { rt with registers := rt.registers.insert n.toNat val })
  | .str s =>
    if s == "exit" then
      let stopped := match val with | .bool true => true | _ => rt.stopped
      return (.bool true, { rt with stopped })
    else if s == "pause" then
      return (.bool true, rt)
    else if s.startsWith "s:" then
      return (.bool true, { rt with namedRegisters := rt.namedRegisters.insert s val })
    else if s.startsWith "-D" then
      let prop := (s.drop 2).toString
      return (.bool true, { rt with properties := rt.properties.insert prop (formatValue val) })
    else
      evalErr s!"The first argument of TLCSet is invalid: {formatValue key}" .moduleError
  | _ =>
    evalErr s!"The first argument of TLCSet should be a nonnegative integer, got {formatValue key}" .moduleError

/-! ### Main First-Order Standard Operator Dispatcher -/

private def requireArity (name : String) (args : Array TlaValue) (expected : Nat) : EvalM Unit :=
  if args.size == expected then .ok ()
  else evalErr s!"Operator {name} expects {expected} argument(s), got {args.size}" .eval

/-- Evaluate any first-order standard or extension module operator. -/
def evalStdOp (name : String) (args : Array TlaValue) (rt : TlcRuntime) :
    EvalM (TlaValue × TlcRuntime) := do
  let maxSz := rt.maxSetSize
  match name with
  -- Core constants & logic
  | "TRUE" => return (.bool true, rt)
  | "FALSE" => return (.bool false, rt)
  | "BOOLEAN" => return (booleanSet, rt)
  | "STRING" => return (.lazySet .string, rt)
  | "~" | "\\lnot" | "\\neg" =>
    requireArity name args 1
    return (.bool !(← asBool args[0]!), rt)
  | "=" =>
    requireArity name args 2
    return (.bool (← tlaEqual args[0]! args[1]! maxSz), rt)
  | "#" | "/=" =>
    requireArity name args 2
    return (.bool !(← tlaEqual args[0]! args[1]! maxSz), rt)
  | "<=>" =>
    requireArity name args 2
    return (.bool ((← asBool args[0]!) == (← asBool args[1]!)), rt)
  | "/\\" =>
    requireArity name args 2
    return (.bool ((← asBool args[0]!) && (← asBool args[1]!)), rt)
  | "\\/" =>
    requireArity name args 2
    return (.bool ((← asBool args[0]!) || (← asBool args[1]!)), rt)
  | "=>" =>
    requireArity name args 2
    return (.bool (!(← asBool args[0]!) || (← asBool args[1]!)), rt)
  -- Core sets & functions
  | "\\in" =>
    requireArity name args 2
    return (.bool (← isMember args[0]! args[1]! maxSz), rt)
  | "\\notin" =>
    requireArity name args 2
    return (.bool !(← isMember args[0]! args[1]! maxSz), rt)
  | "\\subseteq" =>
    requireArity name args 2
    return (.bool (← isSubset args[0]! args[1]! maxSz), rt)
  | "\\subset" =>
    requireArity name args 2
    let sub ← isSubset args[0]! args[1]! maxSz
    if !sub then return (.bool false, rt)
    return (.bool !(← tlaEqual args[0]! args[1]! maxSz), rt)
  | "\\supseteq" =>
    requireArity name args 2
    return (.bool (← isSubset args[1]! args[0]! maxSz), rt)
  | "\\supset" =>
    requireArity name args 2
    let sub ← isSubset args[1]! args[0]! maxSz
    if !sub then return (.bool false, rt)
    return (.bool !(← tlaEqual args[0]! args[1]! maxSz), rt)
  | "\\cup" | "\\union" =>
    requireArity name args 2
    return (← setUnion args[0]! args[1]! maxSz, rt)
  | "\\cap" | "\\intersect" =>
    requireArity name args 2
    return (← setInter args[0]! args[1]!, rt)
  | "\\" =>
    requireArity name args 2
    return (← setDiff args[0]! args[1]!, rt)
  | "SUBSET" =>
    requireArity name args 1
    if !args[0]!.isSet then
      return ← evalErr s!"SUBSET expects a set, got {formatValue args[0]!}" .typeError
    return (.lazySet (.subset args[0]!), rt)
  | "UNION" =>
    requireArity name args 1
    if !args[0]!.isSet then
      return ← evalErr s!"UNION expects a set, got {formatValue args[0]!}" .typeError
    match args[0]! with
    | .set outer =>
      if outer.all (fun e => match e with | .set _ => true | _ => false) then
        let mut acc : Array TlaValue := #[]
        for inner in outer do
          match inner with
          | .set elems => acc ← mergeUnionSorted acc elems maxSz
          | _ => pure ()
        return (.set acc, rt)
      else
        return (.lazySet (.union args[0]!), rt)
    | _ => return (.lazySet (.union args[0]!), rt)
  | "DOMAIN" =>
    requireArity name args 1
    return (← domain args[0]!, rt)
  -- Naturals & Integers
  | "Nat" => return (.lazySet .nat, rt)
  | "Int" => return (.lazySet .int, rt)
  | "+" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← checkInt32 (a + b) rt s!"{a}+{b}"), rt)
  | "-" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← checkInt32 (a - b) rt s!"{a}-{b}"), rt)
  | "-." =>
    requireArity name args 1
    let a ← asInt args[0]!
    return (.int (← checkInt32 (-a) rt s!"-{a}"), rt)
  | "*" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← checkInt32 (a * b) rt s!"{a}*{b}"), rt)
  | "^" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← tlaPow a b rt), rt)
  | "\\div" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← tlaDiv a b rt), rt)
  | "%" =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.int (← tlaMod a b), rt)
  | ".." =>
    requireArity name args 2
    let a ← asInt args[0]!; let b ← asInt args[1]!
    return (.interval a b, rt)
  | "<" =>
    requireArity name args 2
    return (.bool ((← asInt args[0]!) < (← asInt args[1]!)), rt)
  | ">" =>
    requireArity name args 2
    return (.bool ((← asInt args[0]!) > (← asInt args[1]!)), rt)
  | "<=" | "=<" =>
    requireArity name args 2
    return (.bool ((← asInt args[0]!) ≤ (← asInt args[1]!)), rt)
  | ">=" =>
    requireArity name args 2
    return (.bool ((← asInt args[0]!) ≥ (← asInt args[1]!)), rt)
  -- Sequences (with TLC string support for Len, \o, Tail, SubSeq)
  | "Seq" =>
    requireArity name args 1
    if !args[0]!.isSet then
      return ← evalErr s!"Seq expects a set, got {formatValue args[0]!}" .typeError
    return (.lazySet (.seqSet args[0]!), rt)
  | "Len" =>
    requireArity name args 1
    match args[0]! with
    | .str s => return (.int (Int.ofNat s.length), rt)
    | v =>
      let seq ← asSequence v
      return (.int (Int.ofNat seq.size), rt)
  | "\\o" | "\\circ" =>
    requireArity name args 2
    match args[0]! with
    | .str s1 =>
      let s2 ← asStr args[1]!
      return (.str (s1 ++ s2), rt)
    | v1 =>
      let s1 ← asSequence v1
      let s2 ← asSequence args[1]!
      return (.tuple (s1 ++ s2), rt)
  | "Append" =>
    requireArity name args 2
    let seq ← asSequence args[0]!
    return (.tuple (seq.push args[1]!), rt)
  | "Head" =>
    requireArity name args 1
    let seq ← asSequence args[0]!
    if h : 0 < seq.size then return (seq[0], rt)
    else evalErr "Attempted to apply Head to the empty sequence." .moduleError
  | "Tail" =>
    requireArity name args 1
    match args[0]! with
    | .str s =>
      if s.isEmpty then evalErr "Attempted to apply Tail to the empty string." .moduleError
      else return (.str (stringSliceChars s 1 s.length), rt)
    | v =>
      let seq ← asSequence v
      if seq.isEmpty then evalErr "Attempted to apply Tail to the empty sequence." .moduleError
      else return (.tuple (seq.extract 1 seq.size), rt)
  | "SubSeq" =>
    requireArity name args 3
    let m ← asInt args[1]!
    let n ← asInt args[2]!
    match args[0]! with
    | .str s =>
      if m > n then return (.str "", rt)
      if m < 1 || n > Int.ofNat s.length then
        return ← evalErr s!"SubSeq indices {m}..{n} out of bounds for string of length {s.length}" .moduleError
      return (.str (stringSliceChars s (m - 1).toNat n.toNat), rt)
    | v =>
      let seq ← asSequence v
      if m > n then return (.tuple #[], rt)
      if m < 1 || n > Int.ofNat seq.size then
        return ← evalErr s!"SubSeq indices {m}..{n} out of bounds for sequence of length {seq.size}" .moduleError
      return (.tuple (seq.extract (m - 1).toNat n.toNat), rt)
  -- FiniteSets
  | "IsFiniteSet" =>
    requireArity name args 1
    return (.bool (← isFiniteSet args[0]! maxSz), rt)
  | "Cardinality" =>
    requireArity name args 1
    if !args[0]!.isSet then
      return ← evalErr s!"Attempted to compute cardinality of non-set {formatValue args[0]!}" .moduleError
    return (.int (Int.ofNat (← cardinality args[0]! maxSz)), rt)
  -- Bags
  | "EmptyBag" => return (.fn #[], rt)
  | "IsABag" =>
    requireArity name args 1
    if !args[0]!.isFunction then return (.bool false, rt)
    let entries ← toFnEntries args[0]!
    return (.bool (bagIsValid entries), rt)
  | "BagToSet" =>
    requireArity name args 1
    return (← domain args[0]!, rt)
  | "SetToBag" =>
    requireArity name args 1
    let elems ← toSetArray args[0]! maxSz
    return (.fn (elems.map fun e => (e, .int 1)), rt)
  | "BagIn" =>
    requireArity name args 2
    let entries ← toFnEntries args[1]!
    match findFnKeyIdx entries args[0]! with
    | none => return (.bool false, rt)
    | some idx =>
      let c ← asInt entries[idx]!.2
      return (.bool (c > 0), rt)
  | "CopiesIn" =>
    requireArity name args 2
    let entries ← toFnEntries args[1]!
    match findFnKeyIdx entries args[0]! with
    | none => return (.int 0, rt)
    | some idx =>
      let c ← asInt entries[idx]!.2
      return (.int c, rt)
  | "\\oplus" | "(+)" =>
    requireArity name args 2
    return (← bagAdd args[0]! args[1]!, rt)
  | "\\ominus" | "(-)" =>
    requireArity name args 2
    return (← bagSub args[0]! args[1]!, rt)
  | "BagUnion" =>
    requireArity name args 1
    let bags ← toSetArray args[0]! maxSz
    let mut acc : TlaValue := .fn #[]
    for b in bags do
      acc ← bagAdd acc b
    return (acc, rt)
  | "\\sqsubseteq" | "SqSubseteq" =>
    requireArity name args 2
    return (.bool (← bagSqSubseteq args[0]! args[1]!), rt)
  | "SubBag" =>
    requireArity name args 1
    return (← bagSubBag args[0]! maxSz, rt)
  | "BagCardinality" =>
    requireArity name args 1
    let entries ← toFnEntries args[0]!
    let mut total : Int := 0
    for (_, v) in entries do
      let c ← asInt v
      if c ≤ 0 then return ← evalErr s!"Argument of BagCardinality is not a bag: {formatValue args[0]!}" .moduleError
      total := total + c
    return (.int total, rt)
  -- TLC
  | "Print" =>
    requireArity name args 2
    let s1 ← formatValueExpanded args[0]! maxSz
    let s2 ← formatValueExpanded args[1]! maxSz
    let line := s1 ++ "  " ++ s2
    return (args[1]!, { rt with prints := rt.prints.push line })
  | "PrintT" =>
    requireArity name args 1
    let s1 ← formatValueExpanded args[0]! maxSz
    return (.bool true, { rt with prints := rt.prints.push s1 })
  | "Assert" =>
    requireArity name args 2
    match args[0]! with
    | .bool true => return (.bool true, rt)
    | .bool false =>
      let msg ← formatValueExpanded args[1]! maxSz
      evalErr s!"The first argument of Assert evaluated to FALSE; the second argument was:\n{msg}" .assertFailed
    | other =>
      evalErr s!"The first argument of Assert should be a boolean, got {formatValue other}" .moduleError
  | "JavaTime" =>
    return (.int 0, rt)
  | ":>" =>
    requireArity name args 2
    return (.fn #[(args[0]!, args[1]!)], rt)
  | "@@" =>
    requireArity name args 2
    return (← fnOverride args[0]! args[1]!, rt)
  | "ToString" =>
    requireArity name args 1
    return (.str (← formatValueExpanded args[0]! maxSz), rt)
  | "TLCEval" =>
    requireArity name args 1
    match args[0]! with
    | .lazySet s =>
      match s with
      | .nat | .int | .string | .any | .seqSet _ => return (args[0]!, rt)
      | _ => return (.set (← toSetArray args[0]! maxSz), rt)
    | .interval _ _ => return (.set (← toSetArray args[0]! maxSz), rt)
    | v => return (v, rt)
  | "Permutations" =>
    requireArity name args 1
    return (← evalPermutations args[0]! maxSz, rt)
  | "TLCGet" =>
    requireArity name args 1
    return (← evalTlcGet args[0]! rt, rt)
  | "TLCSet" =>
    requireArity name args 2
    evalTlcSet args[0]! args[1]! rt
  | "Any" | "ANY" =>
    return (.lazySet .any, rt)
  | "RandomElement" =>
    requireArity name args 1
    let elems ← toSetArray args[0]! maxSz
    if elems.isEmpty then
      return ← evalErr "Attempted to apply RandomElement to the empty set." .moduleError
    let (idx, st') := javaRandomNextInt rt.rngState elems.size
    return (elems[idx]!, { rt with rngState := st' })
  -- TLCExt
  | "AssertEq" =>
    requireArity name args 2
    if ← tlaEqual args[0]! args[1]! maxSz then
      return (.bool true, rt)
    else
      evalErr s!"AssertEq failed: {formatValue args[0]!} # {formatValue args[1]!}" .assertFailed
  | "TLCGetOrDefault" =>
    requireArity name args 2
    match evalTlcGet args[0]! rt with
    | .ok v => return (v, rt)
    | .error _ => return (args[1]!, rt)
  | "TLCModelValue" =>
    requireArity name args 1
    let s ← asStr args[0]!
    return (.modelVal s, rt)
  | "TLCNoOp" =>
    requireArity name args 1
    return (args[0]!, rt)
  | "TLCDefer" =>
    return (.bool true, rt)
  | "PickSuccessor" =>
    return (.bool true, rt)
  | "TLCCache" =>
    requireArity name args 2
    return (args[0]!, rt)
  | "TLCFP" =>
    requireArity name args 1
    let table := FP64Table.ofIndex rt.fpIndex
    let fp ← fp64ExtendValue (fp64Init table) args[0]! table rt.modelRanks maxSz
    let low32 : UInt32 := (fp &&& 0xffffffff).toUInt32
    let signed : Int :=
      if low32 &&& 0x80000000 == 0 then Int.ofNat low32.toNat
      else Int.ofNat low32.toNat - (4294967296 : Int)
    return (.int signed, rt)
  | "CounterExample" =>
    return (mkRecord #[("action", emptySet), ("state", emptySet)], rt)
  | "ToTrace" =>
    requireArity name args 1
    let statesVal ← applyField args[0]! "state"
    let statePairs ← toSetArray statesVal maxSz
    let mut indexed : Array (Int × TlaValue) := Array.mkEmpty statePairs.size
    for pair in statePairs do
      let seq ← asSequence pair
      if seq.size != 2 then
        return ← evalErr s!"Invalid CounterExample state entry: {formatValue pair}" .moduleError
      indexed := indexed.push (← asInt seq[0]!, seq[1]!)
    let sorted := indexed.qsort (fun a b => a.1 < b.1)
    return (.tuple (sorted.map Prod.snd), rt)
  | "Trace" =>
    return (.tuple #[], rt)
  -- Randomization
  | "RandomSubset" =>
    requireArity name args 2
    let k ← asInt args[0]!
    if k < 0 then
      return ← evalErr s!"First argument of RandomSubset must be nonnegative, got {k}" .moduleError
    evalRandomSubset k.toNat args[1]! rt
  | "RandomSetOfSubsets" =>
    requireArity name args 3
    let picks ← asInt args[0]!
    let sz ← asInt args[1]!
    if picks < 0 || sz < 0 then
      return ← evalErr "RandomSetOfSubsets expects nonnegative counts" .moduleError
    let elems ← toSetArray args[2]! maxSz
    if sz.toNat > elems.size then
      return ← evalErr s!"Second argument of RandomSetOfSubsets ({sz}) exceeds set size {elems.size}" .moduleError
    let prob : Float := if elems.isEmpty then 0.0 else sz.toNat.toFloat / elems.size.toFloat
    evalTossSubsets elems picks.toNat prob rt
  | "RandomSubsetSet" =>
    requireArity name args 3
    let picks ← asInt args[0]!
    let pStr ← asStr args[1]!
    if picks < 0 then
      return ← evalErr "RandomSubsetSet expects nonnegative count" .moduleError
    match parseProbFloat pStr with
    | none => evalErr s!"RandomSubsetSet invalid probability string: {pStr}" .moduleError
    | some prob =>
      let elems ← toSetArray args[2]! maxSz
      evalTossSubsets elems picks.toNat prob rt
  -- Json
  | "ToJson" =>
    requireArity name args 1
    return (.str (← tlcToJson args[0]! maxSz), rt)
  | "ToJsonArray" =>
    requireArity name args 1
    return (.str (← tlcToJsonArray args[0]! maxSz), rt)
  | "ToJsonObject" =>
    requireArity name args 1
    return (.str (← tlcToJsonObject args[0]! maxSz), rt)
  -- TransitiveClosure
  | "Warshall" =>
    requireArity name args 1
    return (← evalWarshall args[0]! maxSz, rt)
  | _ =>
    evalErr s!"Unknown standard operator '{name}'" .eval

/-- Evaluate higher-order standard operators (`SelectSeq`, `SortSeq`, `BagOfAll`, `TLCGetAndSet`). -/
def evalHigherOrderStdOp (name : String) (args : Array TlaValue)
    (callOp : TlaValue → Array TlaValue → TlcRuntime → EvalM (TlaValue × TlcRuntime))
    (rt : TlcRuntime) : EvalM (TlaValue × TlcRuntime) := do
  match name with
  | "SelectSeq" =>
    requireArity name args 2
    let seq ← asSequence args[0]!
    let pred := args[1]!
    let mut curRt := rt
    let mut out : Array TlaValue := #[]
    for e in seq do
      let (res, rt') ← callOp pred #[e] curRt
      curRt := rt'
      if ← asBool res then
        out := out.push e
    return (.tuple out, curRt)
  | "SortSeq" =>
    requireArity name args 2
    let seq ← asSequence args[0]!
    let cmpOp := args[1]!
    if seq.size ≤ 1 then
      return (.tuple seq, rt)
    -- Stable insertion sort matching TLC's SortSeq order
    let mut curRt := rt
    let mut sorted : Array TlaValue := #[seq[0]!]
    for i in [1:seq.size] do
      let elem := seq[i]!
      let mut pos := sorted.size
      while pos > 0 do
        let (ltVal, rt') ← callOp cmpOp #[elem, sorted[pos - 1]!] curRt
        curRt := rt'
        if ← asBool ltVal then
          pos := pos - 1
        else
          break
      sorted := sorted.insertIdxIfInBounds pos elem
    return (.tuple sorted, curRt)
  | "BagOfAll" =>
    requireArity name args 2
    let mapOp := args[0]!
    let entries ← toFnEntries args[1]!
    let mut curRt := rt
    let mut acc : Std.HashMap TlaValue Int := {}
    for (k, v) in entries do
      let cnt ← asInt v
      let (k', rt') ← callOp mapOp #[k] curRt
      curRt := rt'
      let prev := acc.getD k' 0
      acc := acc.insert k' (prev + cnt)
    let mut pairs : Array (TlaValue × TlaValue) := Array.mkEmpty acc.size
    for (k, cnt) in acc.toList do
      if cnt > 0 then
        pairs := pairs.push (k, .int cnt)
    return (mkFn pairs, curRt)
  | "TLCGetAndSet" =>
    requireArity name args 4
    let key := args[0]!
    let op := args[1]!
    let val := args[2]!
    let dflt := args[3]!
    let oldVal := match evalTlcGet key rt with
      | .ok v => v
      | .error _ => dflt
    let (newVal, rt1) ← callOp op #[oldVal, val] rt
    let (_, rt2) ← evalTlcSet key newVal rt1
    return (oldVal, rt2)
  | _ =>
    evalStdOp name args rt

end Tla.Core
