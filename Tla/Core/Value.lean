import Std.Data.HashMap

/-!
# TLA+ Runtime Values (`Tla.Core.Value`)

Pure, computable, canonical TLA+ value representation with:
- Unified TLC-compatible total ordering (`TlaValue.cmp`) where `tuple`, `record`, and `fn`
  inhabit the same function equivalence class and `set`, `interval`, and `lazySet .boolean`
  inhabit the same finite-set equivalence class.
- Total, kernel-checkable canonical set/record/function constructors (`insertSorted`,
  `dedupSorted`, `mkSet`, `mkRecord`, `mkFn`) designed for direct verification in
  `Tla.Proofs.ValueOrder`.
- Lazy set representations (`interval`, `nat`, `int`, `string`, `boolean`, `any`, `subset`,
  `funcSet`, `recSet`, `product`, `seqSet`, `union`, `setOp`) with O(1)/lazy membership and
  bounded enumeration (`toSetArray` with `maxSetSize`).
- TLC-exact `formatValue` and typed `pstack/statechart` JSON serializer (`toStatechartJson`).
-/

namespace Tla.Core

/-- Classification of runtime / evaluation errors. -/
inductive TlaErrorKind where
  | eval
  | typeError
  | setBound
  | domainError
  | assertFailed
  | unsupported
  | configError
  | moduleError
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Structured TLA+ evaluation / runtime error. -/
structure TlaError where
  kind : TlaErrorKind := .eval
  message : String
  deriving BEq, Repr, Inhabited

instance : ToString TlaError where
  toString e := e.message

/-- Pure evaluation result monad. -/
abbrev EvalM := Except TlaError

@[inline] def evalErr {α : Type} (msg : String) (kind : TlaErrorKind := .eval) : EvalM α :=
  .error { kind, message := msg }

/-- Default TLC maximum enumerable set size (`-maxSetSize`, default 1,000,000). -/
def defaultMaxSetSize : Nat := 1000000

/-- TLC 32-bit signed integer bounds. -/
def minTlcInt : Int := -2147483648
def maxTlcInt : Int := 2147483647

/-- Binary lazy set operations (`\cup`, `\cap`, `\`). -/
inductive SetOpKind where
  | union
  | inter
  | diff
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

mutual
  /-- Lazy / symbolic set values that avoid eager materialization until needed. -/
  inductive LazySet where
    | nat
    | int
    | string
    | boolean
    | any
    | subset (base : TlaValue)
    | funcSet (dom ran : TlaValue)
    | recSet (fields : Array (String × TlaValue))
    | product (factors : Array TlaValue)
    | seqSet (base : TlaValue)
    | union (base : TlaValue)
    | setOp (op : SetOpKind) (lhs rhs : TlaValue)

  /-- Core TLA+ runtime value representation.
      Invariants maintained by smart constructors:
      - `set elems`: strictly sorted by `TlaValue.cmp` and deduplicated.
      - `tuple elems`: 1-indexed sequence representing domain `1..elems.size`.
      - `record fields`: strictly sorted by field name (`String`) and deduplicated.
      - `fn entries`: strictly sorted by domain key (`TlaValue.cmp`) and deduplicated.
  -/
  inductive TlaValue where
    | bool (b : Bool)
    | int (n : Int)
    | str (s : String)
    | modelVal (name : String)
    | set (elems : Array TlaValue)
    | tuple (elems : Array TlaValue)
    | record (fields : Array (String × TlaValue))
    | fn (entries : Array (TlaValue × TlaValue))
    | interval (lo hi : Int)
    | lazySet (s : LazySet)
    | opVal (name : String) (arity : Nat) (id : Nat)
end

instance : Inhabited TlaValue := ⟨.bool false⟩
instance : Inhabited LazySet := ⟨.nat⟩

namespace TlaValue

/-- Canonical empty set `{}`. -/
def emptySet : TlaValue := .set #[]

/-- Canonical empty tuple / sequence `<<>>`. -/
def emptyTuple : TlaValue := .tuple #[]

/-- Canonical `BOOLEAN` set `{FALSE, TRUE}`. -/
def booleanSet : TlaValue := .set #[.bool false, .bool true]

/-- Check if a model value has a TLC single-character type prefix (e.g. `t_a` -> `some 't'`). -/
def modelValType (name : String) : Option Char :=
  let bytes := name.toUTF8
  if bytes.size > 2 && bytes.get! 1 == '_'.toNat.toUInt8 then
    some (Char.ofNat (bytes.get! 0).toNat)
  else
    none

/-- Cardinality of an integer interval `lo..hi` (`0` when `lo > hi`). -/
@[inline] def intervalSize (lo hi : Int) : Nat :=
  if lo ≤ hi then (hi - lo + 1).toNat else 0

/-- Whether a `TlaValue` represents a set. -/
@[inline] def isSet : TlaValue → Bool
  | .set _ | .interval _ _ | .lazySet _ => true
  | _ => false

/-- Whether a `TlaValue` represents a function (including tuples and records). -/
@[inline] def isFunction : TlaValue → Bool
  | .tuple _ | .record _ | .fn _ => true
  | _ => false

/-- Whether a `TlaValue` is a scalar (`bool`, `int`, `str`, `modelVal`). -/
@[inline] def isScalar : TlaValue → Bool
  | .bool _ | .int _ | .str _ | .modelVal _ => true
  | _ => false

/-- Equivalence-class rank tag for total ordering `cmp`:
    - 0: `modelVal` (TLC orders model values before all other values)
    - 1: `bool`
    - 2: `int`
    - 3: `str`
    - 4: finite materialized sets (`set`, `interval`, `lazySet .boolean`)
    - 5: materialized functions (`tuple`, `record`, `fn`)
    - 6: other `lazySet`
    - 7: `opVal`
-/
@[inline] def kindTag : TlaValue → UInt8
  | .modelVal _ => 0
  | .bool _ => 1
  | .int _ => 2
  | .str _ => 3
  | .set _ => 4
  | .interval _ _ => 4
  | .lazySet .boolean => 4
  | .tuple _ => 5
  | .record _ => 5
  | .fn _ => 5
  | .lazySet _ => 6
  | .opVal _ _ _ => 7

/-- Sub-tag for non-boolean `LazySet` values. -/
@[inline] def lazySetTag : LazySet → UInt8
  | .nat => 0
  | .int => 1
  | .string => 2
  | .boolean => 3
  | .any => 4
  | .subset _ => 5
  | .funcSet _ _ => 6
  | .recSet _ => 7
  | .product _ => 8
  | .seqSet _ => 9
  | .union _ => 10
  | .setOp _ _ _ => 11

@[inline] def setOpTag : SetOpKind → UInt8
  | .union => 0
  | .inter => 1
  | .diff => 2

/-- Non-recursive comparison of a `Bool` on the left against any `TlaValue`. -/
@[inline] def cmpBoolLeft (b : Bool) (v : TlaValue) : Ordering :=
  match v with
  | .bool b2 => compare b b2
  | _ => compare (1 : UInt8) (kindTag v)

/-- Non-recursive comparison of an `Int` on the left against any `TlaValue`. -/
@[inline] def cmpIntLeft (n : Int) (v : TlaValue) : Ordering :=
  match v with
  | .int n2 => compare n n2
  | _ => compare (2 : UInt8) (kindTag v)

/-- Non-recursive comparison of a `String` on the left against any `TlaValue`. -/
@[inline] def cmpStrLeft (s : String) (v : TlaValue) : Ordering :=
  match v with
  | .str s2 => compare s s2
  | _ => compare (3 : UInt8) (kindTag v)

/-- Compare `interval lo hi` (with `len = intervalSize lo hi`) against a sorted set array
    of the SAME length, without allocating. -/
def cmpIntervalVsArray (lo : Int) (elems : Array TlaValue) : Ordering :=
  let rec go (i : Nat) : Ordering :=
    if h : i < elems.size then
      match cmpIntLeft (lo + Int.ofNat i) elems[i] with
      | .eq => go (i + 1)
      | ord => ord
    else
      .eq
  termination_by elems.size - i
  go 0

/-- Compare `lazySet .boolean` (`#[.bool false, .bool true]`) against a 2-element array. -/
def cmpBooleanVsArray (elems : Array TlaValue) : Ordering :=
  if h : 1 < elems.size then
    match cmpBoolLeft false elems[0] with
    | .eq => cmpBoolLeft true elems[1]
    | ord => ord
  else
    compare (2 : Nat) elems.size

/-- Compare `1..n` tuple domain keys against `entries` domain keys of the SAME length. -/
def cmpTupleKeysVsFn (entries : Array (TlaValue × TlaValue)) : Ordering :=
  let rec go (i : Nat) : Ordering :=
    if h : i < entries.size then
      match cmpIntLeft (Int.ofNat (i + 1)) entries[i].1 with
      | .eq => go (i + 1)
      | ord => ord
    else
      .eq
  termination_by entries.size - i
  go 0

/-- Compare record string domain keys against `entries` domain keys of the SAME length. -/
def cmpRecordKeysVsFn (fields : Array (String × TlaValue)) (entries : Array (TlaValue × TlaValue)) : Ordering :=
  let rec go (i : Nat) : Ordering :=
    if h : i < min fields.size entries.size then
      have h1 : i < fields.size := Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
      have h2 : i < entries.size := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
      match cmpStrLeft fields[i].1 entries[i].1 with
      | .eq => go (i + 1)
      | ord => ord
    else
      compare fields.size entries.size
  termination_by min fields.size entries.size - i
  go 0

/-- Compare two record string key arrays of the same length. -/
def cmpRecordKeys (a b : Array (String × TlaValue)) : Ordering :=
  let rec go (i : Nat) : Ordering :=
    if h : i < min a.size b.size then
      have h1 : i < a.size := Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
      have h2 : i < b.size := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
      match compare a[i].1 b[i].1 with
      | .eq => go (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by min a.size b.size - i
  go 0

private theorem array_get_sizeOf_lt {α : Type} [SizeOf α] (a : Array α) (i : Nat) (h : i < a.size) :
    sizeOf a[i] < sizeOf a := by
  have hmem : a[i] ∈ a.toList := by
    rw [Array.mem_toList_iff]
    exact Array.getElem_mem h
  have h1 : sizeOf a[i] < sizeOf a.toList := List.sizeOf_lt_of_mem hmem
  cases a with
  | mk l =>
    dsimp only at h1
    simp only [Array.mk.sizeOf_spec]
    omega

private theorem pair_fst_sizeOf_lt {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.1 < sizeOf p := by
  cases p
  simp only [Prod.mk.sizeOf_spec]
  omega

private theorem pair_snd_sizeOf_lt {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.2 < sizeOf p := by
  cases p
  simp only [Prod.mk.sizeOf_spec]
  omega

mutual
  /-- Total, kernel-checkable, TLC-compatible ordering on `TlaValue`.
      Functions (`tuple`, `record`, `fn`) share an equivalence class and compare by
      `(domainSize, domainKeys, rangeValues)`.
      Materialized finite sets (`set`, `interval`, `lazySet .boolean`) share an equivalence
      class and compare by `(cardinality, sortedElements)`. -/
  def cmp (a b : TlaValue) : Ordering :=
    let ta := kindTag a
    let tb := kindTag b
    if ta != tb then
      compare ta tb
    else
      match a, b with
      | .modelVal n1, .modelVal n2 => compare n1 n2
      | .bool x, .bool y => compare x y
      | .int x, .int y => compare x y
      | .str x, .str y => compare x y
      -- Tag 4: finite materialized sets
      | .set e1, .set e2 =>
        match compare e1.size e2.size with
        | .eq => cmpArray e1 e2 0
        | ord => ord
      | .interval lo1 hi1, .interval lo2 hi2 =>
        let s1 := intervalSize lo1 hi1
        let s2 := intervalSize lo2 hi2
        match compare s1 s2 with
        | .eq => if s1 == 0 then .eq else compare lo1 lo2
        | ord => ord
      | .interval lo hi, .set e =>
        match compare (intervalSize lo hi) e.size with
        | .eq => cmpIntervalVsArray lo e
        | ord => ord
      | .set e, .interval lo hi =>
        match compare e.size (intervalSize lo hi) with
        | .eq => (cmpIntervalVsArray lo e).swap
        | ord => ord
      | .lazySet .boolean, .lazySet .boolean => .eq
      | .lazySet .boolean, .set e =>
        match compare (2 : Nat) e.size with
        | .eq => cmpBooleanVsArray e
        | ord => ord
      | .set e, .lazySet .boolean =>
        match compare e.size (2 : Nat) with
        | .eq => (cmpBooleanVsArray e).swap
        | ord => ord
      | .lazySet .boolean, .interval lo hi =>
        -- bool tag (1) < int tag (2) when sizes are equal (both 2)
        match compare (2 : Nat) (intervalSize lo hi) with
        | .eq => .lt
        | ord => ord
      | .interval lo hi, .lazySet .boolean =>
        match compare (intervalSize lo hi) (2 : Nat) with
        | .eq => .gt
        | ord => ord
      -- Tag 5: functions (tuple, record, fn)
      | .tuple e1, .tuple e2 =>
        match compare e1.size e2.size with
        | .eq => cmpArray e1 e2 0
        | ord => ord
      | .record f1, .record f2 =>
        match compare f1.size f2.size with
        | .eq =>
          match cmpRecordKeys f1 f2 with
          | .eq => cmpRecordVals f1 f2 0
          | ord => ord
        | ord => ord
      | .fn p1, .fn p2 =>
        match compare p1.size p2.size with
        | .eq =>
          match cmpFnKeys p1 p2 0 with
          | .eq => cmpFnVals p1 p2 0
          | ord => ord
        | ord => ord
      | .tuple e, .record f =>
        match compare e.size f.size with
        | .eq => if e.size == 0 then .eq else .lt -- int tag (2) < str tag (3)
        | ord => ord
      | .record f, .tuple e =>
        match compare f.size e.size with
        | .eq => if f.size == 0 then .eq else .gt -- str tag (3) > int tag (2)
        | ord => ord
      | .tuple e, .fn p =>
        match compare e.size p.size with
        | .eq =>
          match cmpTupleKeysVsFn p with
          | .eq => cmpTupleValsVsFn e p 0
          | ord => ord
        | ord => ord
      | .fn p, .tuple e =>
        match compare p.size e.size with
        | .eq =>
          match cmpTupleKeysVsFn p with
          | .eq => (cmpTupleValsVsFn e p 0).swap
          | ord => ord.swap
        | ord => ord
      | .record f, .fn p =>
        match compare f.size p.size with
        | .eq =>
          match cmpRecordKeysVsFn f p with
          | .eq => cmpRecordValsVsFn f p 0
          | ord => ord
        | ord => ord
      | .fn p, .record f =>
        match compare p.size f.size with
        | .eq =>
          match cmpRecordKeysVsFn f p with
          | .eq => (cmpRecordValsVsFn f p 0).swap
          | ord => ord.swap
        | ord => ord
      -- Tag 6: other lazySet
      | .lazySet s1, .lazySet s2 => cmpLazySet s1 s2
      -- Tag 7: opVal
      | .opVal n1 a1 id1, .opVal n2 a2 id2 =>
        match compare n1 n2 with
        | .eq =>
          match compare a1 a2 with
          | .eq => compare id1 id2
          | ord => ord
        | ord => ord
      | _, _ => compare ta tb
  termination_by (sizeOf a + sizeOf b, 0)

  def cmpLazySet (s1 s2 : LazySet) : Ordering :=
    let t1 := lazySetTag s1
    let t2 := lazySetTag s2
    if t1 != t2 then
      compare t1 t2
    else
      match s1, s2 with
      | .nat, .nat => .eq
      | .int, .int => .eq
      | .string, .string => .eq
      | .boolean, .boolean => .eq
      | .any, .any => .eq
      | .subset b1, .subset b2 => cmp b1 b2
      | .funcSet d1 r1, .funcSet d2 r2 =>
        match cmp d1 d2 with
        | .eq => cmp r1 r2
        | ord => ord
      | .recSet f1, .recSet f2 =>
        match compare f1.size f2.size with
        | .eq =>
          match cmpRecordKeys f1 f2 with
          | .eq => cmpRecordVals f1 f2 0
          | ord => ord
        | ord => ord
      | .product p1, .product p2 =>
        match compare p1.size p2.size with
        | .eq => cmpArray p1 p2 0
        | ord => ord
      | .seqSet b1, .seqSet b2 => cmp b1 b2
      | .union b1, .union b2 => cmp b1 b2
      | .setOp op1 l1 r1, .setOp op2 l2 r2 =>
        match compare (setOpTag op1) (setOpTag op2) with
        | .eq =>
          match cmp l1 l2 with
          | .eq => cmp r1 r2
          | ord => ord
        | ord => ord
      | _, _ => compare t1 t2
  termination_by (sizeOf s1 + sizeOf s2, 0)

  def cmpArray (a b : Array TlaValue) (i : Nat) : Ordering :=
    if h : i < a.size ∧ i < b.size then
      have _ : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h.1
      have _ : sizeOf b[i] < sizeOf b := array_get_sizeOf_lt b i h.2
      match cmp a[i] b[i] with
      | .eq => cmpArray a b (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by (sizeOf a + sizeOf b, a.size - i)

  def cmpRecordVals (a b : Array (String × TlaValue)) (i : Nat) : Ordering :=
    if h : i < a.size ∧ i < b.size then
      have hlt1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h.1
      have hlt2 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt a[i]
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans hlt2 hlt1
      have hlt3 : sizeOf b[i] < sizeOf b := array_get_sizeOf_lt b i h.2
      have hlt4 : sizeOf b[i].2 < sizeOf b[i] := pair_snd_sizeOf_lt b[i]
      have _ : sizeOf b[i].2 < sizeOf b := Nat.lt_trans hlt4 hlt3
      match cmp a[i].2 b[i].2 with
      | .eq => cmpRecordVals a b (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by (sizeOf a + sizeOf b, a.size - i)

  def cmpFnKeys (a b : Array (TlaValue × TlaValue)) (i : Nat) : Ordering :=
    if h : i < a.size ∧ i < b.size then
      have hlt1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h.1
      have hlt2 : sizeOf a[i].1 < sizeOf a[i] := pair_fst_sizeOf_lt a[i]
      have _ : sizeOf a[i].1 < sizeOf a := Nat.lt_trans hlt2 hlt1
      have hlt3 : sizeOf b[i] < sizeOf b := array_get_sizeOf_lt b i h.2
      have hlt4 : sizeOf b[i].1 < sizeOf b[i] := pair_fst_sizeOf_lt b[i]
      have _ : sizeOf b[i].1 < sizeOf b := Nat.lt_trans hlt4 hlt3
      match cmp a[i].1 b[i].1 with
      | .eq => cmpFnKeys a b (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by (sizeOf a + sizeOf b, a.size - i)

  def cmpFnVals (a b : Array (TlaValue × TlaValue)) (i : Nat) : Ordering :=
    if h : i < a.size ∧ i < b.size then
      have hlt1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h.1
      have hlt2 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt a[i]
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans hlt2 hlt1
      have hlt3 : sizeOf b[i] < sizeOf b := array_get_sizeOf_lt b i h.2
      have hlt4 : sizeOf b[i].2 < sizeOf b[i] := pair_snd_sizeOf_lt b[i]
      have _ : sizeOf b[i].2 < sizeOf b := Nat.lt_trans hlt4 hlt3
      match cmp a[i].2 b[i].2 with
      | .eq => cmpFnVals a b (i + 1)
      | ord => ord
    else
      compare a.size b.size
  termination_by (sizeOf a + sizeOf b, a.size - i)

  def cmpTupleValsVsFn (e : Array TlaValue) (p : Array (TlaValue × TlaValue)) (i : Nat) : Ordering :=
    if h : i < e.size ∧ i < p.size then
      have _ : sizeOf e[i] < sizeOf e := array_get_sizeOf_lt e i h.1
      have hlt3 : sizeOf p[i] < sizeOf p := array_get_sizeOf_lt p i h.2
      have hlt4 : sizeOf p[i].2 < sizeOf p[i] := pair_snd_sizeOf_lt p[i]
      have _ : sizeOf p[i].2 < sizeOf p := Nat.lt_trans hlt4 hlt3
      match cmp e[i] p[i].2 with
      | .eq => cmpTupleValsVsFn e p (i + 1)
      | ord => ord
    else
      compare e.size p.size
  termination_by (sizeOf e + sizeOf p, e.size - i)

  def cmpRecordValsVsFn (f : Array (String × TlaValue)) (p : Array (TlaValue × TlaValue)) (i : Nat) : Ordering :=
    if h : i < f.size ∧ i < p.size then
      have hlt1 : sizeOf f[i] < sizeOf f := array_get_sizeOf_lt f i h.1
      have hlt2 : sizeOf f[i].2 < sizeOf f[i] := pair_snd_sizeOf_lt f[i]
      have _ : sizeOf f[i].2 < sizeOf f := Nat.lt_trans hlt2 hlt1
      have hlt3 : sizeOf p[i] < sizeOf p := array_get_sizeOf_lt p i h.2
      have hlt4 : sizeOf p[i].2 < sizeOf p[i] := pair_snd_sizeOf_lt p[i]
      have _ : sizeOf p[i].2 < sizeOf p := Nat.lt_trans hlt4 hlt3
      match cmp f[i].2 p[i].2 with
      | .eq => cmpRecordValsVsFn f p (i + 1)
      | ord => ord
    else
      compare f.size p.size
  termination_by (sizeOf f + sizeOf p, f.size - i)
end

instance : Ord TlaValue where
  compare := TlaValue.cmp

instance : BEq TlaValue where
  beq a b := TlaValue.cmp a b == .eq

instance : Ord LazySet where
  compare := TlaValue.cmpLazySet

instance : BEq LazySet where
  beq a b := TlaValue.cmpLazySet a b == .eq

/-! ### Fast 64-bit SplitMix64 / FNV-1a Hashing (Consistent Across Equivalent Representations) -/

@[inline] def fnv1aOffset : UInt64 := 0xcbf29ce484222325
@[inline] def fnv1aPrime  : UInt64 := 0x00000100000001b3

@[inline] def splitMix64 (x : UInt64) : UInt64 :=
  let z := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

@[inline] def hashCombine (h x : UInt64) : UInt64 :=
  (h ^^^ x) * fnv1aPrime

@[inline] def intToUInt64 (n : Int) : UInt64 :=
  if n ≥ 0 then n.toNat.toUInt64
  else (0 : UInt64) - (-n).toNat.toUInt64

@[inline] def hashBool (b : Bool) : UInt64 :=
  splitMix64 (hashCombine (hashCombine fnv1aOffset 1) (if b then 1 else 0))

@[inline] def hashInt (n : Int) : UInt64 :=
  splitMix64 (hashCombine (hashCombine fnv1aOffset 2) (intToUInt64 n))

def hashStr (s : String) : UInt64 :=
  let bytes := s.toUTF8
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < bytes.size then
      go (i + 1) (hashCombine acc (bytes.get i h).toUInt64)
    else
      splitMix64 acc
  termination_by bytes.size - i
  go 0 (hashCombine fnv1aOffset 3)

def hashModelVal (name : String) : UInt64 :=
  let bytes := name.toUTF8
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < bytes.size then
      go (i + 1) (hashCombine acc (bytes.get i h).toUInt64)
    else
      splitMix64 acc
  termination_by bytes.size - i
  go 0 (hashCombine fnv1aOffset 4)

/-- Maximum interval size hashed element-by-element to guarantee hash parity with `.set`. -/
def maxElemHashInterval : Nat := 100000

mutual
  /-- Fast 64-bit value hash preserving semantic equivalence:
      - `hashValue (tuple #[v1, v2]) == hashValue (fn #[(int 1, v1), (int 2, v2)])`
      - `hashValue (record #[("a", v)]) == hashValue (fn #[(str "a", v)])`
      - `hashValue (interval lo hi) == hashValue (set #[int lo, ..., int hi])` (for intervals ≤ `maxElemHashInterval`)
      - `hashValue (lazySet .boolean) == hashValue (set #[bool false, bool true])` -/
  def hashValue (v : TlaValue) : UInt64 :=
    match v with
    | .bool b => hashBool b
    | .int n => hashInt n
    | .str s => hashStr s
    | .modelVal name => hashModelVal name
    | .set elems =>
      let h0 := hashCombine (hashCombine fnv1aOffset 5) elems.size.toUInt64
      splitMix64 (hashValueArray elems 0 h0)
    | .interval lo hi =>
      let sz := intervalSize lo hi
      if sz ≤ maxElemHashInterval then
        let h0 := hashCombine (hashCombine fnv1aOffset 5) sz.toUInt64
        let rec go (i : Nat) (acc : UInt64) : UInt64 :=
          if i < sz then
            go (i + 1) (hashCombine acc (hashInt (lo + Int.ofNat i)))
          else
            splitMix64 acc
        termination_by sz - i
        go 0 h0
      else
        let h0 := hashCombine (hashCombine fnv1aOffset 9) (intToUInt64 lo)
        splitMix64 (hashCombine h0 (intToUInt64 hi))
    | .lazySet .boolean =>
      let h0 := hashCombine (hashCombine fnv1aOffset 5) 2
      let h1 := hashCombine h0 (hashBool false)
      let h2 := hashCombine h1 (hashBool true)
      splitMix64 h2
    | .tuple elems =>
      let h0 := hashCombine (hashCombine fnv1aOffset 6) elems.size.toUInt64
      splitMix64 (hashTupleArray elems 0 h0)
    | .record fields =>
      let h0 := hashCombine (hashCombine fnv1aOffset 6) fields.size.toUInt64
      splitMix64 (hashRecordArray fields 0 h0)
    | .fn entries =>
      let h0 := hashCombine (hashCombine fnv1aOffset 6) entries.size.toUInt64
      splitMix64 (hashFnArray entries 0 h0)
    | .lazySet s => hashLazySet s
    | .opVal name arity id =>
      let h0 := hashCombine (hashCombine fnv1aOffset 8) (hashStr name)
      let h1 := hashCombine h0 arity.toUInt64
      splitMix64 (hashCombine h1 id.toUInt64)
  termination_by (sizeOf v, 0)

  def hashLazySet (s : LazySet) : UInt64 :=
    let h0 := hashCombine (hashCombine fnv1aOffset 7) (lazySetTag s).toUInt64
    match s with
    | .nat | .int | .string | .boolean | .any => splitMix64 h0
    | .subset b => splitMix64 (hashCombine h0 (hashValue b))
    | .funcSet d r => splitMix64 (hashCombine (hashCombine h0 (hashValue d)) (hashValue r))
    | .recSet fs => splitMix64 (hashRecordArray fs 0 (hashCombine h0 fs.size.toUInt64))
    | .product fs => splitMix64 (hashValueArray fs 0 (hashCombine h0 fs.size.toUInt64))
    | .seqSet b => splitMix64 (hashCombine h0 (hashValue b))
    | .union b => splitMix64 (hashCombine h0 (hashValue b))
    | .setOp op l r =>
      let h1 := hashCombine h0 (setOpTag op).toUInt64
      splitMix64 (hashCombine (hashCombine h1 (hashValue l)) (hashValue r))
  termination_by (sizeOf s, 0)

  def hashValueArray (a : Array TlaValue) (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then
      have _ : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h
      hashValueArray a (i + 1) (hashCombine acc (hashValue a[i]))
    else
      acc
  termination_by (sizeOf a, a.size - i)

  def hashTupleArray (a : Array TlaValue) (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then
      have _ : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h
      let acc := hashCombine acc (hashInt (Int.ofNat (i + 1)))
      let acc := hashCombine acc (hashValue a[i])
      hashTupleArray a (i + 1) acc
    else
      acc
  termination_by (sizeOf a, a.size - i)

  def hashRecordArray (a : Array (String × TlaValue)) (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then
      have h1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h
      have h2 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt a[i]
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans h2 h1
      let acc := hashCombine acc (hashStr a[i].1)
      let acc := hashCombine acc (hashValue a[i].2)
      hashRecordArray a (i + 1) acc
    else
      acc
  termination_by (sizeOf a, a.size - i)

  def hashFnArray (a : Array (TlaValue × TlaValue)) (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < a.size then
      have h1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt a i h
      have h2 : sizeOf a[i].1 < sizeOf a[i] := pair_fst_sizeOf_lt a[i]
      have h3 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt a[i]
      have _ : sizeOf a[i].1 < sizeOf a := Nat.lt_trans h2 h1
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans h3 h1
      let acc := hashCombine acc (hashValue a[i].1)
      let acc := hashCombine acc (hashValue a[i].2)
      hashFnArray a (i + 1) acc
    else
      acc
  termination_by (sizeOf a, a.size - i)
end

instance : Hashable TlaValue where
  hash := hashValue

/-! ### Canonical Constructors & Sorted Array Helpers (Total, Kernel-Checkable) -/

/-- Binary search lower bound: smallest index `i ≤ arr.size` with `cmp arr[i] v ≠ .lt`. -/
def lowerBound (arr : Array TlaValue) (v : TlaValue) : Nat :=
  let rec go (lo hi : Nat) : Nat :=
    if h : lo < hi then
      let mid := lo + (hi - lo) / 2
      if hmid : mid < arr.size then
        match cmp arr[mid] v with
        | .lt => go (mid + 1) hi
        | _ => go lo mid
      else
        lo
    else
      lo
  termination_by hi - lo
  go 0 arr.size

/-- Binary search in a strictly sorted `Array TlaValue`. -/
def findSortedIdx (arr : Array TlaValue) (v : TlaValue) : Option Nat :=
  let idx := lowerBound arr v
  if h : idx < arr.size then
    if cmp arr[idx] v == .eq then some idx else none
  else
    none

/-- Fast membership check in a canonical sorted `Array TlaValue`. -/
@[inline] def setMem (v : TlaValue) (elems : Array TlaValue) : Bool :=
  (findSortedIdx elems v).isSome

/-- Insert `v` into a sorted, deduplicated `Array TlaValue`, preserving strict sorted order. -/
def insertSorted (arr : Array TlaValue) (v : TlaValue) : Array TlaValue :=
  let idx := lowerBound arr v
  if h : idx < arr.size then
    if cmp arr[idx] v == .eq then
      arr
    else
      arr.insertIdxIfInBounds idx v
  else
    arr.push v

/-- Deduplicate adjacent equal elements in a sorted `Array TlaValue`. -/
def dedupSorted (arr : Array TlaValue) : Array TlaValue :=
  if h0 : arr.size ≤ 1 then
    arr
  else
    let rec go (i : Nat) (acc : Array TlaValue) (prev : TlaValue) : Array TlaValue :=
      if h : i < arr.size then
        let cur := arr[i]
        if cmp prev cur == .eq then
          go (i + 1) acc prev
        else
          go (i + 1) (acc.push cur) cur
      else
        acc
    termination_by arr.size - i
    have hlt : 0 < arr.size := by omega
    let first := arr[0]
    go 1 (Array.mkEmpty arr.size |>.push first) first

/-- Canonical set constructor: sorts by `TlaValue.cmp` and deduplicates. -/
def mkSet (elems : Array TlaValue) : TlaValue :=
  if elems.size ≤ 1 then
    .set elems
  else
    let sorted := elems.qsort (fun a b => cmp a b == .lt)
    .set (dedupSorted sorted)

/-- Canonical tuple/sequence constructor. -/
@[inline] def mkTuple (elems : Array TlaValue) : TlaValue :=
  .tuple elems

/-- Deduplicate sorted record fields (keeping last occurrence on duplicate keys). -/
def dedupSortedRecord (arr : Array (String × TlaValue)) : Array (String × TlaValue) :=
  if arr.size ≤ 1 then
    arr
  else
    let rec go (i : Nat) (acc : Array (String × TlaValue)) : Array (String × TlaValue) :=
      if h : i < arr.size then
        let cur := arr[i]
        if hne : acc.size > 0 then
          if acc[acc.size - 1].1 == cur.1 then
            go (i + 1) (acc.set (acc.size - 1) cur)
          else
            go (i + 1) (acc.push cur)
        else
          go (i + 1) (acc.push cur)
      else
        acc
    termination_by arr.size - i
    go 0 (Array.mkEmpty arr.size)

/-- Canonical record constructor: sorts fields strictly by key name. -/
def mkRecord (fields : Array (String × TlaValue)) : TlaValue :=
  if fields.size ≤ 1 then
    .record fields
  else
    let sorted := fields.qsort (fun a b => a.1 < b.1)
    .record (dedupSortedRecord sorted)

/-- Deduplicate sorted function entries (keeping last occurrence on duplicate keys). -/
def dedupSortedFn (arr : Array (TlaValue × TlaValue)) : Array (TlaValue × TlaValue) :=
  if arr.size ≤ 1 then
    arr
  else
    let rec go (i : Nat) (acc : Array (TlaValue × TlaValue)) : Array (TlaValue × TlaValue) :=
      if h : i < arr.size then
        let cur := arr[i]
        if hne : acc.size > 0 then
          if cmp acc[acc.size - 1].1 cur.1 == .eq then
            go (i + 1) (acc.set (acc.size - 1) cur)
          else
            go (i + 1) (acc.push cur)
        else
          go (i + 1) (acc.push cur)
      else
        acc
    termination_by arr.size - i
    go 0 (Array.mkEmpty arr.size)

/-- Canonical function constructor: sorts entries strictly by domain key (`TlaValue.cmp`). -/
def mkFn (entries : Array (TlaValue × TlaValue)) : TlaValue :=
  if entries.size ≤ 1 then
    .fn entries
  else
    let sorted := entries.qsort (fun a b => cmp a.1 b.1 == .lt)
    .fn (dedupSortedFn sorted)

/-- Canonical interval constructor. -/
@[inline] def mkInterval (lo hi : Int) : TlaValue :=
  .interval lo hi

/-! ### Printing & Formatting Helpers -/

/-- Whether a string is a valid TLA+ record field identifier (matches TLC `isFieldName`). -/
def isFieldName (s : String) : Bool :=
  let bytes := s.toUTF8
  if bytes.size == 0 then
    false
  else
    let rec go (i : Nat) (hasLetter : Bool) : Bool :=
      if h : i < bytes.size then
        let c := bytes.get i h
        let isAlpha := (c ≥ 65 && c ≤ 90) || (c ≥ 97 && c ≤ 122)
        let isDigit := c ≥ 48 && c ≤ 57
        let isUnder := c == 95
        if isAlpha then go (i + 1) true
        else if isDigit || isUnder then go (i + 1) hasLetter
        else false
      else
        hasLetter
    termination_by bytes.size - i
    go 0 false

/-- Check whether sorted `fn` entries have domain `1..n`. -/
def isTupleDomain (entries : Array (TlaValue × TlaValue)) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      match entries[i].1 with
      | .int k => if k == Int.ofNat (i + 1) then go (i + 1) else false
      | _ => false
    else
      true
  termination_by entries.size - i
  go 0

/-- Check whether sorted `fn` entries all have valid record field string keys. -/
def isRecordDomain (entries : Array (TlaValue × TlaValue)) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      match entries[i].1 with
      | .str s => if isFieldName s then go (i + 1) else false
      | _ => false
    else
      true
  termination_by entries.size - i
  go 0

/-- Check whether sorted `fn` entries all have `String` keys (any strings, for TLA+ record membership). -/
def isAllStringDomain (entries : Array (TlaValue × TlaValue)) : Bool :=
  let rec go (i : Nat) : Bool :=
    if h : i < entries.size then
      match entries[i].1 with
      | .str _ => go (i + 1)
      | _ => false
    else
      true
  termination_by entries.size - i
  go 0

/-- Escape a string literal in TLC TLA+ syntax. -/
def escapeTlaString (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | '\r' => acc ++ "\\r"
    | '\x0c' => acc ++ "\\f"
    | _ => acc.push c

/-- Escape a string literal for JSON output. -/
def escapeJsonString (s : String) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  s.foldl (init := "") fun acc c =>
    match c with
    | '"'  => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\x08' => acc ++ "\\b"
    | '\x0c' => acc ++ "\\f"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      let code := c.toNat
      if code < 0x20 then
        acc ++ "\\u00" |>.push (hexDigit (code / 16)) |>.push (hexDigit (code % 16))
      else
        acc.push c

/-- Wrap a string in JSON double quotes. -/
@[inline] def quoteJson (s : String) : String :=
  "\"" ++ escapeJsonString s ++ "\""

/-- Format a `TlaValue` using TLC-exact syntax (pure, non-expanding on infinite/lazy sets). -/
partial def formatValue (v : TlaValue) : String :=
  match v with
  | .bool true => "TRUE"
  | .bool false => "FALSE"
  | .int n => toString n
  | .str s => "\"" ++ escapeTlaString s ++ "\""
  | .modelVal name => name
  | .set elems =>
    "{" ++ String.intercalate ", " (elems.toList.map formatValue) ++ "}"
  | .interval lo hi =>
    if lo ≤ hi then s!"{lo}..{hi}" else "{}"
  | .tuple elems =>
    "<<" ++ String.intercalate ", " (elems.toList.map formatValue) ++ ">>"
  | .record fields =>
    if fields.isEmpty then "[]"
    else
      "[" ++ String.intercalate ", " (fields.toList.map fun (k, val) => s!"{k} |-> {formatValue val}") ++ "]"
  | .fn entries =>
    if entries.isEmpty then
      "<<>>"
    else if isTupleDomain entries then
      "<<" ++ String.intercalate ", " (entries.toList.map fun (_, val) => formatValue val) ++ ">>"
    else if isRecordDomain entries then
      "[" ++ String.intercalate ", " (entries.toList.map fun (k, val) =>
        match k with
        | .str s => s!"{s} |-> {formatValue val}"
        | _ => s!"{formatValue k} |-> {formatValue val}") ++ "]"
    else
      "(" ++ String.intercalate " @@ " (entries.toList.map fun (k, val) =>
        s!"{formatValue k} :> {formatValue val}") ++ ")"
  | .lazySet s => formatLazySet s
  | .opVal name _ _ => s!"<Operator {name}>"
where
  formatLazySet (s : LazySet) : String :=
    match s with
    | .nat => "Nat"
    | .int => "Int"
    | .string => "STRING"
    | .boolean => "{FALSE, TRUE}"
    | .any => "ANY"
    | .subset b => s!"SUBSET ({formatValue b})"
    | .funcSet d r => s!"[{formatValue d} -> {formatValue r}]"
    | .recSet fs =>
      "[" ++ String.intercalate ", " (fs.toList.map fun (k, sv) => s!"{k} : {formatValue sv}") ++ "]"
    | .product fs =>
      String.intercalate " \\X " (fs.toList.map formatValue)
    | .seqSet b => s!"Seq({formatValue b})"
    | .union b => s!"UNION ({formatValue b})"
    | .setOp op l r =>
      let sym := match op with
        | .union => "\\cup"
        | .inter => "\\cap"
        | .diff => "\\"
      s!"({formatValue l} {sym} {formatValue r})"

instance : ToString TlaValue where
  toString := formatValue

instance : Repr TlaValue where
  reprPrec v _ := Std.Format.text (formatValue v)

/-! ### Value Extraction & Function Operations -/

@[inline] def asBool (v : TlaValue) : EvalM Bool :=
  match v with
  | .bool b => .ok b
  | _ => evalErr s!"Expected a boolean, got {formatValue v}" .typeError

@[inline] def asInt (v : TlaValue) : EvalM Int :=
  match v with
  | .int n => .ok n
  | _ => evalErr s!"Expected an integer, got {formatValue v}" .typeError

@[inline] def asStr (v : TlaValue) : EvalM String :=
  match v with
  | .str s => .ok s
  | _ => evalErr s!"Expected a string, got {formatValue v}" .typeError

/-- View any function value (`tuple`, `record`, `fn`) as sorted `(key, value)` entries. -/
def toFnEntries (v : TlaValue) : EvalM (Array (TlaValue × TlaValue)) :=
  match v with
  | .fn entries => .ok entries
  | .tuple elems =>
    let rec go (i : Nat) (acc : Array (TlaValue × TlaValue)) : Array (TlaValue × TlaValue) :=
      if h : i < elems.size then
        go (i + 1) (acc.push (.int (Int.ofNat (i + 1)), elems[i]))
      else
        acc
    termination_by elems.size - i
    .ok (go 0 (Array.mkEmpty elems.size))
  | .record fields =>
    .ok (fields.map fun (k, val) => (.str k, val))
  | _ => evalErr s!"Attempted to treat non-function {formatValue v} as a function" .typeError

/-- Extract sequence elements (`1..n` domain) from a tuple or function. -/
def asSequence (v : TlaValue) : EvalM (Array TlaValue) :=
  match v with
  | .tuple elems => .ok elems
  | .record fields =>
    if fields.isEmpty then .ok #[]
    else evalErr s!"Expected a sequence, got record {formatValue v}" .typeError
  | .fn entries =>
    if isTupleDomain entries then
      .ok (entries.map Prod.snd)
    else
      evalErr s!"Expected a sequence (domain 1..n), got {formatValue v}" .typeError
  | _ => evalErr s!"Expected a sequence, got {formatValue v}" .typeError

/-- Binary search for a string key in a sorted record field array. -/
def findRecordFieldIdx (fields : Array (String × TlaValue)) (key : String) : Option Nat :=
  let rec go (lo hi : Nat) : Option Nat :=
    if h : lo < hi then
      let mid := lo + (hi - lo) / 2
      if hmid : mid < fields.size then
        match compare fields[mid].1 key with
        | .eq => some mid
        | .lt => go (mid + 1) hi
        | .gt => go lo mid
      else
        none
    else
      none
  termination_by hi - lo
  go 0 fields.size

/-- Binary search for a key in a sorted function entries array. -/
def findFnKeyIdx (entries : Array (TlaValue × TlaValue)) (key : TlaValue) : Option Nat :=
  let rec go (lo hi : Nat) : Option Nat :=
    if h : lo < hi then
      let mid := lo + (hi - lo) / 2
      if hmid : mid < entries.size then
        match cmp entries[mid].1 key with
        | .eq => some mid
        | .lt => go (mid + 1) hi
        | .gt => go lo mid
      else
        none
    else
      none
  termination_by hi - lo
  go 0 entries.size

/-- `DOMAIN f`: returns the domain set of a function, tuple, or record. -/
def domain (v : TlaValue) : EvalM TlaValue :=
  match v with
  | .tuple elems => .ok (.interval 1 (Int.ofNat elems.size))
  | .record fields => .ok (.set (fields.map fun (k, _) => .str k))
  | .fn entries => .ok (.set (entries.map Prod.fst))
  | _ => evalErr s!"Attempted to apply DOMAIN to non-function {formatValue v}" .typeError

/-- Function application `f[arg]`. -/
def apply (fnVal arg : TlaValue) : EvalM TlaValue :=
  match fnVal with
  | .tuple elems =>
    match arg with
    | .int idx =>
      if idx ≥ 1 && idx ≤ Int.ofNat elems.size then
        let i := (idx - 1).toNat
        if h : i < elems.size then .ok elems[i]
        else evalErr s!"Index {idx} out of bounds for tuple {formatValue fnVal}" .domainError
      else
        evalErr s!"Attempted to apply tuple {formatValue fnVal} to out-of-domain argument {formatValue arg}" .domainError
    | _ =>
      evalErr s!"Attempted to apply tuple {formatValue fnVal} to non-integer argument {formatValue arg}" .domainError
  | .record fields =>
    match arg with
    | .str key =>
      match findRecordFieldIdx fields key with
      | some idx =>
        if h : idx < fields.size then .ok fields[idx].2
        else evalErr s!"Field \"{key}\" not in record {formatValue fnVal}" .domainError
      | none =>
        evalErr s!"Attempted to apply record {formatValue fnVal} to missing field \"{key}\"" .domainError
    | _ =>
      evalErr s!"Attempted to apply record {formatValue fnVal} to non-string argument {formatValue arg}" .domainError
  | .fn entries =>
    match findFnKeyIdx entries arg with
    | some idx =>
      if h : idx < entries.size then .ok entries[idx].2
      else evalErr s!"Argument {formatValue arg} not in domain of {formatValue fnVal}" .domainError
    | none =>
      evalErr s!"Attempted to apply function {formatValue fnVal} to out-of-domain argument {formatValue arg}" .domainError
  | _ =>
    evalErr s!"Attempted to apply {formatValue fnVal}, which is not a function" .typeError

/-- Fast field access `r.field`. -/
@[inline] def applyField (fnVal : TlaValue) (field : String) : EvalM TlaValue :=
  match fnVal with
  | .record fields =>
    match findRecordFieldIdx fields field with
    | some idx =>
      if h : idx < fields.size then .ok fields[idx].2
      else evalErr s!"Field \"{field}\" not in record {formatValue fnVal}" .domainError
    | none =>
      evalErr s!"Attempted to access missing field \"{field}\" of record {formatValue fnVal}" .domainError
  | _ => apply fnVal (.str field)

/-- Single-level EXCEPT update `[f EXCEPT ![key] = newVal]`.
    Total and kernel-checkable: preserves domain keys verbatim; if `key ∉ DOMAIN f`,
    returns `f` unchanged (matching TLC semantics). -/
def exceptSingle (fnVal key newVal : TlaValue) : EvalM TlaValue :=
  match fnVal with
  | .tuple elems =>
    match key with
    | .int idx =>
      if idx ≥ 1 && idx ≤ Int.ofNat elems.size then
        let i := (idx - 1).toNat
        if h : i < elems.size then
          .ok (.tuple (elems.set i newVal))
        else
          .ok fnVal
      else
        .ok fnVal
    | _ => .ok fnVal
  | .record fields =>
    match key with
    | .str name =>
      match findRecordFieldIdx fields name with
      | some idx =>
        if h : idx < fields.size then
          .ok (.record (fields.set idx (name, newVal)))
        else
          .ok fnVal
      | none => .ok fnVal
    | _ => .ok fnVal
  | .fn entries =>
    match findFnKeyIdx entries key with
    | some idx =>
      if h : idx < entries.size then
        .ok (.fn (entries.set idx (entries[idx].1, newVal)))
      else
        .ok fnVal
    | none => .ok fnVal
  | _ =>
    evalErr s!"Attempted to apply EXCEPT to non-function {formatValue fnVal}" .typeError

/-- Multi-level EXCEPT update `[f EXCEPT ![k1][k2]... = update(@)]`.
    If any path segment is outside the domain, leaves the value unchanged (matching TLC). -/
def exceptUpdate (fnVal : TlaValue) (path : List TlaValue) (update : TlaValue → EvalM TlaValue) : EvalM TlaValue :=
  match path with
  | [] => update fnVal
  | key :: rest =>
    match fnVal with
    | .tuple elems =>
      match key with
      | .int idx =>
        if idx ≥ 1 && idx ≤ Int.ofNat elems.size then
          let i := (idx - 1).toNat
          if h : i < elems.size then do
            let updated ← exceptUpdate elems[i] rest update
            return .tuple (elems.set i updated)
          else
            return fnVal
        else
          return fnVal
      | _ => return fnVal
    | .record fields =>
      match key with
      | .str name =>
        match findRecordFieldIdx fields name with
        | some idx =>
          if h : idx < fields.size then do
            let updated ← exceptUpdate fields[idx].2 rest update
            return .record (fields.set idx (name, updated))
          else
            return fnVal
        | none => return fnVal
      | _ => return fnVal
    | .fn entries =>
      match findFnKeyIdx entries key with
      | some idx =>
        if h : idx < entries.size then do
          let updated ← exceptUpdate entries[idx].2 rest update
          return .fn (entries.set idx (entries[idx].1, updated))
        else
          return fnVal
      | none => return fnVal
    | _ =>
      evalErr s!"Attempted to apply EXCEPT to non-function {formatValue fnVal}" .typeError

/-- TLA+ `f @@ g` function merge (left `f` takes precedence over right `g`). -/
def fnOverride (f g : TlaValue) : EvalM TlaValue := do
  let fe ← toFnEntries f
  let ge ← toFnEntries g
  -- Merge two sorted arrays of `(key, val)`, preferring `fe` on equal keys.
  let mut out : Array (TlaValue × TlaValue) := Array.mkEmpty (fe.size + ge.size)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < fe.size && j < ge.size do
    let a := fe[i]!
    let b := ge[j]!
    match cmp a.1 b.1 with
    | .lt => out := out.push a; i := i + 1
    | .gt => out := out.push b; j := j + 1
    | .eq => out := out.push a; i := i + 1; j := j + 1
  while i < fe.size do
    out := out.push fe[i]!
    i := i + 1
  while j < ge.size do
    out := out.push ge[j]!
    j := j + 1
  return .fn out

/-! ### Sorted Set Operations (O(N+M) Merge) -/

/-- Merge union of two canonical sorted `Array TlaValue`. -/
def mergeUnionSorted (a b : Array TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM (Array TlaValue) := do
  let mut out : Array TlaValue := Array.mkEmpty (min (a.size + b.size) maxSetSize)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < a.size && j < b.size do
    if out.size ≥ maxSetSize then
      return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
    let x := a[i]!
    let y := b[j]!
    match cmp x y with
    | .lt => out := out.push x; i := i + 1
    | .gt => out := out.push y; j := j + 1
    | .eq => out := out.push x; i := i + 1; j := j + 1
  while i < a.size do
    if out.size ≥ maxSetSize then
      return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
    out := out.push a[i]!
    i := i + 1
  while j < b.size do
    if out.size ≥ maxSetSize then
      return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
    out := out.push b[j]!
    j := j + 1
  return out

/-- Merge intersection of two canonical sorted `Array TlaValue`. -/
def mergeInterSorted (a b : Array TlaValue) : Array TlaValue := Id.run do
  let mut out : Array TlaValue := Array.mkEmpty (min a.size b.size)
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < a.size && j < b.size do
    let x := a[i]!
    let y := b[j]!
    match cmp x y with
    | .lt => i := i + 1
    | .gt => j := j + 1
    | .eq => out := out.push x; i := i + 1; j := j + 1
  return out

/-- Merge set difference `a \ b` of two canonical sorted `Array TlaValue`. -/
def mergeDiffSorted (a b : Array TlaValue) : Array TlaValue := Id.run do
  let mut out : Array TlaValue := Array.mkEmpty a.size
  let mut i : Nat := 0
  let mut j : Nat := 0
  while i < a.size && j < b.size do
    let x := a[i]!
    let y := b[j]!
    match cmp x y with
    | .lt => out := out.push x; i := i + 1
    | .gt => j := j + 1
    | .eq => i := i + 1; j := j + 1
  while i < a.size do
    out := out.push a[i]!
    i := i + 1
  return out

/-! ### Set Enumeration, Membership, Subset, Cardinality & TLA+ Equality -/

/-- Check TLC typed model value compatibility for equality / comparison. -/
def checkModelValueCompat (a b : TlaValue) : EvalM Unit :=
  match a, b with
  | .modelVal n1, .modelVal n2 =>
    match modelValType n1, modelValType n2 with
    | some t1, some t2 =>
      if t1 == t2 then .ok ()
      else evalErr s!"Attempted to compare differently-typed model values {n1} and {n2}" .typeError
    | _, _ => .ok ()
  | .modelVal n, other =>
    match modelValType n with
    | some _ => evalErr s!"Attempted to compare typed model value {n} with non-model value {formatValue other}" .typeError
    | none => .ok ()
  | other, .modelVal n =>
    match modelValType n with
    | some _ => evalErr s!"Attempted to compare non-model value {formatValue other} with typed model value {n}" .typeError
    | none => .ok ()
  | _, _ => .ok ()

mutual
  /-- Materialize a finite set value into a strictly sorted, deduplicated `Array TlaValue`,
      enforcing `maxSetSize`. Returns an error on infinite or non-set values. -/
  partial def toSetArray (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM (Array TlaValue) := do
    match v with
    | .set elems => return elems
    | .interval lo hi =>
      let sz := intervalSize lo hi
      if sz > maxSetSize then
        evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
      else
        let mut out : Array TlaValue := Array.mkEmpty sz
        for i in [:sz] do
          out := out.push (.int (lo + Int.ofNat i))
        return out
    | .lazySet s => lazyToSetArray s maxSetSize
    | _ =>
      evalErr s!"Attempted to enumerate non-set value {formatValue v}" .typeError

  partial def lazyToSetArray (s : LazySet) (maxSetSize : Nat) : EvalM (Array TlaValue) := do
    match s with
    | .boolean => return #[.bool false, .bool true]
    | .nat => evalErr "Attempted to enumerate the infinite set Nat"
    | .int => evalErr "Attempted to enumerate the infinite set Int"
    | .string => evalErr "Attempted to enumerate the infinite set STRING"
    | .any => evalErr "Attempted to enumerate the infinite set ANY"
    | .seqSet base =>
      if ← isEmptySet base maxSetSize then
        return #[.tuple #[]]
      else
        evalErr s!"Attempted to enumerate the infinite set Seq({formatValue base})"
    | .subset base =>
      let elems ← toSetArray base maxSetSize
      let n := elems.size
      if n ≥ 31 then
        evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
      let total := 1 <<< n
      if total > maxSetSize then
        evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
      let mut subsets : Array TlaValue := Array.mkEmpty total
      for mask in [:total] do
        let mut sub : Array TlaValue := #[]
        for bit in [:n] do
          if ((mask >>> bit) &&& 1) == 1 then
            sub := sub.push elems[bit]!
        subsets := subsets.push (.set sub)
      -- Sort by canonical TLA+ set order (cardinality then lex)
      return subsets.qsort (fun a b => cmp a b == .lt)
    | .funcSet dom ran =>
      let domElems ← toSetArray dom maxSetSize
      if domElems.isEmpty then
        return #[.fn #[]]
      let ranElems ← toSetArray ran maxSetSize
      if ranElems.isEmpty then
        return #[]
      let dLen := domElems.size
      let rLen := ranElems.size
      let mut total : Nat := 1
      for _ in [:dLen] do
        total := total * rLen
        if total > maxSetSize then
          return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
      -- Generate all functions in lexicographical range order (domain is already sorted!)
      let mut out : Array TlaValue := Array.mkEmpty total
      let mut idxs : Array Nat := Array.replicate dLen 0
      for _ in [:total] do
        let mut entries : Array (TlaValue × TlaValue) := Array.mkEmpty dLen
        for k in [:dLen] do
          entries := entries.push (domElems[k]!, ranElems[idxs[k]!]!)
        out := out.push (.fn entries)
        -- Increment odometer from rightmost position
        let mut pos := dLen
        while pos > 0 do
          pos := pos - 1
          let next := idxs[pos]! + 1
          if next < rLen then
            idxs := idxs.set! pos next
            break
          else
            idxs := idxs.set! pos 0
      return out
    | .recSet fields =>
      if fields.isEmpty then
        return #[.record #[]]
      let sortedFields := fields.qsort (fun a b => a.1 < b.1)
      let fLen := sortedFields.size
      let mut valueSets : Array (Array TlaValue) := Array.mkEmpty fLen
      let mut total : Nat := 1
      for i in [:fLen] do
        let vs ← toSetArray sortedFields[i]!.2 maxSetSize
        if vs.isEmpty then
          return #[]
        total := total * vs.size
        if total > maxSetSize then
          return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
        valueSets := valueSets.push vs
      let mut out : Array TlaValue := Array.mkEmpty total
      let mut idxs : Array Nat := Array.replicate fLen 0
      for _ in [:total] do
        let mut recFields : Array (String × TlaValue) := Array.mkEmpty fLen
        for k in [:fLen] do
          recFields := recFields.push (sortedFields[k]!.1, valueSets[k]![idxs[k]!]!)
        out := out.push (.record recFields)
        let mut pos := fLen
        while pos > 0 do
          pos := pos - 1
          let next := idxs[pos]! + 1
          if next < valueSets[pos]!.size then
            idxs := idxs.set! pos next
            break
          else
            idxs := idxs.set! pos 0
      return out
    | .product factors =>
      if factors.isEmpty then
        return #[.tuple #[]]
      let pLen := factors.size
      let mut factorSets : Array (Array TlaValue) := Array.mkEmpty pLen
      let mut total : Nat := 1
      for i in [:pLen] do
        let fs ← toSetArray factors[i]! maxSetSize
        if fs.isEmpty then
          return #[]
        total := total * fs.size
        if total > maxSetSize then
          return ← evalErr s!"Attempted to construct a set with too many elements (>{maxSetSize})." .setBound
        factorSets := factorSets.push fs
      let mut out : Array TlaValue := Array.mkEmpty total
      let mut idxs : Array Nat := Array.replicate pLen 0
      for _ in [:total] do
        let mut tupElems : Array TlaValue := Array.mkEmpty pLen
        for k in [:pLen] do
          tupElems := tupElems.push factorSets[k]![idxs[k]!]!
        out := out.push (.tuple tupElems)
        let mut pos := pLen
        while pos > 0 do
          pos := pos - 1
          let next := idxs[pos]! + 1
          if next < factorSets[pos]!.size then
            idxs := idxs.set! pos next
            break
          else
            idxs := idxs.set! pos 0
      return out
    | .union base =>
      let outer ← toSetArray base maxSetSize
      let mut acc : Array TlaValue := #[]
      for inner in outer do
        let innerElems ← toSetArray inner maxSetSize
        acc ← mergeUnionSorted acc innerElems maxSetSize
      return acc
    | .setOp op lhs rhs =>
      match op with
      | .union =>
        let l ← toSetArray lhs maxSetSize
        let r ← toSetArray rhs maxSetSize
        mergeUnionSorted l r maxSetSize
      | .inter =>
        -- Handle finite ∩ infinite without enumerating the infinite side!
        let lFin ← isFiniteSet lhs maxSetSize
        if lFin then
          let l ← toSetArray lhs maxSetSize
          let mut out : Array TlaValue := #[]
          for x in l do
            if ← isMember x rhs maxSetSize then
              out := out.push x
          return out
        else
          let r ← toSetArray rhs maxSetSize
          let mut out : Array TlaValue := #[]
          for x in r do
            if ← isMember x lhs maxSetSize then
              out := out.push x
          return out
      | .diff =>
        let l ← toSetArray lhs maxSetSize
        let mut out : Array TlaValue := #[]
        for x in l do
          if !(← isMember x rhs maxSetSize) then
            out := out.push x
        return out

  /-- Fast emptiness check without unnecessary enumeration. -/
  partial def isEmptySet (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Bool := do
    match v with
    | .set elems => return elems.isEmpty
    | .interval lo hi => return lo > hi
    | .lazySet s =>
      match s with
      | .nat | .int | .string | .boolean => return false
      | .any => evalErr "Shouldn't call isEmpty() on value ANY"
      | .subset _ | .seqSet _ => return false
      | .funcSet dom ran =>
        if ← isEmptySet dom maxSetSize then return false
        else isEmptySet ran maxSetSize
      | .recSet fs =>
        for (_, sv) in fs do
          if ← isEmptySet sv maxSetSize then return true
        return false
      | .product fs =>
        for fv in fs do
          if ← isEmptySet fv maxSetSize then return true
        return false
      | .union base =>
        let outer ← toSetArray base maxSetSize
        for inner in outer do
          if !(← isEmptySet inner maxSetSize) then return false
        return true
      | .setOp .union l r =>
        return (← isEmptySet l maxSetSize) && (← isEmptySet r maxSetSize)
      | .setOp _ _ _ =>
        let elems ← toSetArray v maxSetSize
        return elems.isEmpty
    | _ => evalErr s!"Attempted to check emptiness of non-set {formatValue v}" .typeError

  /-- TLC-compatible `IsFiniteSet(S)`. -/
  partial def isFiniteSet (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Bool := do
    match v with
    | .set _ | .interval _ _ | .tuple _ | .record _ | .fn _ => return true
    | .lazySet s =>
      match s with
      | .boolean => return true
      | .nat | .int | .string | .any => return false
      | .seqSet base =>
        if ← isFiniteSet base maxSetSize then isEmptySet base maxSetSize
        else return false
      | .subset base => isFiniteSet base maxSetSize
      | .funcSet dom ran =>
        let dFin ← isFiniteSet dom maxSetSize
        if dFin then
          if ← isEmptySet dom maxSetSize then return true
        let rFin ← isFiniteSet ran maxSetSize
        if rFin then
          if ← isEmptySet ran maxSetSize then return true
          if dFin then return true
          let rc ← cardinality ran maxSetSize
          return rc == 1
        return false
      | .recSet fs =>
        let mut allFin := true
        for (_, sv) in fs do
          let f ← isFiniteSet sv maxSetSize
          if !f then allFin := false
          else if ← isEmptySet sv maxSetSize then return true
        return allFin
      | .product fs =>
        let mut allFin := true
        for fv in fs do
          let f ← isFiniteSet fv maxSetSize
          if !f then allFin := false
          else if ← isEmptySet fv maxSetSize then return true
        return allFin
      | .union base =>
        let outer ← toSetArray base maxSetSize
        for inner in outer do
          if !(← isFiniteSet inner maxSetSize) then return false
        return true
      | .setOp .union l r =>
        return (← isFiniteSet l maxSetSize) && (← isFiniteSet r maxSetSize)
      | .setOp .inter l r =>
        let lf ← isFiniteSet l maxSetSize
        if lf then return true
        let rf ← isFiniteSet r maxSetSize
        if rf then return true
        evalErr s!"Attempted to check if {formatValue v} is finite."
      | .setOp .diff l r =>
        if ← isFiniteSet l maxSetSize then return true
        if !(← isFiniteSet r maxSetSize) then
          evalErr s!"Attempted to check if {formatValue v} is finite."
        return false
    | _ => evalErr s!"Attempted to check if non-set {formatValue v} is a finite set." .typeError

  /-- TLC-compatible `Cardinality(S)` with O(1) / closed-form fast paths. -/
  partial def cardinality (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Nat := do
    match v with
    | .set elems => return elems.size
    | .interval lo hi => return intervalSize lo hi
    | .tuple elems => return elems.size
    | .record fields => return fields.size
    | .fn entries => return entries.size
    | .lazySet s =>
      match s with
      | .boolean => return 2
      | .nat | .int | .string | .any =>
        evalErr s!"Attempted to compute cardinality of infinite set {formatValue v}"
      | .seqSet base =>
        if ← isEmptySet base maxSetSize then return 1
        else evalErr s!"Attempted to compute cardinality of infinite set {formatValue v}"
      | .subset base =>
        let n ← cardinality base maxSetSize
        if n ≥ 31 then evalErr s!"Overflow computing cardinality of {formatValue v}"
        return 1 <<< n
      | .funcSet dom ran =>
        if ← isEmptySet dom maxSetSize then return 1
        if ← isEmptySet ran maxSetSize then return 0
        let rc ← cardinality ran maxSetSize
        if rc == 1 then return 1
        let dc ← cardinality dom maxSetSize
        let mut prod : Nat := 1
        for _ in [:dc] do
          prod := prod * rc
          if prod > maxTlcInt.toNat then
            return ← evalErr s!"Overflow computing cardinality of {formatValue v}"
        return prod
      | .recSet fs =>
        if ← isEmptySet v maxSetSize then return 0
        let mut prod : Nat := 1
        for (_, sv) in fs do
          let c ← cardinality sv maxSetSize
          prod := prod * c
          if prod > maxTlcInt.toNat then
            return ← evalErr s!"Overflow computing cardinality of {formatValue v}"
        return prod
      | .product fs =>
        if ← isEmptySet v maxSetSize then return 0
        let mut prod : Nat := 1
        for fv in fs do
          let c ← cardinality fv maxSetSize
          prod := prod * c
          if prod > maxTlcInt.toNat then
            return ← evalErr s!"Overflow computing cardinality of {formatValue v}"
        return prod
      | .union _ | .setOp _ _ _ =>
        let elems ← toSetArray v maxSetSize
        return elems.size
    | _ => evalErr s!"Attempted to compute cardinality of {formatValue v}" .typeError

  /-- Lazy membership test `elem \in setVal` (never enumerates infinite sets). -/
  partial def isMember (elem setVal : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Bool := do
    match setVal with
    | .set elems =>
      -- Fast path: if elem is materialized (not lazySet) and no lazySet inside, binary search!
      if !elems.isEmpty then
        match elem with
        | .lazySet .boolean => return setMem (.set #[.bool false, .bool true]) elems
        | .lazySet _ =>
          -- Materialize elem if finite, else compare linearly with tlaEqual
          for x in elems do
            if ← tlaEqual elem x maxSetSize then return true
          return false
        | _ =>
          if setMem elem elems then return true
          -- Check if any member is a lazySet that might equal elem
          for x in elems do
            match x with
            | .lazySet _ =>
              if ← tlaEqual elem x maxSetSize then return true
            | _ => pure ()
          return false
      else
        return false
    | .interval lo hi =>
      match elem with
      | .int n => return lo ≤ n && n ≤ hi
      | .modelVal name =>
        match modelValType name with
        | some _ => evalErr s!"Attempted to check if typed model value {name} is in interval {lo}..{hi}" .typeError
        | none => return false
      | _ =>
        if lo > hi then return false
        else evalErr s!"Attempted to check if {formatValue elem} is in integer interval {lo}..{hi}" .typeError
    | .lazySet s =>
      match s with
      | .boolean =>
        match elem with
        | .bool _ => return true
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in BOOLEAN" .typeError
          | none => return false
        | _ => return false
      | .any => return true
      | .nat =>
        match elem with
        | .int n => return n ≥ 0
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in Nat" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if {formatValue elem} is an element of Nat." .typeError
      | .int =>
        match elem with
        | .int _ => return true
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in Int" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if {formatValue elem} is an element of Int." .typeError
      | .string =>
        match elem with
        | .str _ => return true
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in STRING" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if {formatValue elem} is an element of STRING." .typeError
      | .subset base =>
        if !elem.isSet then
          match elem with
          | .modelVal name =>
            match modelValType name with
            | some _ => evalErr s!"Attempted to check if typed model value {name} is in SUBSET" .typeError
            | none => return false
          | _ => evalErr s!"Attempted to check if non-set {formatValue elem} is in {formatValue setVal}" .typeError
        isSubset elem base maxSetSize
      | .funcSet dom ran =>
        if !elem.isFunction then
          match elem with
          | .modelVal name =>
            match modelValType name with
            | some _ => evalErr s!"Attempted to check if typed model value {name} is in {formatValue setVal}" .typeError
            | none => return false
          | _ => evalErr s!"Attempted to check if non-function {formatValue elem} is in {formatValue setVal}" .typeError
        let elemDom ← domain elem
        if !(← tlaEqual elemDom dom maxSetSize) then return false
        let entries ← toFnEntries elem
        for (_, rv) in entries do
          if !(← isMember rv ran maxSetSize) then return false
        return true
      | .recSet fs =>
        match elem with
        | .record rfs =>
          if rfs.size != fs.size then return false
          for (name, sv) in fs do
            match findRecordFieldIdx rfs name with
            | none => return false
            | some idx =>
              if !(← isMember rfs[idx]!.2 sv maxSetSize) then return false
          return true
        | .fn entries =>
          if !isAllStringDomain entries then
            evalErr s!"Attempted to check if non-record {formatValue elem} is in {formatValue setVal}" .typeError
          if entries.size != fs.size then return false
          for (name, sv) in fs do
            match findFnKeyIdx entries (.str name) with
            | none => return false
            | some idx =>
              if !(← isMember entries[idx]!.2 sv maxSetSize) then return false
          return true
        | .tuple elems =>
          if elems.isEmpty then return fs.isEmpty
          else evalErr s!"Attempted to check if non-record {formatValue elem} is in {formatValue setVal}" .typeError
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in {formatValue setVal}" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if non-record {formatValue elem} is in {formatValue setVal}" .typeError
      | .product factors =>
        match elem with
        | .tuple elems =>
          if elems.size != factors.size then return false
          for i in [:elems.size] do
            if !(← isMember elems[i]! factors[i]! maxSetSize) then return false
          return true
        | .fn entries =>
          if !isTupleDomain entries then return false
          if entries.size != factors.size then return false
          for i in [:entries.size] do
            if !(← isMember entries[i]!.2 factors[i]! maxSetSize) then return false
          return true
        | .record fields =>
          if fields.isEmpty then return factors.isEmpty
          else evalErr s!"Attempted to check if non-tuple {formatValue elem} is in {formatValue setVal}" .typeError
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in {formatValue setVal}" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if non-tuple {formatValue elem} is in {formatValue setVal}" .typeError
      | .seqSet base =>
        match elem with
        | .tuple elems =>
          for e in elems do
            if !(← isMember e base maxSetSize) then return false
          return true
        | .fn entries =>
          if !isTupleDomain entries then return false
          for (_, v) in entries do
            if !(← isMember v base maxSetSize) then return false
          return true
        | .record fields =>
          if fields.isEmpty then return true
          else evalErr s!"Attempted to check if {formatValue elem} is in {formatValue setVal}" .typeError
        | .modelVal name =>
          match modelValType name with
          | some _ => evalErr s!"Attempted to check if typed model value {name} is in {formatValue setVal}" .typeError
          | none => return false
        | _ => evalErr s!"Attempted to check if {formatValue elem} is in {formatValue setVal}" .typeError
      | .union base =>
        let outer ← toSetArray base maxSetSize
        for inner in outer do
          if ← isMember elem inner maxSetSize then return true
        return false
      | .setOp op lhs rhs =>
        match op with
        | .union =>
          if ← isMember elem lhs maxSetSize then return true
          isMember elem rhs maxSetSize
        | .inter =>
          if !(← isMember elem lhs maxSetSize) then return false
          isMember elem rhs maxSetSize
        | .diff =>
          if !(← isMember elem lhs maxSetSize) then return false
          return !(← isMember elem rhs maxSetSize)
    | _ =>
      evalErr s!"Attempted to check if {formatValue elem} is an element of non-set {formatValue setVal}" .typeError

  /-- Subset check `sub \subseteq sup` with lazy interval / infinite-set fast paths. -/
  partial def isSubset (sub sup : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Bool := do
    if !sub.isSet then
      return ← evalErr s!"Left operand of \\subseteq is not a set: {formatValue sub}" .typeError
    if !sup.isSet then
      return ← evalErr s!"Right operand of \\subseteq is not a set: {formatValue sup}" .typeError
    match sub, sup with
    | .interval lo1 hi1, .interval lo2 hi2 =>
      return lo1 > hi1 || (lo2 ≤ lo1 && hi1 ≤ hi2)
    | .interval lo hi, .lazySet .int =>
      let _ := (lo, hi)
      return true
    | .interval lo hi, .lazySet .nat =>
      return lo > hi || lo ≥ 0
    | .lazySet .nat, .lazySet .int => return true
    | .lazySet .nat, .lazySet .nat => return true
    | .lazySet .int, .lazySet .int => return true
    | .lazySet .string, .lazySet .string => return true
    | _, .lazySet .any => return true
    | _, _ =>
      let elems ← toSetArray sub maxSetSize
      for e in elems do
        if !(← isMember e sup maxSetSize) then return false
      return true

  /-- Full TLA+ semantic equality (`=`) supporting lazy sets, intervals, tuples/records/functions,
      and typed model-value checks. -/
  partial def tlaEqual (a b : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM Bool := do
    checkModelValueCompat a b
    match a, b with
    | .modelVal n1, .modelVal n2 => return n1 == n2
    | .modelVal _, _ | _, .modelVal _ => return false
    | .bool x, .bool y => return x == y
    | .int x, .int y => return x == y
    | .str x, .str y => return x == y
    | .interval lo1 hi1, .interval lo2 hi2 =>
      let s1 := intervalSize lo1 hi1
      let s2 := intervalSize lo2 hi2
      if s1 == 0 then return s2 == 0
      return lo1 == lo2 && hi1 == hi2
    | .set e1, .set e2 =>
      if e1.size != e2.size then return false
      -- Fast path: identical via total order
      if cmp a b == .eq then return true
      -- Fallback if either contains unexpanded lazy sets
      for i in [:e1.size] do
        if !(← tlaEqual e1[i]! e2[i]! maxSetSize) then return false
      return true
    | .lazySet .nat, .lazySet .nat => return true
    | .lazySet .int, .lazySet .int => return true
    | .lazySet .string, .lazySet .string => return true
    | .lazySet .nat, .lazySet .int | .lazySet .int, .lazySet .nat => return false
    | .lazySet (.subset b1), .lazySet (.subset b2) => tlaEqual b1 b2 maxSetSize
    | .lazySet (.seqSet b1), .lazySet (.seqSet b2) => tlaEqual b1 b2 maxSetSize
    | .lazySet (.funcSet d1 r1), .lazySet (.funcSet d2 r2) =>
      let u1 ← isEmptySet d1 maxSetSize
      let u2 ← isEmptySet d2 maxSetSize
      if u1 || u2 then return u1 == u2
      let e1 ← isEmptySet r1 maxSetSize
      let e2 ← isEmptySet r2 maxSetSize
      if e1 || e2 then return e1 == e2
      return (← tlaEqual d1 d2 maxSetSize) && (← tlaEqual r1 r2 maxSetSize)
    | .lazySet (.recSet f1), .lazySet (.recSet f2) =>
      let e1 ← isEmptySet a maxSetSize
      let e2 ← isEmptySet b maxSetSize
      if e1 || e2 then return e1 == e2
      if f1.size != f2.size then return false
      let s1 := f1.qsort (fun x y => x.1 < y.1)
      let s2 := f2.qsort (fun x y => x.1 < y.1)
      for i in [:s1.size] do
        if s1[i]!.1 != s2[i]!.1 then return false
        if !(← tlaEqual s1[i]!.2 s2[i]!.2 maxSetSize) then return false
      return true
    | .lazySet (.product p1), .lazySet (.product p2) =>
      let e1 ← isEmptySet a maxSetSize
      let e2 ← isEmptySet b maxSetSize
      if e1 || e2 then return e1 == e2
      if p1.size != p2.size then return false
      for i in [:p1.size] do
        if !(← tlaEqual p1[i]! p2[i]! maxSetSize) then return false
      return true
    | _, _ =>
      if a.isSet && b.isSet then
        -- Fast path for materialized sets & intervals & BOOLEAN
        match a, b with
        | .set _, .interval _ _ | .interval _ _, .set _
        | .lazySet .boolean, .set _ | .set _, .lazySet .boolean
        | .lazySet .boolean, .interval _ _ | .interval _ _, .lazySet .boolean
        | .lazySet .boolean, .lazySet .boolean =>
          return cmp a b == .eq
        | _, _ =>
          let ea ← toSetArray a maxSetSize
          let eb ← toSetArray b maxSetSize
          if ea.size != eb.size then return false
          for i in [:ea.size] do
            if !(← tlaEqual ea[i]! eb[i]! maxSetSize) then return false
          return true
      else if a.isFunction && b.isFunction then
        let ea ← toFnEntries a
        let eb ← toFnEntries b
        if ea.size != eb.size then return false
        for i in [:ea.size] do
          if !(← tlaEqual ea[i]!.1 eb[i]!.1 maxSetSize) then return false
          if !(← tlaEqual ea[i]!.2 eb[i]!.2 maxSetSize) then return false
        return true
      else
        evalErr s!"Attempted to compare incompatible values {formatValue a} and {formatValue b}" .typeError
end

/-- Set union `a \cup b`: eager when both are materialized `.set`, lazy otherwise. -/
def setUnion (a b : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM TlaValue := do
  if !a.isSet then return ← evalErr s!"Left operand of \\cup is not a set: {formatValue a}" .typeError
  if !b.isSet then return ← evalErr s!"Right operand of \\cup is not a set: {formatValue b}" .typeError
  match a, b with
  | .set ea, .set eb =>
    return .set (← mergeUnionSorted ea eb maxSetSize)
  | _, _ =>
    return .lazySet (.setOp .union a b)

/-- Set intersection `a \cap b`: eager when both are materialized `.set`, lazy otherwise. -/
def setInter (a b : TlaValue) : EvalM TlaValue := do
  if !a.isSet then return ← evalErr s!"Left operand of \\cap is not a set: {formatValue a}" .typeError
  if !b.isSet then return ← evalErr s!"Right operand of \\cap is not a set: {formatValue b}" .typeError
  match a, b with
  | .set ea, .set eb => return .set (mergeInterSorted ea eb)
  | _, _ => return .lazySet (.setOp .inter a b)

/-- Set difference `a \ b`: eager when both are materialized `.set`, lazy otherwise. -/
def setDiff (a b : TlaValue) : EvalM TlaValue := do
  if !a.isSet then return ← evalErr s!"Left operand of \\ is not a set: {formatValue a}" .typeError
  if !b.isSet then return ← evalErr s!"Right operand of \\ is not a set: {formatValue b}" .typeError
  match a, b with
  | .set ea, .set eb => return .set (mergeDiffSorted ea eb)
  | _, _ => return .lazySet (.setOp .diff a b)

/-- Format a `TlaValue` like TLC with finite lazy sets expanded. -/
partial def formatValueExpanded (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM String := do
  match v with
  | .lazySet s =>
    match s with
    | .nat => return "Nat"
    | .int => return "Int"
    | .string => return "STRING"
    | .any => return "ANY"
    | .seqSet b => return s!"Seq({← formatValueExpanded b maxSetSize})"
    | .boolean => return "{FALSE, TRUE}"
    | _ =>
      let elems ← toSetArray v maxSetSize
      let parts ← elems.mapM (fun e => formatValueExpanded e maxSetSize)
      return "{" ++ String.intercalate ", " parts.toList ++ "}"
  | .set elems =>
    let parts ← elems.mapM (fun e => formatValueExpanded e maxSetSize)
    return "{" ++ String.intercalate ", " parts.toList ++ "}"
  | .tuple elems =>
    let parts ← elems.mapM (fun e => formatValueExpanded e maxSetSize)
    return "<<" ++ String.intercalate ", " parts.toList ++ ">>"
  | .record fields =>
    if fields.isEmpty then return "[]"
    let parts ← fields.mapM (fun (k, val) => do
      return s!"{k} |-> {← formatValueExpanded val maxSetSize}")
    return "[" ++ String.intercalate ", " parts.toList ++ "]"
  | .fn entries =>
    if entries.isEmpty then return "<<>>"
    else if isTupleDomain entries then
      let parts ← entries.mapM (fun (_, val) => formatValueExpanded val maxSetSize)
      return "<<" ++ String.intercalate ", " parts.toList ++ ">>"
    else if isRecordDomain entries then
      let parts ← entries.mapM (fun (k, val) => do
        match k with
        | .str s => return s!"{s} |-> {← formatValueExpanded val maxSetSize}"
        | _ => return s!"{← formatValueExpanded k maxSetSize} |-> {← formatValueExpanded val maxSetSize}")
      return "[" ++ String.intercalate ", " parts.toList ++ "]"
    else
      let parts ← entries.mapM (fun (k, val) => do
        return s!"{← formatValueExpanded k maxSetSize} :> {← formatValueExpanded val maxSetSize}")
      return "(" ++ String.intercalate " @@ " parts.toList ++ ")"
  | _ => return formatValue v

/-! ### `pstack/statechart` Typed JSON Serializer (`ir.ts` `Value` Schema)

Exact schema from `pstack/skills/statechart/scripts/ir.ts`:
```ts
export type Value =
  | boolean
  | number
  | string
  | { kind: "model"; name: string }
  | { kind: "set"; members: Value[] }
  | { kind: "interval"; lo: number; hi: number }
  | { kind: "function"; printedAs: "tuple" | "record" | "pairs"; keys: Value[]; values: Value[] };
```
-/

/-- Serialize a `TlaValue` to `pstack/statechart`'s exact `ir.ts` `Value` JSON schema,
    expanding finite `lazySet` values. -/
partial def toStatechartJson (v : TlaValue) (maxSetSize : Nat := defaultMaxSetSize) : EvalM String := do
  match v with
  | .bool true => return "true"
  | .bool false => return "false"
  | .int n =>
    if n ≥ -(9007199254740991 : Int) && n ≤ (9007199254740991 : Int) then
      return toString n
    else
      return "{\"kind\":\"model\",\"name\":" ++ quoteJson (toString n) ++ "}"
  | .str s => return quoteJson s
  | .modelVal name =>
    return "{\"kind\":\"model\",\"name\":" ++ quoteJson name ++ "}"
  | .interval lo hi =>
    if lo ≤ hi then
      return s!"\{\"kind\":\"interval\",\"lo\":{lo},\"hi\":{hi}}"
    else
      return "{\"kind\":\"set\",\"members\":[]}"
  | .set elems =>
    let parts ← elems.mapM (fun e => toStatechartJson e maxSetSize)
    return "{\"kind\":\"set\",\"members\":[" ++ String.intercalate "," parts.toList ++ "]}"
  | .tuple elems =>
    let keys := (Array.range elems.size).map (fun i => toString (i + 1))
    let vals ← elems.mapM (fun e => toStatechartJson e maxSetSize)
    return "{\"kind\":\"function\",\"printedAs\":\"tuple\",\"keys\":["
      ++ String.intercalate "," keys.toList
      ++ "],\"values\":["
      ++ String.intercalate "," vals.toList
      ++ "]}"
  | .record fields =>
    let keys := fields.map (fun (k, _) => quoteJson k)
    let vals ← fields.mapM (fun (_, val) => toStatechartJson val maxSetSize)
    return "{\"kind\":\"function\",\"printedAs\":\"record\",\"keys\":["
      ++ String.intercalate "," keys.toList
      ++ "],\"values\":["
      ++ String.intercalate "," vals.toList
      ++ "]}"
  | .fn entries =>
    let printedAs :=
      if entries.isEmpty || isTupleDomain entries then "tuple"
      else if isRecordDomain entries then "record"
      else "pairs"
    let keys ← entries.mapM (fun (k, _) => toStatechartJson k maxSetSize)
    let vals ← entries.mapM (fun (_, val) => toStatechartJson val maxSetSize)
    return "{\"kind\":\"function\",\"printedAs\":\"" ++ printedAs ++ "\",\"keys\":["
      ++ String.intercalate "," keys.toList
      ++ "],\"values\":["
      ++ String.intercalate "," vals.toList
      ++ "]}"
  | .lazySet .boolean =>
    return "{\"kind\":\"set\",\"members\":[false,true]}"
  | .lazySet _ =>
    let elems ← toSetArray v maxSetSize
    let parts ← elems.mapM (fun e => toStatechartJson e maxSetSize)
    return "{\"kind\":\"set\",\"members\":[" ++ String.intercalate "," parts.toList ++ "]}"
  | .opVal name _ _ =>
    return "{\"kind\":\"model\",\"name\":" ++ quoteJson name ++ "}"

/-- Non-failing `toStatechartJson` fallback (uses symbolic model fallback if a lazy set is infinite). -/
def toStatechartJsonPure (v : TlaValue) : String :=
  match toStatechartJson v with
  | .ok s => s
  | .error _ => "{\"kind\":\"model\",\"name\":" ++ quoteJson (formatValue v) ++ "}"

end TlaValue

end Tla.Core
