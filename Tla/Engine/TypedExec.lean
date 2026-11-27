/-
  Tla/Engine/TypedExec.lean
  Blistering-fast unboxed execution engine for compiled TLA+ specifications (`TypedSpec`).
  - Imports kernel-verified `Tla.Proofs.BitSet64` for all bitmask set operations and
    action/invariant parent-skip masks (`Tla.Proofs.parent_skip_disjoint_sound`).
  - Stores states in compact fixed-stride `ByteArray` buffers (zero boxed `TlaValue`s).
  - Supports `u8Bool`, `u8Atom`, `i64`, `bitset64` (up to 64 elements!), `smallSeq8`
    (up to 7 byte-atoms packed in ONE `UInt64` with automatic `.deopt` on overflow!),
    `denseU8`, `denseI64`, `denseBitSet64`, and `boundedSeq64`.
  - Runs zero-allocation single-threaded BFS (`runTypedBfsSingle`) over `FastFp63Set`
    and adaptive zero-lock-contention multi-threaded Sharded MapReduce BFS
    (`runTypedBfsParallel`) over `ShardedFp63Set` using `Task.spawn`.

  Pure Lean 4, zero `sorry`, `autoImplicit = false`.
-/

import Tla.Proofs.Bitmask
import Tla.Engine.StateTable
import Tla.Core.Value
import Std.Data.HashMap
import Std.Sync.Barrier

namespace Tla.Engine

open Tla.Proofs
open Tla.Core

-- ============================================================================
-- 1. Atom Table & Fixed-Stride Unboxed State Layout
-- ============================================================================

/-- Bidirectional interning table mapping finite `TlaValue` constants (strings,
    model values, finite record/tuple message values, etc.) to dense integer IDs `0..N-1`. -/
structure AtomTable where
  values : Array TlaValue
  index  : Std.HashMap TlaValue Nat
  deriving Inhabited

namespace AtomTable

def empty : AtomTable :=
  { values := #[], index := {} }

def intern (t : AtomTable) (v : TlaValue) : AtomTable × Nat :=
  match t.index.get? v with
  | some id => (t, id)
  | none =>
    let id := t.values.size
    ({ values := t.values.push v, index := t.index.insert v id }, id)

@[inline] def find? (t : AtomTable) (v : TlaValue) : Option Nat :=
  t.index.get? v

@[inline] def decode (t : AtomTable) (id : Nat) : TlaValue :=
  t.values.getD id (.modelVal s!"atom_{id}")

@[inline] def size (t : AtomTable) : Nat :=
  t.values.size

end AtomTable

/-- Physical unboxed storage layout of a single TLA+ state variable inside the flat `ByteArray`. -/
inductive SlotKind where
  | u8Bool
  | u8Atom (atoms : AtomTable)
  | i64
  | bitset64 (elemTable : AtomTable)
  | smallSeq8 (elemAtoms : AtomTable)
  | denseU8 (domValues : Array TlaValue) (domIndex : Std.HashMap TlaValue Nat)
            (isBool : Bool) (valAtoms : AtomTable)
  | denseI64 (domValues : Array TlaValue) (domIndex : Std.HashMap TlaValue Nat)
  | denseBitSet64 (domValues : Array TlaValue) (domIndex : Std.HashMap TlaValue Nat)
                  (elemUniverse : AtomTable)
  deriving Inhabited

namespace SlotKind

def byteSize : SlotKind → Nat
  | .u8Bool => 1
  | .u8Atom _ => 1
  | .i64 => 8
  | .bitset64 _ => 8
  | .smallSeq8 _ => 8
  | .denseU8 dom _ _ _ => dom.size
  | .denseI64 dom _ => dom.size * 8
  | .denseBitSet64 dom _ _ => dom.size * 8

def alignment : SlotKind → Nat
  | .u8Bool | .u8Atom _ | .denseU8 _ _ _ _ => 1
  | .i64 | .bitset64 _ | .smallSeq8 _ | .denseI64 _ _ | .denseBitSet64 _ _ _ => 8

end SlotKind

/-- Metadata and byte offset for one TLA+ state variable. -/
structure VarSlot where
  varIdx  : Nat
  name    : String
  byteOff : Nat
  kind    : SlotKind
  deriving Inhabited

/-- Fixed-stride byte layout of all state variables in a compiled spec. -/
structure StateLayout where
  slots  : Array VarSlot
  stride : Nat   -- Always padded to a positive multiple of 8 bytes
  deriving Inhabited

namespace StateLayout

private def alignUp (n align : Nat) : Nat :=
  if align ≤ 1 then n else ((n + align - 1) / align) * align

/-- Build a compact aligned `StateLayout` from `(varName, SlotKind)` specs.
    Packs 8-byte aligned slots first or aligns each slot naturally, padding total stride to 8 bytes. -/
def build (vars : Array (String × SlotKind)) : StateLayout := Id.run do
  let mut slots : Array VarSlot := Array.mkEmpty vars.size
  let mut off : Nat := 0
  for i in [:vars.size] do
    let (name, kind) := vars[i]!
    off := alignUp off kind.alignment
    slots := slots.push { varIdx := i, name, byteOff := off, kind }
    off := off + kind.byteSize
  let stride := max 8 (alignUp off 8)
  return { slots, stride }

@[inline] def int64ToU64 (x : Int64) : UInt64 := x.toUInt64
@[inline] def u64ToInt64 (u : UInt64) : Int64 := u.toInt64

@[inline] def intToI64? (n : Int) : Option Int64 :=
  if n ≥ -(9223372036854775808 : Int) && n ≤ (9223372036854775807 : Int) then
    some (Int64.ofInt n)
  else
    none

/-- Pack a `SmallSeq8` element list (length ≤ 7, byte atoms < 256) into a single `UInt64`. -/
def packSmallSeq8? (elems : Array TlaValue) (atoms : AtomTable) : Option UInt64 := Id.run do
  if elems.size > 7 then return none
  let mut w : UInt64 := elems.size.toUInt64
  for i in [:elems.size] do
    match atoms.find? elems[i]! with
    | none => return none
    | some id =>
      if id ≥ 256 then return none
      w := w ||| (id.toUInt64 <<< ((i + 1) * 8).toUInt64)
  return some w

/-- Unpack a `SmallSeq8` `UInt64` back into a `TlaValue.tuple`. -/
def unpackSmallSeq8 (w : UInt64) (atoms : AtomTable) : TlaValue := Id.run do
  let len := (w &&& 0xff).toNat
  let mut out : Array TlaValue := Array.mkEmpty len
  for i in [:len] do
    let id := ((w >>> ((i + 1) * 8).toUInt64) &&& 0xff).toNat
    out := out.push (atoms.decode id)
  return .tuple out

/-- Encode a full interpreter state `Array TlaValue` into a `stride`-byte `ByteArray`.
    Returns `none` if any value falls outside the compiled static domain/range. -/
def encodeState (layout : StateLayout) (state : Array TlaValue) : Option ByteArray := do
  if state.size != layout.slots.size then none
  let mut buf := mkZeroBytes layout.stride
  for slot in layout.slots do
    let v := state[slot.varIdx]!
    match slot.kind with
    | .u8Bool =>
      match v with
      | .bool b => buf := buf.set! slot.byteOff (if b then 1 else 0)
      | _ => none
    | .u8Atom atoms =>
      let id ← atoms.find? v
      if id ≥ 256 then none
      buf := buf.set! slot.byteOff id.toUInt8
    | .i64 =>
      match v with
      | .int n =>
        let i64 ← intToI64? n
        buf := writeUInt64LE buf slot.byteOff (int64ToU64 i64)
      | _ => none
    | .bitset64 univ =>
      match TlaValue.toSetArray v 64 with
      | .error _ => none
      | .ok elems =>
        let mut bs : BitSet64 := BitSet64.empty
        for e in elems do
          let id ← univ.find? e
          if h : id < 64 then
            bs := bs.insert ⟨id, h⟩
          else
            none
        buf := writeUInt64LE buf slot.byteOff bs.bits
    | .smallSeq8 atoms =>
      match v with
      | .tuple elems =>
        let w ← packSmallSeq8? elems atoms
        buf := writeUInt64LE buf slot.byteOff w
      | .fn entries =>
        if entries.isEmpty then
          buf := writeUInt64LE buf slot.byteOff 0
        else
          none
      | _ => none
    | .denseU8 dom _ isBool valAtoms =>
      let entries ← (TlaValue.toFnEntries v).toOption
      if entries.size != dom.size then none
      for i in [:dom.size] do
        let key := dom[i]!
        let val ← (TlaValue.apply v key).toOption
        if isBool then
          match val with
          | .bool b => buf := buf.set! (slot.byteOff + i) (if b then 1 else 0)
          | _ => none
        else
          let id ← valAtoms.find? val
          if id ≥ 256 then none
          buf := buf.set! (slot.byteOff + i) id.toUInt8
    | .denseI64 dom _ =>
      let entries ← (TlaValue.toFnEntries v).toOption
      if entries.size != dom.size then none
      for i in [:dom.size] do
        let key := dom[i]!
        let val ← (TlaValue.apply v key).toOption
        match val with
        | .int n =>
          let i64 ← intToI64? n
          buf := writeUInt64LE buf (slot.byteOff + i * 8) (int64ToU64 i64)
        | _ => none
    | .denseBitSet64 dom _ elemUniv =>
      let entries ← (TlaValue.toFnEntries v).toOption
      if entries.size != dom.size then none
      for i in [:dom.size] do
        let key := dom[i]!
        let val ← (TlaValue.apply v key).toOption
        match TlaValue.toSetArray val 64 with
        | .error _ => none
        | .ok elems =>
          let mut bs : BitSet64 := BitSet64.empty
          for e in elems do
            let id ← elemUniv.find? e
            if h : id < 64 then
              bs := bs.insert ⟨id, h⟩
            else
              none
          buf := writeUInt64LE buf (slot.byteOff + i * 8) bs.bits
  return buf

/-- Decode a `stride`-byte state at `baseOff` inside `buf` back into `Array TlaValue`
    (used only for counterexample trace formatting, never in the BFS hot loop!). -/
def decodeState (layout : StateLayout) (buf : ByteArray) (baseOff : Nat := 0) : Array TlaValue := Id.run do
  let mut out : Array TlaValue := Array.mkEmpty layout.slots.size
  for slot in layout.slots do
    let off := baseOff + slot.byteOff
    let v : TlaValue :=
      match slot.kind with
      | .u8Bool => .bool (buf.get! off != 0)
      | .u8Atom atoms => atoms.decode (buf.get! off).toNat
      | .i64 => .int (u64ToInt64 (readUInt64LE buf off)).toInt
      | .bitset64 univ =>
        let bs : BitSet64 := ⟨readUInt64LE buf off⟩
        let elems := bs.toFinList.toArray.map (fun idx => univ.decode idx.val)
        TlaValue.mkSet elems
      | .smallSeq8 atoms =>
        unpackSmallSeq8 (readUInt64LE buf off) atoms
      | .denseU8 dom _ isBool valAtoms =>
        let entries := Array.ofFn (n := dom.size) fun i =>
          let b := buf.get! (off + i.val)
          let val := if isBool then .bool (b != 0) else valAtoms.decode b.toNat
          (dom[i.val]!, val)
        TlaValue.mkFn entries
      | .denseI64 dom _ =>
        let entries := Array.ofFn (n := dom.size) fun i =>
          let w := readUInt64LE buf (off + i.val * 8)
          (dom[i.val]!, .int (u64ToInt64 w).toInt)
        TlaValue.mkFn entries
      | .denseBitSet64 dom _ elemUniv =>
        let entries := Array.ofFn (n := dom.size) fun i =>
          let bs : BitSet64 := ⟨readUInt64LE buf (off + i.val * 8)⟩
          let elems := bs.toFinList.toArray.map (fun idx => elemUniv.decode idx.val)
          (dom[i.val]!, TlaValue.mkSet elems)
        TlaValue.mkFn entries
    out := out.push v
  return out

end StateLayout

-- ============================================================================
-- 2. Flat Unboxed Expression, Guard, Update & Action IR
-- ============================================================================

/-- Sentinel bit/status returned when an unboxed operation overflows static typed bounds
    (e.g., `SmallSeq8` length > 7 or integer division by zero), triggering clean interpreter fallback. -/
inductive EvalStatus where
  | ok
  | deopt
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Flat unboxed expression IR operating directly on packed `ByteArray` states.
    All values are unboxed `UInt64`:
    - `Bool`: `0` / `1`
    - `Int64`: two's complement `UInt64`
    - `Atom`: `0..255` (or `UInt32`)
    - `BitSet64`: 64-bit mask (`Tla.Proofs.BitSet64.bits`)
    - `SmallSeq8`: packed length + up to 7 byte elements -/
inductive TExpr where
  | constU64 (val : UInt64)
  | localVar (idx : Nat)
  -- State reads (current state at `baseOff`)
  | readU8 (off : Nat)
  | readU64 (off : Nat)
  | readDenseU8 (baseOff domSize : Nat) (idxExpr : TExpr)
  | readDenseU64 (baseOff domSize : Nat) (idxExpr : TExpr)
  -- Primed state reads (for ACTION_CONSTRAINT)
  | readNextU8 (off : Nat)
  | readNextU64 (off : Nat)
  -- Constant table lookup (maps 0..k-1 to constant `UInt64`)
  | tableLookup (idxExpr : TExpr) (table : Array UInt64)
  -- Arithmetic (signed 64-bit with TLC floor div/mod)
  | addI64 (a b : TExpr)
  | subI64 (a b : TExpr)
  | mulI64 (a b : TExpr)
  | divI64 (a b : TExpr)
  | modI64 (a b : TExpr)
  | negI64 (a : TExpr)
  -- Comparisons (return 0 or 1)
  | eqU64 (a b : TExpr)
  | neU64 (a b : TExpr)
  | ltI64 (a b : TExpr)
  | leI64 (a b : TExpr)
  | gtI64 (a b : TExpr)
  | geI64 (a b : TExpr)
  -- Boolean logic (0/1)
  | notBool (a : TExpr)
  | andBool (a b : TExpr)
  | orBool (a b : TExpr)
  | implBool (a b : TExpr)
  | ite (c t e : TExpr)
  -- BitSet64 operations (kernel-verified `Tla.Proofs.BitSet64`)
  | bsSingleton (elemExpr : TExpr)
  | bsMem (elemExpr setExpr : TExpr)
  | bsInsert (setExpr elemExpr : TExpr)
  | bsErase (setExpr elemExpr : TExpr)
  | bsUnion (a b : TExpr)
  | bsInter (a b : TExpr)
  | bsDiff (a b : TExpr)
  | bsSubset (a b : TExpr)
  | bsCard (a : TExpr)
  | bsIsEmpty (a : TExpr)
  -- SmallSeq8 operations
  | seqLen (s : TExpr)
  | seqHead (s : TExpr)
  | seqTail (s : TExpr)
  | seqAppend (s elem : TExpr)
  | seqAt (s idx1 : TExpr)   -- 1-based TLA+ sequence indexing!
  | seqAllInMask (s : TExpr) (allowedMask : UInt64)
  -- Bounded quantifiers over integer range `0 .. count - 1` (binds `localIdx`)
  | forallRange (localIdx count : Nat) (body : TExpr)
  | existsRange (localIdx count : Nat) (body : TExpr)
  deriving Inhabited

/-- Ultra-fast specialized guard / invariant-conjunct opcodes evaluated directly
    against `(buf : ByteArray) (baseOff : Nat)` with ZERO heap allocation! -/
inductive TGuard where
  | constTrue
  | eqByte (off : Nat) (v : UInt8)
  | neByte (off : Nat) (v : UInt8)
  | ltByte (off : Nat) (v : UInt8)
  | leByte (off : Nat) (v : UInt8)
  | eqU64 (off : Nat) (v : UInt64)
  | neU64 (off : Nat) (v : UInt64)
  | ltI64 (off : Nat) (v : Int64)
  | leI64 (off : Nat) (v : Int64)
  | gtI64 (off : Nat) (v : Int64)
  | geI64 (off : Nat) (v : Int64)
  | eqU64Slot (offA offB : Nat)
  | eqByteSlot (offA offB : Nat)
  | bitSet (off : Nat) (mask : UInt64)
  | bitClear (off : Nat) (mask : UInt64)
  | subsetMask (off : Nat) (allowedMask : UInt64)
  | seqNonEmpty (off : Nat)
  | seqLenLt (off : Nat) (bound : UInt64)
  | seqLenLe (off : Nat) (bound : UInt64)
  | seqElemsInMask (off : Nat) (allowedMask : UInt64)
  | allBytesLt (baseOff len : Nat) (bound : UInt8)
  | allBytesInMask (baseOff len : Nat) (allowedMask : UInt64)
  | allI64InRange (baseOff len : Nat) (lo hi : Int64)
  | noPairBytes (baseOff len : Nat) (v1 v2 : UInt8)
  | notG (g : TGuard)
  | and2 (a b : TGuard)
  | or2 (a b : TGuard)
  | impl (a b : TGuard)
  | allOf (gs : Array TGuard)
  | expr (e : TExpr)
  deriving Inhabited

/-- Ultra-fast specialized state-mutation opcodes applied in-place on `childBuf`
    (reading old state values from `(parentBuf, parentOff)` so parallel updates in
    a single TLA+ action never alias!). -/
inductive TUpdate where
  | setByteConst (off : Nat) (v : UInt8)
  | setU64Const (off : Nat) (v : UInt64)
  | orU64Const (off : Nat) (mask : UInt64)
  | andNotU64Const (off : Nat) (mask : UInt64)
  | addI64Const (off : Nat) (delta : Int64)
  | condReplaceI64Range (baseOff len : Nat) (matchVal replVal : Int64)
  | condReplaceByteRange (baseOff len : Nat) (matchVal replVal : UInt8)
  | seqAppendConst (off : Nat) (elem : UInt8)
  | seqAppendHead (dstOff srcOff : Nat)
  | seqTail (off : Nat)
  | setByteExpr (off : Nat) (e : TExpr)
  | setU64Expr (off : Nat) (e : TExpr)
  | setDenseU8Expr (baseOff domSize : Nat) (idxExpr valExpr : TExpr)
  | setDenseI64Expr (baseOff domSize : Nat) (idxExpr valExpr : TExpr)
  | setDenseBitSetExpr (baseOff domSize : Nat) (idxExpr valExpr : TExpr)
  | setDenseU8All (baseOff domSize localIdx : Nat) (body : TExpr)
  | setDenseI64All (baseOff domSize localIdx : Nat) (body : TExpr)
  | setSmallSeqAppendExpr (off : Nat) (elemExpr : TExpr)
  deriving Inhabited

/-- Optional nondeterministic choice clause `x' \in S` attached to a `TAction`. -/
inductive TNonDet where
  | byteChoices (off : Nat) (vals : Array UInt8)
  | u64Choices (off : Nat) (vals : Array UInt64)
  | bitSetChoices (off : Nat) (setExpr : TExpr) -- iterates bits of `BitSet64` into a `u8` slot!
  deriving Inhabited

/-- One compiled, grounded (or constant-unrolled) TLA+ transition action.
    `activeInvs` is precomputed using `BitSet64.disjoint` (verified sound by
    `Tla.Proofs.parent_skip_disjoint_sound`!): only invariants whose `readMask`
    overlaps `writeMask` are checked after this action! -/
structure TAction where
  name       : String
  actionIdx  : UInt32
  guards     : Array TGuard
  updates    : Array TUpdate
  nonDet     : Option TNonDet := none
  writeMask  : BitSet64
  activeInvs : Array Nat := #[]
  deriving Inhabited

/-- One compiled top-level conjunct of a `.cfg` `INVARIANT`.
    Splitting each `INVARIANT` into conjuncts multiplies parent-skip effectiveness! -/
structure TInvConjunct where
  invName  : String
  readMask : BitSet64
  check    : TGuard
  deriving Inhabited

/-- Complete compiled specification ready for native unboxed BFS execution. -/
structure TypedSpec where
  layout            : StateLayout
  inits             : Array ByteArray     -- Pre-encoded initial states (each length `layout.stride`)
  actions           : Array TAction       -- Grounded actions with precomputed `activeInvs`
  invConjuncts      : Array TInvConjunct  -- Split invariant conjuncts with `readMask`
  constraints       : Array TGuard        -- `CONSTRAINT` state predicates
  actionConstraints : Array TExpr         -- `ACTION_CONSTRAINT` (parent, child) predicates
  checkDeadlock     : Bool
  actionNames       : Array String
  maxLocals         : Nat := 4
  deriving Inhabited

-- ============================================================================
-- 3. Unboxed Evaluators (`evalTExpr`, `evalTGuard`, `applyTUpdate`)
-- ============================================================================

/-- TLC-exact integer floor division `a \div b` (rounds toward -∞, requires `b ≠ 0`). -/
@[inline] def tlcDivI64 (a b : Int64) : Int64 :=
  let ai := a.toInt
  let bi := b.toInt
  Int64.ofInt (Int.fdiv ai bi)

/-- TLC-exact integer modulus `a % b` (always in `0 .. b - 1` for `b > 0`). -/
@[inline] def tlcModI64 (a b : Int64) : Int64 :=
  let ai := a.toInt
  let bi := b.toInt
  Int64.ofInt (Int.fmod ai bi)

/-- `SmallSeq8` element mask check: checks every element `0..len-1` is in `allowedMask : BitSet64`. -/
@[inline] def checkSmallSeq8InMask (w : UInt64) (allowedMask : UInt64) : Bool :=
  let len := (w &&& 0xff).toNat
  let bs : BitSet64 := ⟨allowedMask⟩
  go w bs 0 len
where
  go (w : UInt64) (bs : BitSet64) (i len : Nat) : Bool :=
    if i < len then
      let elem := ((w >>> ((i + 1) * 8).toUInt64) &&& 0xff).toNat
      if bs.memNat elem then go w bs (i + 1) len else false
    else
      true
  termination_by len - i

/-- Evaluate a `TExpr` against `(curBuf, curOff)` (and optionally `(nextBuf, nextOff)`),
    returning `(value, ok)`. When `ok == false`, caller triggers clean `.deopt` fallback! -/
partial def evalTExpr (curBuf : ByteArray) (curOff : Nat)
    (nextBuf : ByteArray) (nextOff : Nat)
    (locals : Array UInt64) : TExpr → UInt64 × Bool
  | .constU64 v => (v, true)
  | .localVar idx => (locals.getD idx 0, true)
  | .readU8 off => ((curBuf.get! (curOff + off)).toUInt64, true)
  | .readU64 off => (readUInt64LE curBuf (curOff + off), true)
  | .readNextU8 off => ((nextBuf.get! (nextOff + off)).toUInt64, true)
  | .readNextU64 off => (readUInt64LE nextBuf (nextOff + off), true)
  | .readDenseU8 baseOff domSize idxExpr =>
    let (idxU, ok) := evalTExpr curBuf curOff nextBuf nextOff locals idxExpr
    if !ok then (0, false)
    else
      let idx := idxU.toNat
      if idx < domSize then ((curBuf.get! (curOff + baseOff + idx)).toUInt64, true)
      else (0, false)
  | .readDenseU64 baseOff domSize idxExpr =>
    let (idxU, ok) := evalTExpr curBuf curOff nextBuf nextOff locals idxExpr
    if !ok then (0, false)
    else
      let idx := idxU.toNat
      if idx < domSize then (readUInt64LE curBuf (curOff + baseOff + idx * 8), true)
      else (0, false)
  | .tableLookup idxExpr table =>
    let (idxU, ok) := evalTExpr curBuf curOff nextBuf nextOff locals idxExpr
    if !ok then (0, false)
    else
      let idx := idxU.toNat
      if idx < table.size then (table[idx]!, true) else (0, false)
  | .addI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((va.toInt64 + vb.toInt64).toUInt64, true)
  | .subI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((va.toInt64 - vb.toInt64).toUInt64, true)
  | .mulI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((va.toInt64 * vb.toInt64).toUInt64, true)
  | .divI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb || vb == 0 then (0, false)
      else ((tlcDivI64 va.toInt64 vb.toInt64).toUInt64, true)
  | .modI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      let bi := vb.toInt64
      if !okb || bi ≤ 0 then (0, false)
      else ((tlcModI64 va.toInt64 bi).toUInt64, true)
  | .negI64 a =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false) else ((-va.toInt64).toUInt64, true)
  | .eqU64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va == vb then 1 else 0, true)
  | .neU64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va != vb then 1 else 0, true)
  | .ltI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va.toInt64 < vb.toInt64 then 1 else 0, true)
  | .leI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va.toInt64 ≤ vb.toInt64 then 1 else 0, true)
  | .gtI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va.toInt64 > vb.toInt64 then 1 else 0, true)
  | .geI64 a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false) else (if va.toInt64 ≥ vb.toInt64 then 1 else 0, true)
  | .notBool a =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false) else (if va == 0 then 1 else 0, true)
  | .andBool a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else if va == 0 then (0, true)
    else evalTExpr curBuf curOff nextBuf nextOff locals b
  | .orBool a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else if va != 0 then (1, true)
    else evalTExpr curBuf curOff nextBuf nextOff locals b
  | .implBool a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else if va == 0 then (1, true)
    else evalTExpr curBuf curOff nextBuf nextOff locals b
  | .ite c t e =>
    let (vc, okc) := evalTExpr curBuf curOff nextBuf nextOff locals c
    if !okc then (0, false)
    else if vc != 0 then evalTExpr curBuf curOff nextBuf nextOff locals t
    else evalTExpr curBuf curOff nextBuf nextOff locals e
  | .bsSingleton elemExpr =>
    let (v, ok) := evalTExpr curBuf curOff nextBuf nextOff locals elemExpr
    if !ok || v ≥ 64 then (0, false)
    else ((BitSet64.singletonNat v.toNat).bits, true)
  | .bsMem elemExpr setExpr =>
    let (ve, oke) := evalTExpr curBuf curOff nextBuf nextOff locals elemExpr
    if !oke then (0, false)
    else
      let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals setExpr
      if !oks then (0, false)
      else (if (BitSet64.mk vs).memNat ve.toNat then 1 else 0, true)
  | .bsInsert setExpr elemExpr =>
    let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals setExpr
    if !oks then (0, false)
    else
      let (ve, oke) := evalTExpr curBuf curOff nextBuf nextOff locals elemExpr
      if !oke || ve ≥ 64 then (0, false)
      else (((BitSet64.mk vs).insertNat ve.toNat).bits, true)
  | .bsErase setExpr elemExpr =>
    let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals setExpr
    if !oks then (0, false)
    else
      let (ve, oke) := evalTExpr curBuf curOff nextBuf nextOff locals elemExpr
      if !oke then (0, false)
      else (((BitSet64.mk vs).eraseNat ve.toNat).bits, true)
  | .bsUnion a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((BitSet64.union ⟨va⟩ ⟨vb⟩).bits, true)
  | .bsInter a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((BitSet64.inter ⟨va⟩ ⟨vb⟩).bits, true)
  | .bsDiff a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else ((BitSet64.diff ⟨va⟩ ⟨vb⟩).bits, true)
  | .bsSubset a b =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else
      let (vb, okb) := evalTExpr curBuf curOff nextBuf nextOff locals b
      if !okb then (0, false)
      else (if BitSet64.isSubset ⟨va⟩ ⟨vb⟩ then 1 else 0, true)
  | .bsCard a =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else ((BitSet64.card ⟨va⟩).toUInt64, true)
  | .bsIsEmpty a =>
    let (va, oka) := evalTExpr curBuf curOff nextBuf nextOff locals a
    if !oka then (0, false)
    else (if BitSet64.isEmpty ⟨va⟩ then 1 else 0, true)
  | .seqLen s =>
    let (vs, ok) := evalTExpr curBuf curOff nextBuf nextOff locals s
    if !ok then (0, false) else (vs &&& 0xff, true)
  | .seqHead s =>
    let (vs, ok) := evalTExpr curBuf curOff nextBuf nextOff locals s
    if !ok || (vs &&& 0xff) == 0 then (0, false)
    else ((vs >>> 8) &&& 0xff, true)
  | .seqTail s =>
    let (vs, ok) := evalTExpr curBuf curOff nextBuf nextOff locals s
    let len := vs &&& 0xff
    if !ok || len == 0 then (0, false)
    else ((((vs >>> 16) <<< 8) ||| (len - 1)), true)
  | .seqAppend s elem =>
    let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals s
    if !oks then (0, false)
    else
      let (ve, oke) := evalTExpr curBuf curOff nextBuf nextOff locals elem
      let len := vs &&& 0xff
      if !oke || len ≥ 7 || ve ≥ 256 then (0, false)
      else
        let newLen := len + 1
        let shifted := ve <<< (newLen * 8)
        let w := (vs &&& (0xffffffffffffff00 : UInt64)) ||| newLen ||| shifted
        (w, true)
  | .seqAt s idx1 =>
    let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals s
    if !oks then (0, false)
    else
      let (vi, oki) := evalTExpr curBuf curOff nextBuf nextOff locals idx1
      let len := vs &&& 0xff
      if !oki || vi == 0 || vi > len then (0, false)
      else ((vs >>> (vi * 8)) &&& 0xff, true)
  | .seqAllInMask s allowedMask =>
    let (vs, oks) := evalTExpr curBuf curOff nextBuf nextOff locals s
    if !oks then (0, false)
    else (if checkSmallSeq8InMask vs allowedMask then 1 else 0, true)
  | .forallRange localIdx count body => Id.run do
    let mut loc := locals
    for i in [:count] do
      loc := loc.set! localIdx i.toUInt64
      let (v, ok) := evalTExpr curBuf curOff nextBuf nextOff loc body
      if !ok then return (0, false)
      if v == 0 then return (0, true)
    return (1, true)
  | .existsRange localIdx count body => Id.run do
    let mut loc := locals
    for i in [:count] do
      loc := loc.set! localIdx i.toUInt64
      let (v, ok) := evalTExpr curBuf curOff nextBuf nextOff loc body
      if !ok then return (0, false)
      if v != 0 then return (1, true)
    return (0, true)

/-- Ultra-fast guard / invariant-conjunct evaluation returning `UInt8`:
    `1` = true, `0` = false, `2` = deopt (runtime error / overflow).
    Using `UInt8` avoids any `Option`/`Prod` allocation in the hottest BFS loop! -/
partial def evalTGuard (buf : ByteArray) (baseOff : Nat) (locals : Array UInt64) : TGuard → UInt8
  | .constTrue => 1
  | .eqByte off v => if buf.get! (baseOff + off) == v then 1 else 0
  | .neByte off v => if buf.get! (baseOff + off) != v then 1 else 0
  | .ltByte off v => if buf.get! (baseOff + off) < v then 1 else 0
  | .leByte off v => if buf.get! (baseOff + off) ≤ v then 1 else 0
  | .eqU64 off v => if readUInt64LE buf (baseOff + off) == v then 1 else 0
  | .neU64 off v => if readUInt64LE buf (baseOff + off) != v then 1 else 0
  | .ltI64 off v => if (readUInt64LE buf (baseOff + off)).toInt64 < v then 1 else 0
  | .leI64 off v => if (readUInt64LE buf (baseOff + off)).toInt64 ≤ v then 1 else 0
  | .gtI64 off v => if (readUInt64LE buf (baseOff + off)).toInt64 > v then 1 else 0
  | .geI64 off v => if (readUInt64LE buf (baseOff + off)).toInt64 ≥ v then 1 else 0
  | .eqU64Slot offA offB =>
    if readUInt64LE buf (baseOff + offA) == readUInt64LE buf (baseOff + offB) then 1 else 0
  | .eqByteSlot offA offB =>
    if buf.get! (baseOff + offA) == buf.get! (baseOff + offB) then 1 else 0
  | .bitSet off mask =>
    if (readUInt64LE buf (baseOff + off) &&& mask) != 0 then 1 else 0
  | .bitClear off mask =>
    if (readUInt64LE buf (baseOff + off) &&& mask) == 0 then 1 else 0
  | .subsetMask off allowedMask =>
    if BitSet64.isSubset ⟨readUInt64LE buf (baseOff + off)⟩ ⟨allowedMask⟩ then 1 else 0
  | .seqNonEmpty off =>
    if readUInt64LE buf (baseOff + off) != 0 then 1 else 0
  | .seqLenLt off bound =>
    if (readUInt64LE buf (baseOff + off) &&& 0xff) < bound then 1 else 0
  | .seqLenLe off bound =>
    if (readUInt64LE buf (baseOff + off) &&& 0xff) ≤ bound then 1 else 0
  | .seqElemsInMask off allowedMask =>
    if checkSmallSeq8InMask (readUInt64LE buf (baseOff + off)) allowedMask then 1 else 0
  | .allBytesLt bOff len bound =>
    checkAllBytesLt buf (baseOff + bOff) 0 len bound
  | .allBytesInMask bOff len allowedMask =>
    checkAllBytesInMask buf (baseOff + bOff) 0 len ⟨allowedMask⟩
  | .allI64InRange bOff len lo hi =>
    checkAllI64InRange buf (baseOff + bOff) 0 len lo hi
  | .noPairBytes bOff len v1 v2 =>
    checkNoPairBytes buf (baseOff + bOff) 0 len v1 v2 false false
  | .notG g =>
    let r := evalTGuard buf baseOff locals g
    if r == 2 then 2 else if r == 0 then 1 else 0
  | .and2 a b =>
    let ra := evalTGuard buf baseOff locals a
    if ra == 1 then evalTGuard buf baseOff locals b else ra
  | .or2 a b =>
    let ra := evalTGuard buf baseOff locals a
    if ra == 0 then evalTGuard buf baseOff locals b else ra
  | .impl a b =>
    let ra := evalTGuard buf baseOff locals a
    if ra == 0 then 1 else if ra == 1 then evalTGuard buf baseOff locals b else 2
  | .allOf gs =>
    Id.run do
      for g in gs do
        let r := evalTGuard buf baseOff locals g
        if r != 1 then return r
      return 1
  | .expr e =>
    let (v, ok) := evalTExpr buf baseOff buf baseOff locals e
    if !ok then 2 else if v != 0 then 1 else 0
where
  checkAllBytesLt (buf : ByteArray) (start i n : Nat) (bound : UInt8) : UInt8 :=
    if i < n then
      if buf.get! (start + i) < bound then checkAllBytesLt buf start (i + 1) n bound else 0
    else 1
  checkAllBytesInMask (buf : ByteArray) (start i n : Nat) (bs : BitSet64) : UInt8 :=
    if i < n then
      if bs.memNat (buf.get! (start + i)).toNat then
        checkAllBytesInMask buf start (i + 1) n bs
      else 0
    else 1
  checkAllI64InRange (buf : ByteArray) (start i n : Nat) (lo hi : Int64) : UInt8 :=
    if i < n then
      let v := (readUInt64LE buf (start + i * 8)).toInt64
      if lo ≤ v && v ≤ hi then checkAllI64InRange buf start (i + 1) n lo hi else 0
    else 1
  /-- O(N) check that `v1` and `v2` do not BOTH occur in the byte array slice! -/
  checkNoPairBytes (buf : ByteArray) (start i n : Nat) (v1 v2 : UInt8)
      (seen1 seen2 : Bool) : UInt8 :=
    if i < n then
      let b := buf.get! (start + i)
      let s1 := seen1 || (b == v1)
      let s2 := seen2 || (b == v2)
      if s1 && s2 then 0 else checkNoPairBytes buf start (i + 1) n v1 v2 s1 s2
    else 1

/-- Check all guards in `guards` sequentially with short-circuiting (`1`=pass, `0`=fail, `2`=deopt). -/
@[inline] def evalGuards (buf : ByteArray) (baseOff : Nat) (locals : Array UInt64)
    (guards : Array TGuard) : UInt8 :=
  go 0 guards.size
where
  go (i n : Nat) : UInt8 :=
    if i < n then
      let r := evalTGuard buf baseOff locals guards[i]!
      if r == 1 then go (i + 1) n else r
    else
      1
  termination_by n - i

/-- Apply a single `TUpdate` to `childBuf` (reading source values from `parentBuf` at `parentOff`).
    Returns `(updatedChildBuf, ok)`; `ok == false` triggers clean `.deopt`! -/
def applyTUpdate (parentBuf : ByteArray) (parentOff : Nat)
    (childBuf : ByteArray) (locals : Array UInt64) : TUpdate → ByteArray × Bool
  | .setByteConst off v => (childBuf.set! off v, true)
  | .setU64Const off v => (writeUInt64LE childBuf off v, true)
  | .orU64Const off mask =>
    let cur := readUInt64LE parentBuf (parentOff + off)
    (writeUInt64LE childBuf off (cur ||| mask), true)
  | .andNotU64Const off mask =>
    let cur := readUInt64LE parentBuf (parentOff + off)
    (writeUInt64LE childBuf off (cur &&& ~~~mask), true)
  | .addI64Const off delta =>
    let cur := (readUInt64LE parentBuf (parentOff + off)).toInt64
    (writeUInt64LE childBuf off (cur + delta).toUInt64, true)
  | .condReplaceI64Range bOff len matchVal replVal =>
    (replaceI64Loop parentBuf (parentOff + bOff) childBuf bOff 0 len matchVal replVal.toUInt64, true)
  | .condReplaceByteRange bOff len matchVal replVal =>
    (replaceByteLoop parentBuf (parentOff + bOff) childBuf bOff 0 len matchVal replVal, true)
  | .seqAppendConst off elem =>
    let vs := readUInt64LE parentBuf (parentOff + off)
    let len := vs &&& 0xff
    if len ≥ 7 then (childBuf, false)
    else
      let newLen := len + 1
      let w := (vs &&& (0xffffffffffffff00 : UInt64)) ||| newLen ||| (elem.toUInt64 <<< (newLen * 8))
      (writeUInt64LE childBuf off w, true)
  | .seqAppendHead dstOff srcOff =>
    let src := readUInt64LE parentBuf (parentOff + srcOff)
    if (src &&& 0xff) == 0 then (childBuf, false)
    else
      let head := (src >>> 8) &&& 0xff
      let dst := readUInt64LE parentBuf (parentOff + dstOff)
      let dlen := dst &&& 0xff
      if dlen ≥ 7 then (childBuf, false)
      else
        let newLen := dlen + 1
        let w := (dst &&& (0xffffffffffffff00 : UInt64)) ||| newLen ||| (head <<< (newLen * 8))
        (writeUInt64LE childBuf dstOff w, true)
  | .seqTail off =>
    let vs := readUInt64LE parentBuf (parentOff + off)
    let len := vs &&& 0xff
    if len == 0 then (childBuf, false)
    else
      let w := ((vs >>> 16) <<< 8) ||| (len - 1)
      (writeUInt64LE childBuf off w, true)
  | .setByteExpr off e =>
    let (v, ok) := evalTExpr parentBuf parentOff childBuf 0 locals e
    if !ok || v ≥ 256 then (childBuf, false)
    else (childBuf.set! off v.toUInt8, true)
  | .setU64Expr off e =>
    let (v, ok) := evalTExpr parentBuf parentOff childBuf 0 locals e
    if !ok then (childBuf, false)
    else (writeUInt64LE childBuf off v, true)
  | .setDenseU8Expr bOff domSize idxExpr valExpr =>
    let (idxU, oki) := evalTExpr parentBuf parentOff childBuf 0 locals idxExpr
    if !oki then (childBuf, false)
    else
      let idx := idxU.toNat
      if idx ≥ domSize then (childBuf, false)
      else
        let (v, okv) := evalTExpr parentBuf parentOff childBuf 0 locals valExpr
        if !okv || v ≥ 256 then (childBuf, false)
        else (childBuf.set! (bOff + idx) v.toUInt8, true)
  | .setDenseI64Expr bOff domSize idxExpr valExpr =>
    let (idxU, oki) := evalTExpr parentBuf parentOff childBuf 0 locals idxExpr
    if !oki then (childBuf, false)
    else
      let idx := idxU.toNat
      if idx ≥ domSize then (childBuf, false)
      else
        let (v, okv) := evalTExpr parentBuf parentOff childBuf 0 locals valExpr
        if !okv then (childBuf, false)
        else (writeUInt64LE childBuf (bOff + idx * 8) v, true)
  | .setDenseBitSetExpr bOff domSize idxExpr valExpr =>
    let (idxU, oki) := evalTExpr parentBuf parentOff childBuf 0 locals idxExpr
    if !oki then (childBuf, false)
    else
      let idx := idxU.toNat
      if idx ≥ domSize then (childBuf, false)
      else
        let (v, okv) := evalTExpr parentBuf parentOff childBuf 0 locals valExpr
        if !okv then (childBuf, false)
        else (writeUInt64LE childBuf (bOff + idx * 8) v, true)
  | .setDenseU8All bOff domSize localIdx body =>
    fillDenseU8 parentBuf parentOff childBuf locals bOff localIdx 0 domSize body
  | .setDenseI64All bOff domSize localIdx body =>
    fillDenseI64 parentBuf parentOff childBuf locals bOff localIdx 0 domSize body
  | .setSmallSeqAppendExpr off elemExpr =>
    let (ve, oke) := evalTExpr parentBuf parentOff childBuf 0 locals elemExpr
    let vs := readUInt64LE parentBuf (parentOff + off)
    let len := vs &&& 0xff
    if !oke || len ≥ 7 || ve ≥ 256 then (childBuf, false)
    else
      let newLen := len + 1
      let w := (vs &&& (0xffffffffffffff00 : UInt64)) ||| newLen ||| (ve <<< (newLen * 8))
      (writeUInt64LE childBuf off w, true)
where
  replaceI64Loop (pBuf : ByteArray) (pStart : Nat) (cBuf : ByteArray) (cStart i n : Nat)
      (matchVal : Int64) (replU : UInt64) : ByteArray :=
    if i < n then
      let v := (readUInt64LE pBuf (pStart + i * 8)).toInt64
      let cBuf' := if v == matchVal then writeUInt64LE cBuf (cStart + i * 8) replU else cBuf
      replaceI64Loop pBuf pStart cBuf' cStart (i + 1) n matchVal replU
    else cBuf
  termination_by n - i
  replaceByteLoop (pBuf : ByteArray) (pStart : Nat) (cBuf : ByteArray) (cStart i n : Nat)
      (matchVal replVal : UInt8) : ByteArray :=
    if i < n then
      let v := pBuf.get! (pStart + i)
      let cBuf' := if v == matchVal then cBuf.set! (cStart + i) replVal else cBuf
      replaceByteLoop pBuf pStart cBuf' cStart (i + 1) n matchVal replVal
    else cBuf
  termination_by n - i
  fillDenseU8 (pBuf : ByteArray) (pOff : Nat) (cBuf : ByteArray) (locals : Array UInt64)
      (bOff localIdx i n : Nat) (body : TExpr) : ByteArray × Bool :=
    if i < n then
      let locals' := locals.set! localIdx i.toUInt64
      let (v, ok) := evalTExpr pBuf pOff cBuf 0 locals' body
      if !ok || v ≥ 256 then (cBuf, false)
      else fillDenseU8 pBuf pOff (cBuf.set! (bOff + i) v.toUInt8) locals' bOff localIdx (i + 1) n body
    else (cBuf, true)
  termination_by n - i
  fillDenseI64 (pBuf : ByteArray) (pOff : Nat) (cBuf : ByteArray) (locals : Array UInt64)
      (bOff localIdx i n : Nat) (body : TExpr) : ByteArray × Bool :=
    if i < n then
      let locals' := locals.set! localIdx i.toUInt64
      let (v, ok) := evalTExpr pBuf pOff cBuf 0 locals' body
      if !ok then (cBuf, false)
      else fillDenseI64 pBuf pOff (writeUInt64LE cBuf (bOff + i * 8) v) locals' bOff localIdx (i + 1) n body
    else (cBuf, true)
  termination_by n - i

/-- Apply all updates of an action sequentially onto `childBuf`. -/
@[inline] def applyUpdates (parentBuf : ByteArray) (parentOff : Nat)
    (childBuf : ByteArray) (locals : Array UInt64) (updates : Array TUpdate) : ByteArray × Bool :=
  go childBuf 0 updates.size
where
  go (cBuf : ByteArray) (i n : Nat) : ByteArray × Bool :=
    if i < n then
      let (cBuf', ok) := applyTUpdate parentBuf parentOff cBuf locals updates[i]!
      if ok then go cBuf' (i + 1) n else (cBuf', false)
    else
      (cBuf, true)
  termination_by n - i

-- ============================================================================
-- 4. Invariant & Constraint Checking (with Parent-Skip!)
-- ============================================================================

/-- Check ALL invariant conjuncts (used on initial states).
    Returns `0` = all pass, `1` = deopt, or `2 + idx` = conjunct `idx` violated! -/
@[inline] def checkAllInvs (spec : TypedSpec) (buf : ByteArray) (baseOff : Nat)
    (locals : Array UInt64) : Nat :=
  go 0 spec.invConjuncts.size
where
  go (i n : Nat) : Nat :=
    if i < n then
      let r := evalTGuard buf baseOff locals spec.invConjuncts[i]!.check
      if r == 1 then go (i + 1) n
      else if r == 2 then 1
      else 2 + i
    else 0
  termination_by n - i

/-- Check ONLY the precomputed `activeInvs` for a transition action!
    Directly justified by `Tla.Proofs.parent_skip_disjoint_sound`: every skipped
    conjunct has `readMask.disjoint action.writeMask = true` and already held on parent. -/
@[inline] def checkActiveInvs (spec : TypedSpec) (activeInvs : Array Nat)
    (buf : ByteArray) (baseOff : Nat) (locals : Array UInt64) : Nat :=
  go 0 activeInvs.size
where
  go (i n : Nat) : Nat :=
    if i < n then
      let invIdx := activeInvs[i]!
      let r := evalTGuard buf baseOff locals spec.invConjuncts[invIdx]!.check
      if r == 1 then go (i + 1) n
      else if r == 2 then 1
      else 2 + invIdx
    else 0
  termination_by n - i

/-- Check all `ACTION_CONSTRAINT`s on `(parent, child)` (`1`=pass, `0`=fail, `2`=deopt). -/
@[inline] def checkActionConstraints (spec : TypedSpec) (pBuf : ByteArray) (pOff : Nat)
    (cBuf : ByteArray) (cOff : Nat) (locals : Array UInt64) : UInt8 :=
  go 0 spec.actionConstraints.size
where
  go (i n : Nat) : UInt8 :=
    if i < n then
      let (v, ok) := evalTExpr pBuf pOff cBuf cOff locals spec.actionConstraints[i]!
      if !ok then 2
      else if v != 0 then go (i + 1) n
      else 0
    else 1
  termination_by n - i

/-- Precompute `activeInvs` for every action in `spec` using `Tla.Proofs.BitSet64.disjoint`. -/
def precomputeActiveInvs (spec : TypedSpec) : TypedSpec :=
  let actions' := spec.actions.map fun act =>
    let active := Id.run do
      let mut idxs : Array Nat := #[]
      for i in [:spec.invConjuncts.size] do
        let inv := spec.invConjuncts[i]!
        if !inv.readMask.disjoint act.writeMask then
          idxs := idxs.push i
      return idxs
    { act with activeInvs := active }
  { spec with actions := actions' }

-- ============================================================================
-- 5. Typed BFS Results & Fast Single-Threaded + Parallel MapReduce BFS
-- ============================================================================

/-- Outcome of running the compiled typed-tier BFS engine. -/
inductive TypedBfsStatus where
  | ok
  | invariantViolated (invName : String) (badState : ByteArray) (depth : Nat)
  | deadlock (deadState : ByteArray) (depth : Nat)
  | deopt (reason : String)
  deriving Inhabited

/-- Summary metrics & outcome of typed-tier BFS. -/
structure TypedBfsResult where
  status           : TypedBfsStatus
  generatedStates  : Nat
  distinctStates   : Nat
  initialGenerated : Nat
  initialDistinct  : Nat
  depth            : Nat
  /-- Decoded action-labeled counterexample trace (populated on violation). -/
  trace            : Array (Option String × Array TlaValue) := #[]
  deriving Inhabited

/-- Expand a single state `(pBuf, pOff)` and emit all generated children into callback-free
    packed buffers, checking constraints & active invariants along the way.
    Used by BOTH single-threaded BFS and parallel MapReduce map-workers! -/
private structure ExpandOutcome where
  generated : Nat
  hadSucc   : Bool
  violInv?  : Option String
  violState : ByteArray
  deopt?    : Option String

/-- Process a single generated candidate `cBuf` in single-threaded BFS using zero-allocation
    `FastFp63Set.probeIfAbsent` (on the ~88% already-seen states: ZERO writes, ZERO allocations!). -/
@[inline] private def processCandidateSingle
    (spec : TypedSpec) (stride : Nat)
    (pBuf : ByteArray) (pOff : Nat)
    (act : TAction) (cBuf : ByteArray) (locals : Array UInt64)
    (seen : FastFp63Set) (nextLevel : ByteArray) (generated : Nat) :
    FastFp63Set × ByteArray × Nat × Option String × Option String :=
  let generated := generated + 1
  let cOk := if spec.constraints.isEmpty then 1 else evalGuards cBuf 0 locals spec.constraints
  if cOk == 2 then
    (seen, nextLevel, generated, none, some "constraint evaluation deopt")
  else
    let acOk :=
      if cOk == 1 then
        if spec.actionConstraints.isEmpty then 1
        else checkActionConstraints spec pBuf pOff cBuf 0 locals
      else 0
    if acOk == 2 then
      (seen, nextLevel, generated, none, some "action constraint evaluation deopt")
    else if cOk == 1 && acOk == 1 then
      let fp64 := hashByteSlice64 cBuf 0 stride
      let fp63 := fp63OfUInt64 fp64
      let slot := seen.probeIfAbsent fp63
      if slot == seen.capU then
        (seen, nextLevel, generated, none, none)
      else
        let seen' := seen.insertAbsentAt slot fp63
        let invRes := checkActiveInvs spec act.activeInvs cBuf 0 locals
        if invRes == 1 then
          (seen', nextLevel, generated, none, some "invariant evaluation deopt")
        else if invRes ≥ 2 then
          let invName := spec.invConjuncts[invRes - 2]!.invName
          (seen', nextLevel, generated, some invName, none)
        else
          let nextLevel' := ByteArray.copySlice cBuf 0 nextLevel nextLevel.size stride false
          (seen', nextLevel', generated, none, none)
    else
      -- TLC still checks invariants on constrained-out candidates!
      let invRes := checkActiveInvs spec act.activeInvs cBuf 0 locals
      if invRes == 1 then
        (seen, nextLevel, generated, none, some "invariant evaluation deopt")
      else if invRes ≥ 2 then
        let invName := spec.invConjuncts[invRes - 2]!.invName
        (seen, nextLevel, generated, some invName, none)
      else
        (seen, nextLevel, generated, none, none)

/-- Expand all actions on state `(pBuf, pOff)` into a single-threaded `FastFp63Set` + `nextLevel`. -/
private def expandStateSingle
    (spec : TypedSpec) (stride : Nat)
    (pBuf : ByteArray) (pOff : Nat)
    (childBuf : ByteArray) (locals : Array UInt64)
    (seen : FastFp63Set) (nextLevel : ByteArray)
    (generated : Nat) :
    FastFp63Set × ByteArray × ByteArray × Nat × Bool × Option String × Option String := Id.run do
  let mut seen := seen
  let mut nextLevel := nextLevel
  let mut childBuf := childBuf
  let mut generated := generated
  let mut hadSucc := false
  for act in spec.actions do
    let gOk := evalGuards pBuf pOff locals act.guards
    if gOk == 0 then
      continue
    else if gOk == 2 then
      return (seen, nextLevel, childBuf, generated, hadSucc, none, some "guard evaluation deopt")
    childBuf := ByteArray.copySlice pBuf pOff childBuf 0 stride true
    let (cBuf, uOk) := applyUpdates pBuf pOff childBuf locals act.updates
    childBuf := cBuf
    if !uOk then
      return (seen, nextLevel, childBuf, generated, hadSucc, none, some "update overflow/deopt")
    match act.nonDet with
    | none =>
      hadSucc := true
      let (seen', nl', gen', v?, d?) :=
        processCandidateSingle spec stride pBuf pOff act childBuf locals seen nextLevel generated
      seen := seen'; nextLevel := nl'; generated := gen'
      if v?.isSome || d?.isSome then
        return (seen, nextLevel, childBuf, generated, hadSucc, v?, d?)
    | some (.byteChoices off vals) =>
      if !vals.isEmpty then hadSucc := true
      for v in vals do
        childBuf := childBuf.set! off v
        let (seen', nl', gen', v?, d?) :=
          processCandidateSingle spec stride pBuf pOff act childBuf locals seen nextLevel generated
        seen := seen'; nextLevel := nl'; generated := gen'
        if v?.isSome || d?.isSome then
          return (seen, nextLevel, childBuf, generated, hadSucc, v?, d?)
    | some (.u64Choices off vals) =>
      if !vals.isEmpty then hadSucc := true
      for v in vals do
        childBuf := writeUInt64LE childBuf off v
        let (seen', nl', gen', v?, d?) :=
          processCandidateSingle spec stride pBuf pOff act childBuf locals seen nextLevel generated
        seen := seen'; nextLevel := nl'; generated := gen'
        if v?.isSome || d?.isSome then
          return (seen, nextLevel, childBuf, generated, hadSucc, v?, d?)
    | some (.bitSetChoices off setExpr) =>
      let (sv, ok) := evalTExpr pBuf pOff childBuf 0 locals setExpr
      if !ok then
        return (seen, nextLevel, childBuf, generated, hadSucc, none, some "nondet bitset deopt")
      let bs : BitSet64 := ⟨sv⟩
      if !bs.isEmpty then hadSucc := true
      for bit in [:64] do
        if bs.memNat bit then
          childBuf := childBuf.set! off bit.toUInt8
          let (seen', nl', gen', v?, d?) :=
            processCandidateSingle spec stride pBuf pOff act childBuf locals seen nextLevel generated
          seen := seen'; nextLevel := nl'; generated := gen'
          if v?.isSome || d?.isSome then
            return (seen, nextLevel, childBuf, generated, hadSucc, v?, d?)
  return (seen, nextLevel, childBuf, generated, hadSucc, none, none)

/-- Reconstruct a shortest action-labeled counterexample trace up to `targetDepth`
    leading to `targetBytes` (only called on the rare violation path!). -/
def reconstructTypedTrace (spec : TypedSpec) (targetBytes : ByteArray) (targetDepth : Nat) :
    Array (Option String × Array TlaValue) := Id.run do
  let stride := spec.layout.stride
  let locals : Array UInt64 := Array.replicate (max 4 spec.maxLocals) 0
  let mut states : Array ByteArray := #[]
  let mut parents : Array Int := #[]
  let mut actions : Array (Option String) := #[]
  let mut seen := FastFp63Set.empty 12
  let mut curLevel : Array Nat := #[]
  for initBuf in spec.inits do
    if evalGuards initBuf 0 locals spec.constraints == 1 then
      let fp63 := fp63OfUInt64 (hashByteSlice64 initBuf 0 stride)
      let (seen', isNew) := seen.insert fp63
      seen := seen'
      if isNew then
        let idx := states.size
        states := states.push initBuf
        parents := parents.push (-1)
        actions := actions.push none
        if byteSliceEq initBuf 0 targetBytes 0 stride then
          return #[(none, spec.layout.decodeState initBuf 0)]
        curLevel := curLevel.push idx
  let mut depth := 1
  let mut childBuf := mkZeroBytes stride
  while !curLevel.isEmpty && depth < targetDepth do
    let mut nextLevel : Array Nat := #[]
    for parentIdx in curLevel do
      let pBuf := states[parentIdx]!
      for act in spec.actions do
        if evalGuards pBuf 0 locals act.guards == 1 then
          childBuf := ByteArray.copySlice pBuf 0 childBuf 0 stride true
          let (cBuf, uOk) := applyUpdates pBuf 0 childBuf locals act.updates
          childBuf := cBuf
          if uOk then
            let candidates : Array ByteArray :=
              match act.nonDet with
              | none => #[childBuf.extract 0 stride]
              | some (.byteChoices off vals) =>
                vals.map fun v => (childBuf.extract 0 stride).set! off v
              | some (.u64Choices off vals) =>
                vals.map fun v => writeUInt64LE (childBuf.extract 0 stride) off v
              | some (.bitSetChoices off setExpr) =>
                let (sv, ok) := evalTExpr pBuf 0 childBuf 0 locals setExpr
                if ok then
                  (BitSet64.mk sv).toFinList.toArray.map fun b =>
                    (childBuf.extract 0 stride).set! off b.val.toUInt8
                else #[]
            for cand in candidates do
              let cOk := evalGuards cand 0 locals spec.constraints == 1
              let acOk := spec.actionConstraints.isEmpty ||
                checkActionConstraints spec pBuf 0 cand 0 locals == 1
              if byteSliceEq cand 0 targetBytes 0 stride then
                -- Build full path from init -> parentIdx -> cand
                let mut rev : Array (Option String × Array TlaValue) :=
                  #[(some act.name, spec.layout.decodeState cand 0)]
                let mut cur : Int := parentIdx
                while cur >= 0 do
                  let ci := cur.toNat
                  rev := rev.push (actions[ci]!, spec.layout.decodeState states[ci]! 0)
                  cur := parents[ci]!
                return rev.reverse
              if cOk && acOk then
                let fp63 := fp63OfUInt64 (hashByteSlice64 cand 0 stride)
                let (seen', isNew) := seen.insert fp63
                seen := seen'
                if isNew then
                  let idx := states.size
                  states := states.push cand
                  parents := parents.push parentIdx
                  actions := actions.push (some act.name)
                  nextLevel := nextLevel.push idx
    curLevel := nextLevel
    depth := depth + 1
  return #[(none, spec.layout.decodeState targetBytes 0)]

/-- Single-threaded blazing-fast typed-tier BFS over `FastFp63Set` and contiguous `ByteArray`
    level buffers. Zero boxed `TlaValue` allocation in the entire search! -/
def runTypedBfsSingle (rawSpec : TypedSpec) : TypedBfsResult := Id.run do
  let spec := precomputeActiveInvs rawSpec
  let stride := spec.layout.stride
  let locals : Array UInt64 := Array.replicate (max 4 spec.maxLocals) 0
  let mut seen := FastFp63Set.empty 16
  let mut curLevel := ByteArray.emptyWithCapacity (stride * max 16 spec.inits.size)
  let mut generated : Nat := 0
  let mut initGen : Nat := 0
  let mut initDist : Nat := 0
  for initBuf in spec.inits do
    generated := generated + 1
    initGen := initGen + 1
    let cOk := evalGuards initBuf 0 locals spec.constraints
    if cOk == 2 then
      return { status := .deopt "init constraint deopt", generatedStates := generated,
               distinctStates := seen.size, initialGenerated := initGen,
               initialDistinct := initDist, depth := 0 }
    let isInModel := cOk == 1
    let mut isSeen := false
    if isInModel then
      let fp63 := fp63OfUInt64 (hashByteSlice64 initBuf 0 stride)
      let (seen', isNew) := seen.insert fp63
      seen := seen'
      isSeen := !isNew
      if isNew then
        initDist := initDist + 1
    if !isSeen then
      let invRes := checkAllInvs spec initBuf 0 locals
      if invRes == 1 then
        return { status := .deopt "init invariant deopt", generatedStates := generated,
                 distinctStates := seen.size, initialGenerated := initGen,
                 initialDistinct := initDist, depth := 1 }
      if invRes ≥ 2 then
        let invName := spec.invConjuncts[invRes - 2]!.invName
        let trace := #[(none, spec.layout.decodeState initBuf 0)]
        return { status := .invariantViolated invName initBuf 1,
                 generatedStates := generated, distinctStates := seen.size,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth := 1, trace }
      if isInModel then
        curLevel := ByteArray.copySlice initBuf 0 curLevel curLevel.size stride false
  if initDist == 0 then
    return { status := .ok, generatedStates := generated, distinctStates := 0,
             initialGenerated := initGen, initialDistinct := 0,
             depth := if initGen > 0 then 1 else 0 }
  let mut depth : Nat := 1
  let mut childBuf := mkZeroBytes stride
  while curLevel.size > 0 do
    let levelCount := curLevel.size / stride
    let mut nextLevel := ByteArray.emptyWithCapacity (stride * min (levelCount * 4) 65536)
    for i in [:levelCount] do
      let pOff := i * stride
      let (seen', nl', cBuf', gen', hadSucc, viol?, deopt?) :=
        expandStateSingle spec stride curLevel pOff childBuf locals seen nextLevel generated
      seen := seen'
      nextLevel := nl'
      childBuf := cBuf'
      generated := gen'
      match deopt? with
      | some reason =>
        return { status := .deopt reason, generatedStates := generated,
                 distinctStates := seen.size, initialGenerated := initGen,
                 initialDistinct := initDist, depth }
      | none => pure ()
      match viol? with
      | some invName =>
        let badBytes := childBuf.extract 0 stride
        let violDepth := depth + 1
        let trace := reconstructTypedTrace spec badBytes violDepth
        return { status := .invariantViolated invName badBytes violDepth,
                 generatedStates := generated, distinctStates := seen.size,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth := violDepth, trace }
      | none => pure ()
      if spec.checkDeadlock && !hadSucc then
        let deadBytes := curLevel.extract pOff (pOff + stride)
        let trace := reconstructTypedTrace spec deadBytes depth
        return { status := .deadlock deadBytes depth,
                 generatedStates := generated, distinctStates := seen.size,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth, trace }
    if nextLevel.size > 0 then
      depth := depth + 1
    curLevel := nextLevel
  return { status := .ok, generatedStates := generated, distinctStates := seen.size,
           initialGenerated := initGen, initialDistinct := initDist, depth }

-- ============================================================================
-- 6. Persistent-Worker BSP Sharded MapReduce Parallel BFS (`runTypedBfsParallel`)
-- ============================================================================
-- Key Lean 4 Runtime Insight (`lean_is_exclusive` requires ST `m_rc == 1`):
-- Any heap object crossing `Task.spawn` is permanently marked MT (`m_rc < 0`),
-- making `lean_is_exclusive` return `false` forever and forcing `Array.uset` to
-- copy the entire array on mutation. By keeping each worker's `FastFp63Set` shard,
-- `curLevel` frontier, L1 `recentCache`, and thread-local `TypedSpec` clone
-- permanently inside a persistent BSP worker thread across all BFS levels:
--   - ZERO hash-table array copies across all BFS depths (`m_rc == 1` forever!)
--   - ZERO per-level `Task.spawn` / thread creation overhead
--   - ZERO cross-thread `concatChunks` or re-slicing of frontiers
--   - ZERO atomic RC cache-line contention in the hot transition loop!

private partial def cloneTGuard : TGuard → TGuard
  | .constTrue => .constTrue
  | .eqByte o v => .eqByte o v
  | .neByte o v => .neByte o v
  | .ltByte o v => .ltByte o v
  | .leByte o v => .leByte o v
  | .eqU64 o v => .eqU64 o v
  | .neU64 o v => .neU64 o v
  | .ltI64 o v => .ltI64 o v
  | .leI64 o v => .leI64 o v
  | .gtI64 o v => .gtI64 o v
  | .geI64 o v => .geI64 o v
  | .eqU64Slot a b => .eqU64Slot a b
  | .eqByteSlot a b => .eqByteSlot a b
  | .bitSet o m => .bitSet o m
  | .bitClear o m => .bitClear o m
  | .subsetMask o m => .subsetMask o m
  | .seqNonEmpty o => .seqNonEmpty o
  | .seqLenLt o b => .seqLenLt o b
  | .seqLenLe o b => .seqLenLe o b
  | .seqElemsInMask o m => .seqElemsInMask o m
  | .allBytesLt o l b => .allBytesLt o l b
  | .allBytesInMask o l m => .allBytesInMask o l m
  | .allI64InRange o l lo hi => .allI64InRange o l lo hi
  | .noPairBytes o l v1 v2 => .noPairBytes o l v1 v2
  | .notG g => .notG (cloneTGuard g)
  | .and2 a b => .and2 (cloneTGuard a) (cloneTGuard b)
  | .or2 a b => .or2 (cloneTGuard a) (cloneTGuard b)
  | .impl a b => .impl (cloneTGuard a) (cloneTGuard b)
  | .allOf gs => .allOf (Array.ofFn (n := gs.size) fun i => cloneTGuard gs[i])
  | .expr e => .expr e

private def cloneTUpdate : TUpdate → TUpdate
  | .setByteConst o v => .setByteConst o v
  | .setU64Const o v => .setU64Const o v
  | .orU64Const o m => .orU64Const o m
  | .andNotU64Const o m => .andNotU64Const o m
  | .addI64Const o d => .addI64Const o d
  | .condReplaceI64Range o l m r => .condReplaceI64Range o l m r
  | .condReplaceByteRange o l m r => .condReplaceByteRange o l m r
  | .seqAppendConst o e => .seqAppendConst o e
  | .seqAppendHead d s => .seqAppendHead d s
  | .seqTail o => .seqTail o
  | .setByteExpr o e => .setByteExpr o e
  | .setU64Expr o e => .setU64Expr o e
  | .setDenseU8Expr o d i v => .setDenseU8Expr o d i v
  | .setDenseI64Expr o d i v => .setDenseI64Expr o d i v
  | .setDenseBitSetExpr o d i v => .setDenseBitSetExpr o d i v
  | .setDenseU8All o d l b => .setDenseU8All o d l b
  | .setDenseI64All o d l b => .setDenseI64All o d l b
  | .setSmallSeqAppendExpr o e => .setSmallSeqAppendExpr o e

private def cloneTNonDet : TNonDet → TNonDet
  | .byteChoices o vs => .byteChoices o (Array.ofFn (n := vs.size) fun i => vs[i])
  | .u64Choices o vs => .u64Choices o (Array.ofFn (n := vs.size) fun i => vs[i])
  | .bitSetChoices o e => .bitSetChoices o e

private def cloneTAction (a : TAction) : TAction :=
  { name       := a.name
    actionIdx  := a.actionIdx
    guards     := Array.ofFn (n := a.guards.size) fun i => cloneTGuard a.guards[i]
    updates    := Array.ofFn (n := a.updates.size) fun i => cloneTUpdate a.updates[i]
    nonDet     := a.nonDet.map cloneTNonDet
    writeMask  := a.writeMask
    activeInvs := Array.ofFn (n := a.activeInvs.size) fun i => a.activeInvs[i] }

/-- Clone hot-loop arrays/structures of `TypedSpec` into fresh single-threaded (`m_rc == 1`)
    allocations inside a worker thread, eliminating atomic RC cache-line bouncing across cores! -/
private def cloneTypedSpec (spec : TypedSpec) : TypedSpec :=
  { layout            := spec.layout
    inits             := #[]
    actions           := Array.ofFn (n := spec.actions.size) fun i => cloneTAction spec.actions[i]
    invConjuncts      := Array.ofFn (n := spec.invConjuncts.size) fun i =>
      let c := spec.invConjuncts[i]
      { invName := c.invName, readMask := c.readMask, check := cloneTGuard c.check }
    constraints       := Array.ofFn (n := spec.constraints.size) fun i => cloneTGuard spec.constraints[i]
    actionConstraints := Array.ofFn (n := spec.actionConstraints.size) fun i => spec.actionConstraints[i]
    checkDeadlock     := spec.checkDeadlock
    actionNames       := spec.actionNames
    maxLocals         := spec.maxLocals }

private structure BspRoundSlot where
  mailboxes : Array (IO.Ref (Array ShardBucket))
  hasWork   : Array (IO.Ref Bool)
  deoptRef  : IO.Ref (Option String)
  deadRef   : IO.Ref (Option ByteArray)
  violRef   : IO.Ref (Option (String × ByteArray))

private def BspRoundSlot.new (numWorkers : Nat) : IO BspRoundSlot := do
  let mut mbs : Array (IO.Ref (Array ShardBucket)) := Array.mkEmpty numWorkers
  let mut hw : Array (IO.Ref Bool) := Array.mkEmpty numWorkers
  for _ in [:numWorkers] do
    mbs := mbs.push (← IO.mkRef #[])
    hw := hw.push (← IO.mkRef false)
  return {
    mailboxes := mbs
    hasWork   := hw
    deoptRef  := ← IO.mkRef none
    deadRef   := ← IO.mkRef none
    violRef   := ← IO.mkRef none
  }

private structure BspWorkerOutcome where
  generated : Nat
  distinct  : Nat
  depth     : Nat
  deopt?    : Option String
  dead?     : Option ByteArray
  viol?     : Option (String × ByteArray)
  deriving Inhabited

private def dummyShardBucket : ShardBucket :=
  { fps := ByteArray.empty, states := ByteArray.empty, count := 0 }

/-- Zero-closure fast candidate emitter for a persistent BSP worker:
    - Own shard (`dest == myId`): probes ST `mySeen` directly (`m_rc == 1`, zero copies!)
    - Remote shard (`dest ≠ myId`): checks 512 KB L2 ST `recentCache` to filter ~80-90% of
      duplicates before pushing to `outBuckets[dest]`! -/
@[inline] private def emitBspCandidateFast
    (spec : TypedSpec) (stride myId shardBits shardMask : Nat)
    (act : TAction) (cb : ByteArray) (locals : Array UInt64)
    (seen : FastFp63Set) (nextLevel : ByteArray)
    (recentCache : Array Nat) (outBuckets : Array ShardBucket) :
    FastFp63Set × ByteArray × Array Nat × Array ShardBucket × Option String × Option String :=
  let fp64 := hashByteSlice64 cb 0 stride
  let fp63 := fp63OfUInt64 fp64
  let dest := ShardedFpSet.shardIndex shardBits shardMask fp64
  if dest == myId then
    let slot := seen.probeIfAbsent fp63
    if slot == seen.capU then
      (seen, nextLevel, recentCache, outBuckets, none, none)
    else
      let invRes := checkActiveInvs spec act.activeInvs cb 0 locals
      if invRes == 1 then
        (seen, nextLevel, recentCache, outBuckets, none, some "invariant deopt")
      else if invRes ≥ 2 then
        (seen, nextLevel, recentCache, outBuckets, some spec.invConjuncts[invRes - 2]!.invName, none)
      else
        let seen' := seen.insertAbsentAt slot fp63
        let nl' := ByteArray.copySlice cb 0 nextLevel nextLevel.size stride false
        (seen', nl', recentCache, outBuckets, none, none)
  else
    let cIdx := fp63 &&& 65535
    if fp63 != 0 && recentCache[cIdx]! == fp63 then
      (seen, nextLevel, recentCache, outBuckets, none, none)
    else
      let cache' := if fp63 != 0 then recentCache.set! cIdx fp63 else recentCache
      let b := outBuckets[dest]!
      let bks := outBuckets.set! dest dummyShardBucket
      let b' := b.push fp64 cb 0 stride
      (seen, nextLevel, cache', bks.set! dest b', none, none)

/-- Constraint-aware candidate emitter for persistent BSP workers when
    `CONSTRAINT` or `ACTION_CONSTRAINT` is present (exact TLC semantics). -/
@[inline] private def emitBspCandidateConstrained
    (spec : TypedSpec) (stride myId shardBits shardMask : Nat)
    (curLevel : ByteArray) (pOff : Nat) (act : TAction) (cb : ByteArray) (locals : Array UInt64)
    (seen : FastFp63Set) (nextLevel : ByteArray) (outBuckets : Array ShardBucket) :
    FastFp63Set × ByteArray × Array ShardBucket × Option String × Option String :=
  let cOk := if spec.constraints.isEmpty then 1 else evalGuards cb 0 locals spec.constraints
  if cOk == 2 then (seen, nextLevel, outBuckets, none, some "constraint deopt")
  else
    let acOk :=
      if cOk == 1 then
        if spec.actionConstraints.isEmpty then 1
        else checkActionConstraints spec curLevel pOff cb 0 locals
      else 0
    if acOk == 2 then (seen, nextLevel, outBuckets, none, some "action constraint deopt")
    else if cOk == 1 && acOk == 1 then
      let fp64 := hashByteSlice64 cb 0 stride
      let fp63 := fp63OfUInt64 fp64
      let dest := ShardedFpSet.shardIndex shardBits shardMask fp64
      if dest == myId then
        let slot := seen.probeIfAbsent fp63
        if slot == seen.capU then
          (seen, nextLevel, outBuckets, none, none)
        else
          let invRes := checkActiveInvs spec act.activeInvs cb 0 locals
          if invRes == 1 then
            (seen, nextLevel, outBuckets, none, some "invariant deopt")
          else if invRes ≥ 2 then
            (seen, nextLevel, outBuckets, some spec.invConjuncts[invRes - 2]!.invName, none)
          else
            let seen' := seen.insertAbsentAt slot fp63
            let nl' := ByteArray.copySlice cb 0 nextLevel nextLevel.size stride false
            (seen', nl', outBuckets, none, none)
      else
        let invRes := checkActiveInvs spec act.activeInvs cb 0 locals
        if invRes == 1 then
          (seen, nextLevel, outBuckets, none, some "invariant deopt")
        else if invRes ≥ 2 then
          (seen, nextLevel, outBuckets, some spec.invConjuncts[invRes - 2]!.invName, none)
        else
          let b := outBuckets[dest]!
          let bks := outBuckets.set! dest dummyShardBucket
          let b' := b.push fp64 cb 0 stride
          (seen, nextLevel, bks.set! dest b', none, none)
    else
      let invRes := checkActiveInvs spec act.activeInvs cb 0 locals
      if invRes == 1 then
        (seen, nextLevel, outBuckets, none, some "invariant deopt")
      else if invRes ≥ 2 then
        (seen, nextLevel, outBuckets, some spec.invConjuncts[invRes - 2]!.invName, none)
      else
        (seen, nextLevel, outBuckets, none, none)

/-- Expand one parent state at `(curLevel, pOff)` inside a persistent BSP worker. -/
private def expandBspParent
    (spec : TypedSpec) (stride myId shardBits shardMask : Nat) (fastNoConstraints : Bool)
    (curLevel : ByteArray) (pOff : Nat) (childBuf : ByteArray) (locals : Array UInt64)
    (seen : FastFp63Set) (nextLevel : ByteArray)
    (recentCache : Array Nat) (outBuckets : Array ShardBucket) (generated : Nat) :
    FastFp63Set × ByteArray × ByteArray × Array Nat × Array ShardBucket × Nat × Bool × Option String × Option String := Id.run do
  let mut seen := seen
  let mut nextLevel := nextLevel
  let mut childBuf := childBuf
  let mut recentCache := recentCache
  let mut outBuckets := outBuckets
  let mut generated := generated
  let mut hadSucc := false
  for act in spec.actions do
    let gOk := evalGuards curLevel pOff locals act.guards
    if gOk == 0 then
      continue
    else if gOk == 2 then
      return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, none, some "guard deopt")
    childBuf := ByteArray.copySlice curLevel pOff childBuf 0 stride true
    let (cBuf, uOk) := applyUpdates curLevel pOff childBuf locals act.updates
    childBuf := cBuf
    if !uOk then
      return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, none, some "update deopt")
    match act.nonDet with
    | none =>
      hadSucc := true
      generated := generated + 1
      if fastNoConstraints then
        let (s', nl', rc', bks', v?, d?) :=
          emitBspCandidateFast spec stride myId shardBits shardMask act childBuf locals seen nextLevel recentCache outBuckets
        seen := s'; nextLevel := nl'; recentCache := rc'; outBuckets := bks'
        if v?.isSome || d?.isSome then
          return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
      else
        let (s', nl', bks', v?, d?) :=
          emitBspCandidateConstrained spec stride myId shardBits shardMask curLevel pOff act childBuf locals seen nextLevel outBuckets
        seen := s'; nextLevel := nl'; outBuckets := bks'
        if v?.isSome || d?.isSome then
          return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
    | some (.byteChoices off vals) =>
      if !vals.isEmpty then hadSucc := true
      for v in vals do
        childBuf := childBuf.set! off v
        generated := generated + 1
        if fastNoConstraints then
          let (s', nl', rc', bks', v?, d?) :=
            emitBspCandidateFast spec stride myId shardBits shardMask act childBuf locals seen nextLevel recentCache outBuckets
          seen := s'; nextLevel := nl'; recentCache := rc'; outBuckets := bks'
          if v?.isSome || d?.isSome then
            return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
        else
          let (s', nl', bks', v?, d?) :=
            emitBspCandidateConstrained spec stride myId shardBits shardMask curLevel pOff act childBuf locals seen nextLevel outBuckets
          seen := s'; nextLevel := nl'; outBuckets := bks'
          if v?.isSome || d?.isSome then
            return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
    | some (.u64Choices off vals) =>
      if !vals.isEmpty then hadSucc := true
      for v in vals do
        childBuf := writeUInt64LE childBuf off v
        generated := generated + 1
        if fastNoConstraints then
          let (s', nl', rc', bks', v?, d?) :=
            emitBspCandidateFast spec stride myId shardBits shardMask act childBuf locals seen nextLevel recentCache outBuckets
          seen := s'; nextLevel := nl'; recentCache := rc'; outBuckets := bks'
          if v?.isSome || d?.isSome then
            return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
        else
          let (s', nl', bks', v?, d?) :=
            emitBspCandidateConstrained spec stride myId shardBits shardMask curLevel pOff act childBuf locals seen nextLevel outBuckets
          seen := s'; nextLevel := nl'; outBuckets := bks'
          if v?.isSome || d?.isSome then
            return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
    | some (.bitSetChoices off setExpr) =>
      let (sv, ok) := evalTExpr curLevel pOff childBuf 0 locals setExpr
      if !ok then
        return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, none, some "nondet bitset deopt")
      let bs : BitSet64 := ⟨sv⟩
      if !bs.isEmpty then hadSucc := true
      for bit in [:64] do
        if bs.memNat bit then
          childBuf := childBuf.set! off bit.toUInt8
          generated := generated + 1
          if fastNoConstraints then
            let (s', nl', rc', bks', v?, d?) :=
              emitBspCandidateFast spec stride myId shardBits shardMask act childBuf locals seen nextLevel recentCache outBuckets
            seen := s'; nextLevel := nl'; recentCache := rc'; outBuckets := bks'
            if v?.isSome || d?.isSome then
              return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
          else
            let (s', nl', bks', v?, d?) :=
              emitBspCandidateConstrained spec stride myId shardBits shardMask curLevel pOff act childBuf locals seen nextLevel outBuckets
            seen := s'; nextLevel := nl'; outBuckets := bks'
            if v?.isSome || d?.isSome then
              return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, v?, d?)
  return (seen, nextLevel, childBuf, recentCache, outBuckets, generated, hadSucc, none, none)

/-- Reduce incoming bucket `(fps, states)` into thread-local ST `seen` + `nextLevel`.
    Checks `checkAllInvs` ONLY on newly inserted states when `fastNoConstraints == true`! -/
private def reduceIncomingBucket
    (spec : TypedSpec) (stride : Nat) (fastNoConstraints : Bool) (locals : Array UInt64)
    (b : ShardBucket) (seen : FastFp63Set) (nextLevel : ByteArray) :
    FastFp63Set × ByteArray × Option (String × ByteArray) × Option String := Id.run do
  let mut seen := seen
  let mut nextLevel := nextLevel
  let n := b.count
  for i in [:n] do
    let fp63 := fp63OfUInt64 (readUInt64LE b.fps (i * 8))
    let slot := seen.probeIfAbsent fp63
    if slot != seen.capU then
      let stOff := i * stride
      if fastNoConstraints then
        let invRes := checkAllInvs spec b.states stOff locals
        if invRes == 1 then
          return (seen, nextLevel, none, some "invariant deopt")
        else if invRes ≥ 2 then
          let invName := spec.invConjuncts[invRes - 2]!.invName
          return (seen, nextLevel, some (invName, b.states.extract stOff (stOff + stride)), none)
      seen := seen.insertAbsentAt slot fp63
      nextLevel := ByteArray.copySlice b.states stOff nextLevel nextLevel.size stride false
  return (seen, nextLevel, none, none)

/-- Persistent BSP worker loop for shard `myId ∈ 0..numWorkers-1`.
    All mutable state (`mySpec`, `mySeen`, `myCurLevel`, `myCache`, `childBuf`) stays
    100% single-threaded (`m_rc == 1`) for the entire BFS! -/
private def runBspWorker
    (sharedSpec : TypedSpec) (myId numWorkers shardBits shardMask : Nat)
    (initSlice : ByteArray) (barrier : Std.Barrier)
    (slot0 slot1 : BspRoundSlot) : IO BspWorkerOutcome := do
  let mySpec := cloneTypedSpec sharedSpec
  let stride := mySpec.layout.stride
  let fastNoConstraints := mySpec.constraints.isEmpty && mySpec.actionConstraints.isEmpty
  let locals : Array UInt64 := Array.replicate (max 4 mySpec.maxLocals) 0
  let mut mySeen := FastFp63Set.empty 13  -- 8192 initial slots, ST m_rc == 1 forever!
  let mut myCurLevel := ByteArray.emptyWithCapacity (max (stride * 16) initSlice.size)
  let initCount := initSlice.size / stride
  for i in [:initCount] do
    let off := i * stride
    let fp63 := fp63OfUInt64 (hashByteSlice64 initSlice off stride)
    let (s', _) := mySeen.insert fp63
    mySeen := s'
    myCurLevel := ByteArray.copySlice initSlice off myCurLevel myCurLevel.size stride false
  let mut myCache : Array Nat := Array.replicate 65536 0
  let mut childBuf := mkZeroBytes stride
  let mut myGenerated : Nat := 0
  let mut depth : Nat := 1
  while true do
    let curSlot := if depth % 2 == 1 then slot0 else slot1
    let prevSlot := if depth % 2 == 1 then slot1 else slot0
    let levelCount := myCurLevel.size / stride
    let initCap := max 8 (levelCount / numWorkers)
    let mut outBuckets : Array ShardBucket :=
      Array.ofFn (n := numWorkers) fun _ => ShardBucket.empty stride initCap
    let mut myNextLevel := ByteArray.emptyWithCapacity (stride * min (max 16 (levelCount * 2)) 32768)
    let mut localDeopt : Option String := none
    let mut localDead : Option ByteArray := none
    let mut localViol : Option (String × ByteArray) := none
    -- Stage 1: MAP (100% ST local expansion)
    for i in [:levelCount] do
      let pOff := i * stride
      let (s', nl', cBuf', rc', bks', gen', hadSucc, viol?, deopt?) :=
        expandBspParent mySpec stride myId shardBits shardMask fastNoConstraints
          myCurLevel pOff childBuf locals mySeen myNextLevel myCache outBuckets myGenerated
      mySeen := s'; myNextLevel := nl'; childBuf := cBuf'
      myCache := rc'; outBuckets := bks'; myGenerated := gen'
      if let some r := deopt? then
        localDeopt := some r; break
      if let some invName := viol? then
        localViol := some (invName, childBuf.extract 0 stride); break
      if mySpec.checkDeadlock && !hadSucc then
        localDead := some (myCurLevel.extract pOff (pOff + stride)); break
    -- Publish outgoing buckets & any MAP errors to `curSlot`
    if let some r := localDeopt then
      curSlot.deoptRef.modify fun cur => cur.orElse fun _ => some r
    if let some d := localDead then
      curSlot.deadRef.modify fun cur => cur.orElse fun _ => some d
    if let some v := localViol then
      curSlot.violRef.modify fun cur => cur.orElse fun _ => some v
    if let some mb := curSlot.mailboxes[myId]? then
      mb.set outBuckets
    -- Barrier 1: all workers finished MAP & published `curSlot` (and finished reading `prevSlot`!)
    let _ ← barrier.wait
    -- Clean `prevSlot` safely now that all workers passed Barrier 1
    if let some mb := prevSlot.mailboxes[myId]? then
      mb.set #[]
    if let some hw := prevSlot.hasWork[myId]? then
      hw.set false
    if myId == 0 then
      prevSlot.deoptRef.set none
      prevSlot.deadRef.set none
      prevSlot.violRef.set none
    -- Check if MAP already hit a stop condition before doing REDUCE
    let mapDeopt ← curSlot.deoptRef.get
    let mapDead ← curSlot.deadRef.get
    if mapDeopt.isNone && mapDead.isNone then
      -- Stage 2: REDUCE (100% ST local `mySeen` & `myNextLevel`, zero hash-table copies!)
      let mut redDeopt : Option String := none
      let mut redViol : Option (String × ByteArray) := none
      for src in [:numWorkers] do
        if src != myId then
          if let some mb := curSlot.mailboxes[src]? then
            let srcBuckets ← mb.get
            if myId < srcBuckets.size then
              let b := srcBuckets[myId]!
              if b.count > 0 then
                let (s', nl', v?, d?) :=
                  reduceIncomingBucket mySpec stride fastNoConstraints locals b mySeen myNextLevel
                mySeen := s'; myNextLevel := nl'
                if let some r := d? then redDeopt := some r; break
                if let some v := v? then redViol := some v; break
      if let some r := redDeopt then
        curSlot.deoptRef.modify fun cur => cur.orElse fun _ => some r
      if let some v := redViol then
        curSlot.violRef.modify fun cur => cur.orElse fun _ => some v
    if let some hw := curSlot.hasWork[myId]? then
      hw.set (myNextLevel.size > 0)
    -- Barrier 2: all workers finished REDUCE & updated `curSlot`
    let _ ← barrier.wait
    -- Inspect global stop / continuation snapshot from `curSlot` (immutable until next Barrier 1!)
    let gDeopt ← curSlot.deoptRef.get
    let gDead ← curSlot.deadRef.get
    let gViol ← curSlot.violRef.get
    if gDeopt.isSome || gDead.isSome || gViol.isSome then
      return { generated := myGenerated, distinct := mySeen.size, depth,
               deopt? := gDeopt, dead? := gDead, viol? := gViol }
    let mut anyWork := false
    for w in [:numWorkers] do
      if let some hw := curSlot.hasWork[w]? then
        if (← hw.get) then
          anyWork := true
          break
    if !anyWork then
      return { generated := myGenerated, distinct := mySeen.size, depth,
               deopt? := none, dead? := none, viol? := none }
    depth := depth + 1
    myCurLevel := myNextLevel
  return { generated := myGenerated, distinct := mySeen.size, depth,
           deopt? := none, dead? := none, viol? := none }

/-- Compute power-of-2 shard bits for `numWorkers` (`2→1`, `4→2`, `8→3`, `16→4`). -/
private def workerShardBits (numWorkers : Nat) : Nat :=
  if numWorkers ≥ 16 then 4
  else if numWorkers ≥ 8 then 3
  else if numWorkers ≥ 4 then 2
  else 1

/-- Persistent-Worker BSP Sharded MapReduce Parallel BFS across `numWorkers` cores!
    - When `numWorkers ≤ 1`, runs `runTypedBfsSingle` directly with zero thread overhead.
    - When `numWorkers ≥ 2`, spawns `W - 1` persistent dedicated worker threads ONCE
      (with worker 0 running on the main thread) where each worker owns its own ST
      (`m_rc == 1`) `FastFp63Set`, frontier, L1 `recentCache`, and `TypedSpec` clone. -/
def runTypedBfsParallel (rawSpec : TypedSpec) (numWorkers : Nat) : IO TypedBfsResult := do
  if numWorkers ≤ 1 then
    return runTypedBfsSingle rawSpec
  let spec := precomputeActiveInvs rawSpec
  let stride := spec.layout.stride
  let locals : Array UInt64 := Array.replicate (max 4 spec.maxLocals) 0
  let shardBits := workerShardBits numWorkers
  let wCount := 1 <<< shardBits
  let shardMask := wCount - 1
  -- Evaluate, constrain, dedup, and invariant-check initial states on main thread
  let mut initSeen := FastFp63Set.empty 10
  let mut initSlices : Array ByteArray := Array.replicate wCount ByteArray.empty
  let mut initGen : Nat := 0
  let mut initDist : Nat := 0
  for initBuf in spec.inits do
    initGen := initGen + 1
    let cOk := if spec.constraints.isEmpty then 1 else evalGuards initBuf 0 locals spec.constraints
    if cOk == 2 then
      return { status := .deopt "init constraint deopt", generatedStates := initGen,
               distinctStates := initDist, initialGenerated := initGen,
               initialDistinct := initDist, depth := 0 }
    let isInModel := cOk == 1
    let mut isSeen := false
    let mut fp64 : UInt64 := 0
    if isInModel then
      fp64 := hashByteSlice64 initBuf 0 stride
      let fp63 := fp63OfUInt64 fp64
      let (s', isNew) := initSeen.insert fp63
      initSeen := s'
      isSeen := !isNew
      if isNew then initDist := initDist + 1
    if !isSeen then
      let invRes := checkAllInvs spec initBuf 0 locals
      if invRes == 1 then
        return { status := .deopt "init invariant deopt", generatedStates := initGen,
                 distinctStates := initDist, initialGenerated := initGen,
                 initialDistinct := initDist, depth := 1 }
      if invRes ≥ 2 then
        let invName := spec.invConjuncts[invRes - 2]!.invName
        let trace := #[(none, spec.layout.decodeState initBuf 0)]
        return { status := .invariantViolated invName initBuf 1,
                 generatedStates := initGen, distinctStates := initDist,
                 initialGenerated := initGen, initialDistinct := initDist,
                 depth := 1, trace }
      if isInModel then
        let dest := ShardedFpSet.shardIndex shardBits shardMask fp64
        let sl := initSlices[dest]!
        let initSlices' := initSlices.set! dest ByteArray.empty
        let sl' := ByteArray.copySlice initBuf 0 sl sl.size stride false
        initSlices := initSlices'.set! dest sl'
  if initDist == 0 then
    return { status := .ok, generatedStates := initGen, distinctStates := 0,
             initialGenerated := initGen, initialDistinct := 0,
             depth := if initGen > 0 then 1 else 0 }
  -- Spawn W - 1 persistent dedicated worker threads ONCE; run worker 0 on current thread!
  let barrier ← Std.Barrier.new wCount
  let slot0 ← BspRoundSlot.new wCount
  let slot1 ← BspRoundSlot.new wCount
  let mut tasks : Array (Task (Except IO.Error BspWorkerOutcome)) := Array.mkEmpty (wCount - 1)
  for w in [1:wCount] do
    let slice := initSlices[w]!
    let t ← IO.asTask (prio := .dedicated) do
      runBspWorker spec w wCount shardBits shardMask slice barrier slot0 slot1
    tasks := tasks.push t
  let out0 ← runBspWorker spec 0 wCount shardBits shardMask initSlices[0]! barrier slot0 slot1
  let mut totalGen := initGen + out0.generated
  let mut totalDist := out0.distinct
  let finalDepth := out0.depth
  for t in tasks do
    let out ← IO.ofExcept t.get
    totalGen := totalGen + out.generated
    totalDist := totalDist + out.distinct
  if let some reason := out0.deopt? then
    return { status := .deopt reason, generatedStates := totalGen,
             distinctStates := totalDist, initialGenerated := initGen,
             initialDistinct := initDist, depth := finalDepth }
  if let some deadBytes := out0.dead? then
    let trace := reconstructTypedTrace spec deadBytes finalDepth
    return { status := .deadlock deadBytes finalDepth,
             generatedStates := totalGen, distinctStates := totalDist,
             initialGenerated := initGen, initialDistinct := initDist,
             depth := finalDepth, trace }
  if let some (invName, badBytes) := out0.viol? then
    let violDepth := finalDepth + 1
    let trace := reconstructTypedTrace spec badBytes violDepth
    return { status := .invariantViolated invName badBytes violDepth,
             generatedStates := totalGen, distinctStates := totalDist,
             initialGenerated := initGen, initialDistinct := initDist,
             depth := violDepth, trace }
  return { status := .ok, generatedStates := totalGen, distinctStates := totalDist,
           initialGenerated := initGen, initialDistinct := initDist, depth := finalDepth }

end Tla.Engine
