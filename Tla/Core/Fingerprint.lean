import Tla.Core.Value

/-!
# TLA+ State Hashing & Fingerprinting (`Tla.Core.Fingerprint`)

Provides three complementary hashing / fingerprinting layers:
1. **Fast 64-bit SplitMix64/FNV-1a hashing** (`hashValue`, `hashState`) for high-throughput
   model checking and open-addressing fingerprint tables.
2. **Veil's 63-bit unboxed tagged-scalar `Nat` fingerprint** (`fp63`, `fp63State`) so visited
   sets and parent maps store unboxed immediate scalars (`lean_box`) with zero heap boxing.
3. **Bit-exact TLC `FP64` Rabin polynomial fingerprinting** over all 131 irreducible degree-64
   polynomials (`-fp 0..130`) with 4-way slice-by-4 lookup tables for `TLCFP`, DOT node IDs,
   and exact TLC collision statistics parity.
-/

namespace Tla.Core

open TlaValue

/-! ### 1. Fast 64-bit State Hashing & Veil's 63-bit Tagged-Scalar Fingerprint -/

/-- Fast monomorphic 64-bit state hash over a flat variable-slot array. -/
def hashState (state : Array TlaValue) : UInt64 :=
  let rec go (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < state.size then
      go (i + 1) (hashCombine acc (hashValue state[i]))
    else
      splitMix64 acc
  termination_by state.size - i
  go 0 (hashCombine fnv1aOffset state.size.toUInt64)

/-- Veil's 63-bit unboxed tagged-scalar `Nat` fingerprint.
    Always satisfies `fp63 h < 2^63`, avoiding heap boxing of `UInt64` in polymorphic
    `Std.HashMap` / `Std.HashSet` / `Array`. -/
@[inline] def fp63 (h : UInt64) : Nat :=
  (h &&& 0x7fffffffffffffff).toNat

/-- Convenience: 63-bit tagged-scalar fingerprint of a full state vector. -/
@[inline] def fp63State (state : Array TlaValue) : Nat :=
  fp63 (hashState state)

/-! ### 2. Bit-Exact TLC `FP64` Rabin Polynomial Fingerprinting (`-fp 0..130`) -/

/-- TLC's 131 irreducible degree-64 polynomials (`FP64.Polys`, selected via `-fp 0..130`). -/
def fp64Polynomials : Array UInt64 := #[
  0x911498ae0e66bad6, 0xda8a0ba66dae0181, 0xc02f176b8f268d9f, 0xd617bb1220fc7812,
  0xc6fd951ad34f9f74, 0xdd1897bd991704d4, 0xf5394c541cbfd343, 0xb1dded37b5c7b8f7,
  0xb713ff61039dc632, 0xdfb340cb2fb03d43, 0xbc3e7e4c5ecb76a3, 0xdbb4b1349cd7058a,
  0xf53e9dcb9e915cdf, 0xca5f58e90dd01848, 0x80e7ff4406891aa1, 0xab541bf881fa8571,
  0xbf274e07ac5499d5, 0x939b1ea933040a4e, 0xb791a595448d75b1, 0x8bf88d6ef85563a2,
  0xecb33ec339513a53, 0xfa2d3e722db5208a, 0xb4e2058aac479d24, 0xafbd6474e7213b82,
  0x98c1694d14ffaeef, 0xe188fb5c0a125e24, 0xfa71cc3865487d80, 0x891135f7c1c94569,
  0xcf77cdd16d22e3e6, 0xeb5e3a1d2e2bb4b5, 0x92f7f5b69cd00c55, 0xa9fbbe40ca3b9ae9,
  0x84a7b33d85295bde, 0xebd4680dbb6fdee2, 0xa31fc46a0583b4d0, 0xa792c94f15de3e49,
  0xd9d60a9feff4521a, 0x9227ba31dfdda04b, 0xfb4c89c607ce162d, 0xa89b3b2e01479cc0,
  0xb35a0c2a28b89f7d, 0x91d0b700b99d9ec2, 0xf0646bbda05020b0, 0xcb5d5f63ce043056,
  0xd276b6a04f42a1b8, 0xbc1a7a7dbfeb47a3, 0xe138acff7a963036, 0xed860223c1557ee7,
  0x9b2491e980150ab6, 0xe7e03dd8a5b4e59e, 0xaaa3f5eac516783c, 0xfe78cc267a724180,
  0xc22519a21edfac64, 0xcdb2941933fec60f, 0xc5f485551ef38aa1, 0xa19293d250bd3335,
  0xa4d4c215a50b7afe, 0xc1155176406a5070, 0xecadaa8200e123ec, 0xbacfe629d58b2f08,
  0xded991082148cb42, 0x9a0ccbe5deaa88db, 0x9a83246f342061bb, 0xb71482842297ab05,
  0xf2407eeb997592bd, 0xb7b43d4b5c4c4bcc, 0xb339a2568221ffe7, 0xdb4b6b379446ef9e,
  0xe43c205bb5c0b2b6, 0xe8e1d141f19d6db0, 0xd19e8710a4ea1c86, 0x9704cecfa8d6d07b,
  0xb0a35716162c3f26, 0xa2a68c0cf56390ac, 0xe4a74bc601c95b46, 0xe668fff675595e56,
  0xe0ea77ebe06fabbb, 0xa8bb94f585279523, 0xbeb667b42b684f21, 0xd7b65410189e28af,
  0x85722037beffc5b9, 0xe7e7c5f773426204, 0xa5fd0cc8e060c6f4, 0xb8f91ee9065dcf95,
  0xb4047008040f8b50, 0xecb9ab6291c8cfcc, 0xe08bb9b70caad6df, 0xd6e086a301d95d56,
  0xf6a808f5f3fb9da3, 0xfa74b8a8ef86fbc5, 0xa0b6b33ba9e6381c, 0x8c78703427873dbb,
  0xc5516ea423011021, 0xb075cce8528ae7e2, 0x92e4a37979e2b13b, 0xafc9ab000ed81026,
  0xf1873f2a861a518a, 0xf885d6b35770192c, 0xd2a82f27f71f5f7e, 0xd5e7a4dd8beb2d9f,
  0xbab9e7e65dc23e0f, 0xd5fc877c0bdf5b85, 0xab428169b9f31c02, 0xb7b1351f9266d3ea,
  0xfad564914328f635, 0x9623ecb1000db9bd, 0x88d371ec6644c892, 0xd0a71270573e271c,
  0xbd200d763f9d81b4, 0x8484fd96374bf2ea, 0xe0d0810749432294, 0x8ebe9dadc88658ba,
  0xf6268c58993ae542, 0xd6cc88fed0d359c9, 0xbcaddb8d40a16690, 0x92817c6db421cbf6,
  0xac63721120a371b5, 0xd6cc137fdced0820, 0xf1c5fbaebb617bd7, 0xac35d78c765237a5,
  0xbd0a471fa9a23116, 0x943a7031b946a5ae, 0xe4e83520cb1aaebb, 0xe92a4b73246dd124,
  0xafc1e070787c4c86, 0xdfe84d42cf06286b, 0x8b29ec962e4b964b, 0x807eb5de812ede0f,
  0xa3cd71299c8b3bfd, 0x845b8031ef886f35, 0x91f5a5fa9c5515a5
]

/-- Precomputed 4-way slice-by-4 tables for TLC FP64 polynomial fingerprinting. -/
structure FP64Table where
  poly : UInt64
  slice0 : Array UInt64
  slice1 : Array UInt64
  slice2 : Array UInt64
  slice3 : Array UInt64
  deriving Inhabited

namespace FP64Table

/-- Build slice-by-4 lookup tables for a given irreducible degree-64 polynomial. -/
def ofPoly (poly : UInt64) : FP64Table := Id.run do
  -- Compute powers[0..71]: powers[0] = 1 << 63, powers[k+1] = (p >> 1) ^ ((p & 1) * poly)
  let mut powers : Array UInt64 := Array.mkEmpty 72
  let mut p : UInt64 := (1 : UInt64) <<< 63
  for _ in [:72] do
    powers := powers.push p
    let lsb := p &&& 1
    p := (p >>> 1) ^^^ (if lsb == 0 then 0 else poly)
  -- bytePowers[bit] = powers[71 - bit] for bit in 0..7
  let mut s0 : Array UInt64 := Array.mkEmpty 256
  for byte in [:256] do
    let mut entry : UInt64 := 0
    for bit in [:8] do
      if ((byte >>> bit) &&& 1) == 1 then
        entry := entry ^^^ powers[71 - bit]!
    s0 := s0.push entry
  let mkNext (prev : Array UInt64) : Array UInt64 := Id.run do
    let mut nxt : Array UInt64 := Array.mkEmpty 256
    for byte in [:256] do
      let v := prev[byte]!
      let idx := (v &&& 0xff).toNat
      nxt := nxt.push ((v >>> 8) ^^^ s0[idx]!)
    return nxt
  let s1 := mkNext s0
  let s2 := mkNext s1
  let s3 := mkNext s2
  return { poly, slice0 := s0, slice1 := s1, slice2 := s2, slice3 := s3 }

/-- Build slice-by-4 table for TLC `-fp <index>` (`0..130`, clamped modulo 131). -/
def ofIndex (index : Nat) : FP64Table :=
  let poly := fp64Polynomials[index % fp64Polynomials.size]!
  ofPoly poly

end FP64Table

/-- Default TLC FP64 table (polynomial 0: `0x911498ae0e66bad6`). -/
def fp64DefaultTable : FP64Table := FP64Table.ofIndex 0

/-- Initial FP64 state for a given table (equals its irreducible polynomial). -/
@[inline] def fp64Init (table : FP64Table := fp64DefaultTable) : UInt64 :=
  table.poly

/-- Extend an FP64 fingerprint by a single byte (`UInt8`). -/
@[inline] def fp64ExtendByte (fp : UInt64) (b : UInt8) (table : FP64Table := fp64DefaultTable) : UInt64 :=
  let idx := ((b.toUInt64 ^^^ fp) &&& 0xff).toNat
  (fp >>> 8) ^^^ table.slice0.getD idx 0

/-- Extend an FP64 fingerprint by a 32-bit little-endian word (`UInt32`) using 4-way slicing. -/
@[inline] def fp64ExtendUInt32 (fp : UInt64) (word : UInt32) (table : FP64Table := fp64DefaultTable) : UInt64 :=
  let mixed := (fp &&& 0xffffffff) ^^^ word.toUInt64
  let b0 := (mixed &&& 0xff).toNat
  let b1 := ((mixed >>> 8) &&& 0xff).toNat
  let b2 := ((mixed >>> 16) &&& 0xff).toNat
  let b3 := ((mixed >>> 24) &&& 0xff).toNat
  (fp >>> 32)
    ^^^ table.slice3.getD b0 0
    ^^^ table.slice2.getD b1 0
    ^^^ table.slice1.getD b2 0
    ^^^ table.slice0.getD b3 0

/-- Extend an FP64 fingerprint by a 64-bit little-endian word (`UInt64`) using two 32-bit slices. -/
@[inline] def fp64ExtendUInt64 (fp : UInt64) (word : UInt64) (table : FP64Table := fp64DefaultTable) : UInt64 :=
  let lo := (word &&& 0xffffffff).toUInt32
  let hi := (word >>> 32).toUInt32
  fp64ExtendUInt32 (fp64ExtendUInt32 fp lo table) hi table

/-- Convert a TLA+ integer to two's-complement 32-bit word (matching TLC `IntValue`). -/
@[inline] def intToUInt32 (n : Int) : UInt32 :=
  if n ≥ 0 then n.toNat.toUInt32
  else (0 : UInt32) - (-n).toNat.toUInt32

/-- Extend an FP64 fingerprint by a `ByteArray` using 4-byte sliced chunks + byte tail. -/
def fp64ExtendBytes (fp : UInt64) (bytes : ByteArray) (table : FP64Table := fp64DefaultTable) : UInt64 :=
  let rec goWords (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i + 3 < bytes.size then
      have h0 : i < bytes.size := by omega
      have h1 : i + 1 < bytes.size := by omega
      have h2 : i + 2 < bytes.size := by omega
      have h3 : i + 3 < bytes.size := by omega
      let w : UInt32 :=
        (bytes.get i h0).toUInt32
        ||| ((bytes.get (i + 1) h1).toUInt32 <<< 8)
        ||| ((bytes.get (i + 2) h2).toUInt32 <<< 16)
        ||| ((bytes.get (i + 3) h3).toUInt32 <<< 24)
      goWords (i + 4) (fp64ExtendUInt32 acc w table)
    else
      goTail i acc
  termination_by bytes.size - i
  goWords 0 fp
where
  goTail (i : Nat) (acc : UInt64) : UInt64 :=
    if h : i < bytes.size then
      goTail (i + 1) (fp64ExtendByte acc (bytes.get i h) table)
    else
      acc
  termination_by bytes.size - i

-- TLC Value tag bytes from `tlc2.value.ValueConstants` / `tla-ts/src/tlc/fingerprint.ts`
private def tlcTagBool     : UInt8 := 0
private def tlcTagInt      : UInt8 := 1
private def tlcTagString   : UInt8 := 3
private def tlcTagSetEnum  : UInt8 := 5
private def tlcTagFcnRcd   : UInt8 := 9
private def tlcTagModelVal : UInt8 := 21

/-- Extend an FP64 fingerprint by a `TlaValue` in TLC-exact canonical byte format.
    `modelRanks` maps model value names to their TLC `UniqueString` 0-based ranks
    (falling back to a deterministic 32-bit hash of the name if absent). -/
partial def fp64ExtendValue (fp : UInt64) (v : TlaValue)
    (table : FP64Table := fp64DefaultTable)
    (modelRanks : Std.HashMap String UInt32 := {})
    (maxSetSize : Nat := defaultMaxSetSize) : EvalM UInt64 := do
  match v with
  | .bool b =>
    let fp := fp64ExtendByte fp tlcTagBool table
    return fp64ExtendByte fp (if b then 116 else 102) table
  | .int n =>
    let fp := fp64ExtendByte fp tlcTagInt table
    return fp64ExtendUInt32 fp (intToUInt32 n) table
  | .str s =>
    let bytes := s.toUTF8
    let fp := fp64ExtendByte fp tlcTagString table
    let fp := fp64ExtendUInt32 fp bytes.size.toUInt32 table
    return fp64ExtendBytes fp bytes table
  | .modelVal name =>
    let fp := fp64ExtendByte fp tlcTagModelVal table
    let rankPlusOne : UInt32 :=
      match modelRanks.get? name with
      | some r => r + 1
      | none => (hashModelVal name &&& 0x7fffffff).toUInt32 + 1
    return fp64ExtendUInt32 fp rankPlusOne table
  | .set elems =>
    let mut acc := fp64ExtendByte fp tlcTagSetEnum table
    acc := fp64ExtendUInt32 acc elems.size.toUInt32 table
    for e in elems do
      acc ← fp64ExtendValue acc e table modelRanks maxSetSize
    return acc
  | .interval lo hi =>
    let sz := intervalSize lo hi
    if sz > maxSetSize then
      return ← evalErr s!"Attempted to fingerprint an interval exceeding maxSetSize ({lo}..{hi})." .setBound
    let mut acc := fp64ExtendByte fp tlcTagSetEnum table
    acc := fp64ExtendUInt32 acc sz.toUInt32 table
    for i in [:sz] do
      acc := fp64ExtendByte acc tlcTagInt table
      acc := fp64ExtendUInt32 acc (intToUInt32 (lo + Int.ofNat i)) table
    return acc
  | .tuple elems =>
    let mut acc := fp64ExtendByte fp tlcTagFcnRcd table
    acc := fp64ExtendUInt32 acc elems.size.toUInt32 table
    for i in [:elems.size] do
      acc := fp64ExtendByte acc tlcTagInt table
      acc := fp64ExtendUInt32 acc (i + 1).toUInt32 table
      acc ← fp64ExtendValue acc elems[i]! table modelRanks maxSetSize
    return acc
  | .record fields =>
    let mut acc := fp64ExtendByte fp tlcTagFcnRcd table
    acc := fp64ExtendUInt32 acc fields.size.toUInt32 table
    for (k, val) in fields do
      let bytes := k.toUTF8
      acc := fp64ExtendByte acc tlcTagString table
      acc := fp64ExtendUInt32 acc bytes.size.toUInt32 table
      acc := fp64ExtendBytes acc bytes table
      acc ← fp64ExtendValue acc val table modelRanks maxSetSize
    return acc
  | .fn entries =>
    let mut acc := fp64ExtendByte fp tlcTagFcnRcd table
    acc := fp64ExtendUInt32 acc entries.size.toUInt32 table
    for (k, val) in entries do
      acc ← fp64ExtendValue acc k table modelRanks maxSetSize
      acc ← fp64ExtendValue acc val table modelRanks maxSetSize
    return acc
  | .lazySet s =>
    match s with
    | .nat | .int | .string | .any | .seqSet _ =>
      evalErr s!"Attempted to fingerprint unenumerable value {formatValue v}"
    | _ =>
      let elems ← toSetArray v maxSetSize
      let mut acc := fp64ExtendByte fp tlcTagSetEnum table
      acc := fp64ExtendUInt32 acc elems.size.toUInt32 table
      for e in elems do
        acc ← fp64ExtendValue acc e table modelRanks maxSetSize
      return acc
  | .opVal _ _ _ =>
    evalErr s!"Attempted to fingerprint operator value {formatValue v}"

/-- Compute TLC-exact 64-bit FP64 fingerprint of a full state vector. -/
def fp64State (state : Array TlaValue)
    (table : FP64Table := fp64DefaultTable)
    (modelRanks : Std.HashMap String UInt32 := {})
    (maxSetSize : Nat := defaultMaxSetSize) : EvalM UInt64 := do
  let mut acc := fp64Init table
  for v in state do
    acc ← fp64ExtendValue acc v table modelRanks maxSetSize
  return acc

/-- Format a 64-bit FP64 fingerprint as signed 64-bit decimal string (TLC DOT node ID format). -/
def fp64ToSignedString (fp : UInt64) : String :=
  if fp &&& ((1 : UInt64) <<< 63) == 0 then
    toString fp.toNat
  else
    let neg : UInt64 := (0 : UInt64) - fp
    "-" ++ toString neg.toNat

end Tla.Core
