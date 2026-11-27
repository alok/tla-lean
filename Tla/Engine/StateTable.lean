/-
  Tla/Engine/StateTable.lean
  High-performance state & fingerprint tables for `tla-lean`:
  - `FastFpSet`: flat open-addressing 64-bit hash set backed by `ByteArray`
    with zero-bounds-check `uget`/`uset` and zero-allocation `USize` probing.
  - `FastFp63Set`: Veil-style 63-bit tagged-scalar open-addressing hash set backed
    by `Array Nat` with zero-bounds-check `uget`/`uset` and zero-allocation probing.
  - `StateArena`: flat fixed-stride `ByteArray` state buffer with O(1) `memcpy` appends.
  - `ShardedFpSet` / `ShardedFp63Set`: sharded open-addressing tables for zero-lock-contention
    multi-threaded MapReduce BFS (`IO.asTask`) with Perceus RC=1 in-place shard updates.
  - `CompactTraceLog` & `BitTraceLog`: Veil / `tla-ts` compact parent trace storage.
  - `ExactStateTable`: collision-free open-addressing state table with 63-bit packed slot entries.

  Pure Lean 4 (`Init`/`Std` only), computable, zero `sorry`, `autoImplicit = false`.
-/

namespace Tla.Engine

-- ============================================================================
-- 1. Fast 64-bit Mixing, Hashing & Veil 63-bit Tagged-Scalar Fingerprints
-- ============================================================================

/-- SplitMix64 avalanche finalizer. -/
@[inline] def splitMix64 (x : UInt64) : UInt64 :=
  let x := (x ^^^ (x >>> 30)) * (0xbf58476d1ce4e5b9 : UInt64)
  let x := (x ^^^ (x >>> 27)) * (0x94d049bb133111eb : UInt64)
  x ^^^ (x >>> 31)

/-- Single-multiply fast mixing step for inner state-hashing loops. -/
@[inline] def mixStep64 (h v : UInt64) : UInt64 :=
  (h ^^^ v) * (0x9e3779b97f4a7c15 : UInt64)

/-- Combine two 64-bit hash lanes with full avalanche. -/
@[inline] def hashCombine64 (h v : UInt64) : UInt64 :=
  splitMix64 (h ^^^ (v + (0x9e3779b97f4a7c15 : UInt64) + (h <<< 6) + (h >>> 2)))

/-- Veil's 63-bit unboxed tagged-scalar `Nat` fingerprint (`< 2^63`).
    On 64-bit Lean 4, `Nat < 2^63` is stored as an unboxed tagged immediate
    inside polymorphic containers (`Array`, `Std.HashMap`, `Std.HashSet`). -/
@[inline] def fp63OfUInt64 (h : UInt64) : Nat :=
  (h &&& (0x7fffffffffffffff : UInt64)).toNat

/-- Fast slot-index probe mix avoiding clustering on sequential keys or top-bit shards. -/
@[inline] def probeIdx64 (key : UInt64) (mask : USize) : USize :=
  (key ^^^ (key >>> 17) ^^^ (key >>> 34)).toUSize &&& mask

@[inline] def probeIdxNat (key : Nat) (mask : USize) : USize :=
  let u := key.toUInt64
  (u ^^^ (u >>> 17) ^^^ (u >>> 34)).toUSize &&& mask

private theorem usize_and_le_right (x mask : USize) : (x &&& mask).toNat ≤ mask.toNat := by
  rw [USize.toNat_and]
  exact Nat.and_le_right

private theorem usize_and_lt {mask : USize} {n : Nat}
    (h : mask.toNat < n) (x : USize) : (x &&& mask).toNat < n :=
  Nat.lt_of_le_of_lt (usize_and_le_right x mask) h

private theorem usize_mul8_add_lt {slot : USize} {sz : Nat} (k : Nat)
    (hBound : slot.toNat * 8 + 7 < sz)
    (hNoWrap : slot.toNat * 8 + 7 < USize.size)
    (hk : k ≤ 7) :
    (slot * 8 + USize.ofNat k).toNat < sz := by
  have h8 : (8 : USize).toNat = 8 := by
    have hsz : 8 < USize.size := by cases USize.size_eq <;> omega
    exact USize.toNat_ofNat_of_lt' hsz
  have hmul : (slot * 8).toNat = slot.toNat * 8 := by
    rw [USize.toNat_mul, h8]
    have hEq : 2 ^ System.Platform.numBits = USize.size := rfl
    rw [hEq, Nat.mod_eq_of_lt (by omega)]
  have hklt : k < USize.size := by omega
  have hkNat : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt' hklt
  rw [USize.toNat_add, hmul, hkNat]
  have hEq : 2 ^ System.Platform.numBits = USize.size := rfl
  rw [hEq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem size_ba_uset (ba : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < ba.size) :
    (ba.uset i v h).size = ba.size := by
  change (ba.data.set i.toNat v h).size = ba.data.size
  exact Array.size_set ..

-- ============================================================================
-- 2. Packed Little-Endian `ByteArray` Helpers
-- ============================================================================

/-- Allocate a zero-filled `ByteArray` of exact size `n`. -/
def mkZeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

theorem size_mkZeroBytes (n : Nat) : (mkZeroBytes n).size = n := by
  simp [mkZeroBytes, ByteArray.size]

/-- Read a little-endian `UInt32` from `ba` at `byteOff`. -/
@[inline] def readUInt32LE (ba : ByteArray) (byteOff : Nat) : UInt32 :=
  (ba.get! byteOff).toUInt32 |||
  ((ba.get! (byteOff + 1)).toUInt32 <<< 8) |||
  ((ba.get! (byteOff + 2)).toUInt32 <<< 16) |||
  ((ba.get! (byteOff + 3)).toUInt32 <<< 24)

/-- Write a little-endian `UInt32` into `ba` at `byteOff`. -/
@[inline] def writeUInt32LE (ba : ByteArray) (byteOff : Nat) (v : UInt32) : ByteArray :=
  let ba := ba.set! byteOff (v.toUInt8)
  let ba := ba.set! (byteOff + 1) ((v >>> 8).toUInt8)
  let ba := ba.set! (byteOff + 2) ((v >>> 16).toUInt8)
  ba.set! (byteOff + 3) ((v >>> 24).toUInt8)

/-- Append a little-endian `UInt32` to `ba`. -/
@[inline] def pushUInt32LE (ba : ByteArray) (v : UInt32) : ByteArray :=
  let ba := ba.push v.toUInt8
  let ba := ba.push (v >>> 8).toUInt8
  let ba := ba.push (v >>> 16).toUInt8
  ba.push (v >>> 24).toUInt8

/-- Read a little-endian `UInt64` from `ba` at `byteOff`. -/
@[inline] def readUInt64LE (ba : ByteArray) (byteOff : Nat) : UInt64 :=
  (ba.get! byteOff).toUInt64 |||
  ((ba.get! (byteOff + 1)).toUInt64 <<< 8) |||
  ((ba.get! (byteOff + 2)).toUInt64 <<< 16) |||
  ((ba.get! (byteOff + 3)).toUInt64 <<< 24) |||
  ((ba.get! (byteOff + 4)).toUInt64 <<< 32) |||
  ((ba.get! (byteOff + 5)).toUInt64 <<< 40) |||
  ((ba.get! (byteOff + 6)).toUInt64 <<< 48) |||
  ((ba.get! (byteOff + 7)).toUInt64 <<< 56)

/-- Unchecked fast read of a little-endian `UInt64` at slot index `slot` (byte offset `slot * 8`).
    Zero bounds checks at runtime! -/
@[inline] def readUInt64LESlot (ba : ByteArray) (slot : USize)
    (hBound : slot.toNat * 8 + 7 < ba.size)
    (hNoWrap : slot.toNat * 8 + 7 < USize.size) : UInt64 :=
  let off := slot * 8
  (ba.uget (off + USize.ofNat 0) (usize_mul8_add_lt 0 hBound hNoWrap (by omega))).toUInt64 |||
  ((ba.uget (off + USize.ofNat 1) (usize_mul8_add_lt 1 hBound hNoWrap (by omega))).toUInt64 <<< 8) |||
  ((ba.uget (off + USize.ofNat 2) (usize_mul8_add_lt 2 hBound hNoWrap (by omega))).toUInt64 <<< 16) |||
  ((ba.uget (off + USize.ofNat 3) (usize_mul8_add_lt 3 hBound hNoWrap (by omega))).toUInt64 <<< 24) |||
  ((ba.uget (off + USize.ofNat 4) (usize_mul8_add_lt 4 hBound hNoWrap (by omega))).toUInt64 <<< 32) |||
  ((ba.uget (off + USize.ofNat 5) (usize_mul8_add_lt 5 hBound hNoWrap (by omega))).toUInt64 <<< 40) |||
  ((ba.uget (off + USize.ofNat 6) (usize_mul8_add_lt 6 hBound hNoWrap (by omega))).toUInt64 <<< 48) |||
  ((ba.uget (off + USize.ofNat 7) (usize_mul8_add_lt 7 hBound hNoWrap (by omega))).toUInt64 <<< 56)

/-- Unchecked fast in-place write of a little-endian `UInt64` at slot index `slot`.
    Zero bounds checks at runtime; preserves `ba.size`. -/
@[inline] def writeUInt64LESlot (ba : ByteArray) (slot : USize) (v : UInt64)
    (hBound : slot.toNat * 8 + 7 < ba.size)
    (hNoWrap : slot.toNat * 8 + 7 < USize.size) : ByteArray :=
  let off := slot * 8
  let ba0 := ba.uset (off + USize.ofNat 0) v.toUInt8 (usize_mul8_add_lt 0 hBound hNoWrap (by omega))
  have h1 : slot.toNat * 8 + 7 < ba0.size := by simpa [ba0, size_ba_uset] using hBound
  let ba1 := ba0.uset (off + USize.ofNat 1) (v >>> 8).toUInt8 (usize_mul8_add_lt 1 h1 hNoWrap (by omega))
  have h2 : slot.toNat * 8 + 7 < ba1.size := by simpa [ba1, size_ba_uset] using h1
  let ba2 := ba1.uset (off + USize.ofNat 2) (v >>> 16).toUInt8 (usize_mul8_add_lt 2 h2 hNoWrap (by omega))
  have h3 : slot.toNat * 8 + 7 < ba2.size := by simpa [ba2, size_ba_uset] using h2
  let ba3 := ba2.uset (off + USize.ofNat 3) (v >>> 24).toUInt8 (usize_mul8_add_lt 3 h3 hNoWrap (by omega))
  have h4 : slot.toNat * 8 + 7 < ba3.size := by simpa [ba3, size_ba_uset] using h3
  let ba4 := ba3.uset (off + USize.ofNat 4) (v >>> 32).toUInt8 (usize_mul8_add_lt 4 h4 hNoWrap (by omega))
  have h5 : slot.toNat * 8 + 7 < ba4.size := by simpa [ba4, size_ba_uset] using h4
  let ba5 := ba4.uset (off + USize.ofNat 5) (v >>> 40).toUInt8 (usize_mul8_add_lt 5 h5 hNoWrap (by omega))
  have h6 : slot.toNat * 8 + 7 < ba5.size := by simpa [ba5, size_ba_uset] using h5
  let ba6 := ba5.uset (off + USize.ofNat 6) (v >>> 48).toUInt8 (usize_mul8_add_lt 6 h6 hNoWrap (by omega))
  have h7 : slot.toNat * 8 + 7 < ba6.size := by simpa [ba6, size_ba_uset] using h6
  ba6.uset (off + USize.ofNat 7) (v >>> 56).toUInt8 (usize_mul8_add_lt 7 h7 hNoWrap (by omega))

theorem size_writeUInt64LESlot (ba : ByteArray) (slot : USize) (v : UInt64)
    (hBound : slot.toNat * 8 + 7 < ba.size)
    (hNoWrap : slot.toNat * 8 + 7 < USize.size) :
    (writeUInt64LESlot ba slot v hBound hNoWrap).size = ba.size := by
  simp [writeUInt64LESlot, size_ba_uset]

/-- Write a little-endian `UInt64` into `ba` at `byteOff`. -/
@[inline] def writeUInt64LE (ba : ByteArray) (byteOff : Nat) (v : UInt64) : ByteArray :=
  let ba := ba.set! byteOff (v.toUInt8)
  let ba := ba.set! (byteOff + 1) ((v >>> 8).toUInt8)
  let ba := ba.set! (byteOff + 2) ((v >>> 16).toUInt8)
  let ba := ba.set! (byteOff + 3) ((v >>> 24).toUInt8)
  let ba := ba.set! (byteOff + 4) ((v >>> 32).toUInt8)
  let ba := ba.set! (byteOff + 5) ((v >>> 40).toUInt8)
  let ba := ba.set! (byteOff + 6) ((v >>> 48).toUInt8)
  ba.set! (byteOff + 7) ((v >>> 56).toUInt8)

/-- Append a little-endian `UInt64` to `ba`. -/
@[inline] def pushUInt64LE (ba : ByteArray) (v : UInt64) : ByteArray :=
  let ba := ba.push v.toUInt8
  let ba := ba.push (v >>> 8).toUInt8
  let ba := ba.push (v >>> 16).toUInt8
  let ba := ba.push (v >>> 24).toUInt8
  let ba := ba.push (v >>> 32).toUInt8
  let ba := ba.push (v >>> 40).toUInt8
  let ba := ba.push (v >>> 48).toUInt8
  ba.push (v >>> 56).toUInt8

/-- Unchecked fast read of a little-endian `UInt64` at arbitrary byte offset `off : USize`. -/
@[inline] def readUInt64LEAt (ba : ByteArray) (off : USize)
    (hBound : off.toNat + 7 < ba.size)
    (hNoWrap : off.toNat + 7 < USize.size) : UInt64 :=
  have hAdd : ∀ k : Nat, k ≤ 7 → (off + USize.ofNat k).toNat < ba.size := fun k hk => by
    have hklt : k < USize.size := by omega
    have hkNat : (USize.ofNat k).toNat = k := USize.toNat_ofNat_of_lt' hklt
    rw [USize.toNat_add, hkNat]
    have hEq : 2 ^ System.Platform.numBits = USize.size := rfl
    rw [hEq, Nat.mod_eq_of_lt (by omega)]
    omega
  (ba.uget (off + USize.ofNat 0) (hAdd 0 (by omega))).toUInt64 |||
  ((ba.uget (off + USize.ofNat 1) (hAdd 1 (by omega))).toUInt64 <<< 8) |||
  ((ba.uget (off + USize.ofNat 2) (hAdd 2 (by omega))).toUInt64 <<< 16) |||
  ((ba.uget (off + USize.ofNat 3) (hAdd 3 (by omega))).toUInt64 <<< 24) |||
  ((ba.uget (off + USize.ofNat 4) (hAdd 4 (by omega))).toUInt64 <<< 32) |||
  ((ba.uget (off + USize.ofNat 5) (hAdd 5 (by omega))).toUInt64 <<< 40) |||
  ((ba.uget (off + USize.ofNat 6) (hAdd 6 (by omega))).toUInt64 <<< 48) |||
  ((ba.uget (off + USize.ofNat 7) (hAdd 7 (by omega))).toUInt64 <<< 56)

/-- Hash a contiguous slice `[off .. off + len)` of a `ByteArray` into a well-mixed `UInt64`.
    Uses unchecked `ba.uget` word loads after a single upfront bounds check! -/
def hashByteSlice64 (ba : ByteArray) (off len : Nat) : UInt64 :=
  let fullWords := len / 8
  let h0 : UInt64 := (0x243f6a8885a308d3 : UInt64) ^^^ len.toUInt64
  if hOk : off + len ≤ ba.size ∧ off + len < USize.size then
    let h := goWordsFast ba off 0 fullWords (Nat.div_mul_le_self len 8) hOk.1 hOk.2 h0
    let tailStart := off + fullWords * 8
    let tailLen := len - fullWords * 8
    let h := goTail ba tailStart 0 tailLen h
    splitMix64 h
  else
    let h := goWords ba off 0 fullWords h0
    let tailStart := off + fullWords * 8
    let tailLen := len - fullWords * 8
    let h := goTail ba tailStart 0 tailLen h
    splitMix64 h
where
  goWordsFast (ba : ByteArray) (base i n : Nat) (hN : n * 8 ≤ len)
      (hSz : base + len ≤ ba.size) (hWrap : base + len < USize.size) (h : UInt64) : UInt64 :=
    if hi : i < n then
      have hByte : base + i * 8 + 7 < ba.size := by omega
      have hByteW : base + i * 8 + 7 < USize.size := by omega
      let posU := USize.ofNat (base + i * 8)
      have hPosVal : posU.toNat = base + i * 8 := USize.toNat_ofNat_of_lt' (by omega)
      let w := readUInt64LEAt ba posU (by omega) (by omega)
      goWordsFast ba base (i + 1) n hN hSz hWrap (mixStep64 h w)
    else
      h
  termination_by n - i
  goWords (ba : ByteArray) (base i n : Nat) (h : UInt64) : UInt64 :=
    if i < n then
      let w := readUInt64LE ba (base + i * 8)
      goWords ba base (i + 1) n (mixStep64 h w)
    else
      h
  termination_by n - i
  goTail (ba : ByteArray) (base i n : Nat) (h : UInt64) : UInt64 :=
    if i < n then
      let b := (ba.get! (base + i)).toUInt64
      goTail ba base (i + 1) n (mixStep64 h (b + (0x9e : UInt64)))
    else
      h
  termination_by n - i

/-- Compare two fixed-length slices of `ByteArray`s for byte-for-byte equality. -/
def byteSliceEq (a : ByteArray) (offA : Nat) (b : ByteArray) (offB : Nat) (len : Nat) : Bool :=
  let fullWords := len / 8
  if !goWords a offA b offB 0 fullWords then
    false
  else
    let remOff := fullWords * 8
    goTail a (offA + remOff) b (offB + remOff) 0 (len - remOff)
where
  goWords (a : ByteArray) (offA : Nat) (b : ByteArray) (offB : Nat) (i n : Nat) : Bool :=
    if i < n then
      let wA := readUInt64LE a (offA + i * 8)
      let wB := readUInt64LE b (offB + i * 8)
      if wA == wB then goWords a offA b offB (i + 1) n else false
    else
      true
  termination_by n - i
  goTail (a : ByteArray) (offA : Nat) (b : ByteArray) (offB : Nat) (i n : Nat) : Bool :=
    if i < n then
      if a.get! (offA + i) == b.get! (offB + i) then
        goTail a offA b offB (i + 1) n
      else
        false
    else
      true
  termination_by n - i

-- ============================================================================
-- 3. `FastFpSet`: Flat Open-Addressing 64-bit Hash Set Backed by `ByteArray`
-- ============================================================================

/-- Flat open-addressing 64-bit hash set storing packed little-endian `UInt64` keys
    directly inside a contiguous `ByteArray` (zero boxed heap objects per entry).
    - Power-of-2 capacity `cap` (`16 .. 2^27`), `mask = cap - 1`.
    - Erased proof invariants guarantee zero bounds checks in every probe & write.
    - Load factor kept `<= 0.625` (`threshold = (cap * 5) / 8`).
    - Exact zero-key support via `hasZero : Bool` (`0` bytes mark empty slots). -/
structure FastFpSet where
  data      : ByteArray
  cap       : Nat
  capU      : USize
  mask      : USize
  count     : Nat
  threshold : Nat
  hasZero   : Bool
  hMaskSize : mask.toNat * 8 + 7 < data.size
  hMaskWrap : mask.toNat * 8 + 7 < USize.size
  hCapMask  : mask.toNat + 1 = cap

namespace FastFpSet

private theorem pow2_bound_usize {bits : Nat} (hb : bits ≤ 27) :
    ((1 <<< bits) - 1) * 8 + 7 < USize.size := by
  have h1 : 1 <<< bits ≤ 1 <<< 27 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_right (by omega) hb)
  have h2 : 1 <<< 27 = 134217728 := by decide
  cases USize.size_eq with
  | inl h32 => omega
  | inr h64 => omega

private theorem pow2_pos (bits : Nat) : 0 < 1 <<< bits := by
  rw [Nat.shiftLeft_eq]
  have := Nat.one_le_pow bits 2 (by omega)
  omega

/-- Create an empty `FastFpSet` with `2^(clamp bits 4 27)` slots (default 4096 = 32 KiB). -/
def empty (capLog2 : Nat := 12) : FastFpSet :=
  let bits := if capLog2 < 4 then 4 else if capLog2 > 27 then 27 else capLog2
  have hb : bits ≤ 27 := by
    dsimp only [bits]
    by_cases h1 : capLog2 < 4
    · simp [h1]
    · by_cases h2 : capLog2 > 27 <;> simp [h1, h2] <;> omega
  let cap := 1 <<< bits
  have hPos : 0 < cap := pow2_pos bits
  have hWrap : (cap - 1) * 8 + 7 < USize.size := pow2_bound_usize hb
  let mask := USize.ofNat (cap - 1)
  have hMaskVal : mask.toNat = cap - 1 := USize.toNat_ofNat_of_lt' (by omega)
  let data := mkZeroBytes (cap * 8)
  have hDataSize : data.size = cap * 8 := size_mkZeroBytes (cap * 8)
  { data      := data
    cap       := cap
    capU      := USize.ofNat cap
    mask      := mask
    count     := 0
    threshold := (cap * 5) / 8
    hasZero   := false
    hMaskSize := by omega
    hMaskWrap := by omega
    hCapMask  := by omega }

instance : Inhabited FastFpSet := ⟨empty 4⟩

/-- Number of distinct keys stored in the set. -/
@[inline] def size (s : FastFpSet) : Nat :=
  s.count + (if s.hasZero then 1 else 0)

/-- Zero-allocation linear-probing lookup for non-zero `key`:
    returns the empty slot index `(< cap)` if absent, or `capU` if already present! -/
def probeSlot (data : ByteArray) (mask capU : USize)
    (hMaskSize : mask.toNat * 8 + 7 < data.size)
    (hMaskWrap : mask.toNat * 8 + 7 < USize.size)
    (key : UInt64) (slot : USize)
    (hSlotLe : slot.toNat ≤ mask.toNat) (fuel : Nat) : USize :=
  match fuel with
  | 0 => capU
  | fuel' + 1 =>
    have hB : slot.toNat * 8 + 7 < data.size := by omega
    have hW : slot.toNat * 8 + 7 < USize.size := by omega
    let cur := readUInt64LESlot data slot hB hW
    if cur == 0 then
      slot
    else if cur == key then
      capU
    else
      let next := (slot + 1) &&& mask
      probeSlot data mask capU hMaskSize hMaskWrap key next (usize_and_le_right (slot + 1) mask) fuel'

/-- Probe loop for `contains` (key must be non-zero). -/
def containsLoop (data : ByteArray) (mask : USize)
    (hMaskSize : mask.toNat * 8 + 7 < data.size)
    (hMaskWrap : mask.toNat * 8 + 7 < USize.size)
    (key : UInt64) (slot : USize)
    (hSlotLe : slot.toNat ≤ mask.toNat) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    have hB : slot.toNat * 8 + 7 < data.size := by omega
    have hW : slot.toNat * 8 + 7 < USize.size := by omega
    let cur := readUInt64LESlot data slot hB hW
    if cur == 0 then
      false
    else if cur == key then
      true
    else
      let next := (slot + 1) &&& mask
      containsLoop data mask hMaskSize hMaskWrap key next (usize_and_le_right (slot + 1) mask) fuel'

/-- Test whether `key` is present in `s`. -/
@[inline] def contains (s : FastFpSet) (key : UInt64) : Bool :=
  if key == 0 then
    s.hasZero
  else
    let start := probeIdx64 key s.mask
    containsLoop s.data s.mask s.hMaskSize s.hMaskWrap key start (usize_and_le_right _ s.mask) s.cap

/-- Find an empty slot during rehash (keys are distinct non-zero). -/
def findEmptySlot (data : ByteArray) (mask : USize)
    (hMaskSize : mask.toNat * 8 + 7 < data.size)
    (hMaskWrap : mask.toNat * 8 + 7 < USize.size)
    (slot : USize) (hSlotLe : slot.toNat ≤ mask.toNat) (fuel : Nat) : USize :=
  match fuel with
  | 0 => slot
  | fuel' + 1 =>
    have hB : slot.toNat * 8 + 7 < data.size := by omega
    have hW : slot.toNat * 8 + 7 < USize.size := by omega
    if readUInt64LESlot data slot hB hW == 0 then
      slot
    else
      let next := (slot + 1) &&& mask
      findEmptySlot data mask hMaskSize hMaskWrap next (usize_and_le_right (slot + 1) mask) fuel'

/-- Double the table capacity and rehash all non-zero entries. -/
@[noinline] def grow (s : FastFpSet) : FastFpSet :=
  let newCap := s.cap * 2
  if hCapOk : (newCap - 1) * 8 + 7 < USize.size then
    let newMask := USize.ofNat (newCap - 1)
    have hPos : 0 < newCap := by
      have := s.hCapMask; omega
    have hMaskVal : newMask.toNat = newCap - 1 := USize.toNat_ofNat_of_lt' (by omega)
    let initData := mkZeroBytes (newCap * 8)
    have hInitSz : initData.size = newCap * 8 := size_mkZeroBytes (newCap * 8)
    let ⟨newData, hNewSz⟩ := rehashLoop s.data s.cap 0 newCap newMask initData hInitSz (by omega) (by omega)
    { data      := newData
      cap       := newCap
      capU      := USize.ofNat newCap
      mask      := newMask
      count     := s.count
      threshold := (newCap * 5) / 8
      hasZero   := s.hasZero
      hMaskSize := by omega
      hMaskWrap := by omega
      hCapMask  := by omega }
  else
    s
where
  rehashLoop (old : ByteArray) (oldCap i newCap : Nat) (newMask : USize) (dst : ByteArray)
      (hDstSz : dst.size = newCap * 8)
      (hMS : newMask.toNat * 8 + 7 < newCap * 8)
      (hMW : newMask.toNat * 8 + 7 < USize.size) :
      { d : ByteArray // d.size = newCap * 8 } :=
    if i < oldCap then
      let k := readUInt64LE old (i * 8)
      if k == 0 then
        rehashLoop old oldCap (i + 1) newCap newMask dst hDstSz hMS hMW
      else
        let start := probeIdx64 k newMask
        let slot := findEmptySlot dst newMask (by omega) hMW start (usize_and_le_right _ newMask) newCap
        let dst' :=
          if hSl : slot.toNat * 8 + 7 < dst.size ∧ slot.toNat * 8 + 7 < USize.size then
            writeUInt64LESlot dst slot k hSl.1 hSl.2
          else
            dst
        have hDstSz' : dst'.size = newCap * 8 := by
          dsimp only [dst']
          split
          · rw [size_writeUInt64LESlot]; exact hDstSz
          · exact hDstSz
        rehashLoop old oldCap (i + 1) newCap newMask dst' hDstSz' hMS hMW
    else
      ⟨dst, hDstSz⟩
  termination_by oldCap - i

/-- Insert `key` into `s`. Returns `(s', isNew)` where `isNew == true` iff `key` was not present. -/
@[inline] def insert (s : FastFpSet) (key : UInt64) : FastFpSet × Bool :=
  if key == 0 then
    if s.hasZero then (s, false)
    else ({ s with hasZero := true }, true)
  else
    let s := if s.count ≥ s.threshold then s.grow else s
    let { data, cap, capU, mask, count, threshold, hasZero, hMaskSize, hMaskWrap, hCapMask } := s
    let start := probeIdx64 key mask
    let idx := probeSlot data mask capU hMaskSize hMaskWrap key start (usize_and_le_right _ mask) cap
    if hNew : idx.toNat ≤ mask.toNat then
      have hB : idx.toNat * 8 + 7 < data.size := by omega
      have hW : idx.toNat * 8 + 7 < USize.size := by omega
      let data' := writeUInt64LESlot data idx key hB hW
      have hMS' : mask.toNat * 8 + 7 < data'.size := by
        rw [size_writeUInt64LESlot]; exact hMaskSize
      ({ data := data', cap, capU, mask, count := count + 1, threshold, hasZero,
         hMaskSize := hMS', hMaskWrap, hCapMask }, true)
    else
      ({ data, cap, capU, mask, count, threshold, hasZero,
         hMaskSize, hMaskWrap, hCapMask }, false)

/-- Unpacked zero-allocation batch insert of `count` packed 64-bit fingerprints from `fps`
    alongside parallel `stride`-byte states from `states`, appending only NEW states into
    `outStates`. Unpacks all table fields into registers across the entire loop! -/
def insertBatch (s : FastFpSet) (fps : ByteArray) (states : ByteArray) (stride : Nat)
    (n : Nat) (outStates : ByteArray) : FastFpSet × ByteArray × Nat :=
  let { data, cap, capU, mask, count, threshold, hasZero, hMaskSize, hMaskWrap, hCapMask } := s
  go data cap capU mask count threshold hasZero hMaskSize hMaskWrap hCapMask 0 n outStates 0
where
  go (data : ByteArray) (cap : Nat) (capU mask : USize) (count threshold : Nat) (hasZero : Bool)
      (hMaskSize : mask.toNat * 8 + 7 < data.size)
      (hMaskWrap : mask.toNat * 8 + 7 < USize.size)
      (hCapMask : mask.toNat + 1 = cap)
      (i n : Nat) (outStates : ByteArray) (added : Nat) :
      FastFpSet × ByteArray × Nat :=
    if i < n then
      let key := readUInt64LE fps (i * 8)
      if key == 0 then
        if hasZero then
          go data cap capU mask count threshold hasZero hMaskSize hMaskWrap hCapMask (i + 1) n outStates added
        else
          let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
          go data cap capU mask count threshold true hMaskSize hMaskWrap hCapMask (i + 1) n outStates' (added + 1)
      else
        if count ≥ threshold then
          let sGrown := FastFpSet.grow { data, cap, capU, mask, count, threshold, hasZero, hMaskSize, hMaskWrap, hCapMask }
          let { data := d2, cap := c2, capU := cu2, mask := m2, count := cnt2, threshold := th2,
                hasZero := hz2, hMaskSize := hms2, hMaskWrap := hmw2, hCapMask := hcm2 } := sGrown
          let start := probeIdx64 key m2
          let idx := probeSlot d2 m2 cu2 hms2 hmw2 key start (usize_and_le_right _ m2) c2
          if hNew : idx.toNat ≤ m2.toNat then
            let d3 := writeUInt64LESlot d2 idx key (by omega) (by omega)
            have hms3 : m2.toNat * 8 + 7 < d3.size := by rw [size_writeUInt64LESlot]; exact hms2
            let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
            go d3 c2 cu2 m2 (cnt2 + 1) th2 hz2 hms3 hmw2 hcm2 (i + 1) n outStates' (added + 1)
          else
            go d2 c2 cu2 m2 cnt2 th2 hz2 hms2 hmw2 hcm2 (i + 1) n outStates added
        else
          let start := probeIdx64 key mask
          let idx := probeSlot data mask capU hMaskSize hMaskWrap key start (usize_and_le_right _ mask) cap
          if hNew : idx.toNat ≤ mask.toNat then
            let data' := writeUInt64LESlot data idx key (by omega) (by omega)
            have hMS' : mask.toNat * 8 + 7 < data'.size := by rw [size_writeUInt64LESlot]; exact hMaskSize
            let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
            go data' cap capU mask (count + 1) threshold hasZero hMS' hMaskWrap hCapMask (i + 1) n outStates' (added + 1)
          else
            go data cap capU mask count threshold hasZero hMaskSize hMaskWrap hCapMask (i + 1) n outStates added
    else
      ({ data, cap, capU, mask, count, threshold, hasZero, hMaskSize, hMaskWrap, hCapMask }, outStates, added)
  termination_by n - i

end FastFpSet

-- ============================================================================
-- 4. `FastFp63Set`: Veil-Style 63-Bit Tagged-Scalar Open-Addressing Hash Set
-- ============================================================================

/-- Open-addressing hash set storing 63-bit tagged-scalar `Nat` keys (`< 2^63`)
    inside a flat `Array Nat`.
    - Zero heap allocation per key on 64-bit Lean 4 (`lean_box(k)` is an immediate!).
    - Zero bounds checks: `slots.uget` / `slots.uset` compile to single `ldr`/`str`.
    - Zero-allocation probing via unboxed `USize` return (`capU` = already present). -/
structure FastFp63Set where
  slots     : Array Nat
  cap       : Nat
  capU      : USize
  mask      : USize
  count     : Nat
  threshold : Nat
  hasZero   : Bool
  hMaskSize : mask.toNat < slots.size
  hCapMask  : mask.toNat + 1 = cap

namespace FastFp63Set

def empty (capLog2 : Nat := 12) : FastFp63Set :=
  let bits := if capLog2 < 4 then 4 else if capLog2 > 27 then 27 else capLog2
  have hb : bits ≤ 27 := by
    dsimp only [bits]
    by_cases h1 : capLog2 < 4
    · simp [h1]
    · by_cases h2 : capLog2 > 27 <;> simp [h1, h2] <;> omega
  let cap := 1 <<< bits
  have hPos : 0 < cap := by
    dsimp only [cap]; rw [Nat.shiftLeft_eq]
    have := Nat.one_le_pow bits 2 (by omega)
    omega
  have hSmall : cap < USize.size := by
    have h1 : 1 <<< bits ≤ 1 <<< 27 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_right (by omega) hb)
    have h2 : 1 <<< 27 = 134217728 := by decide
    cases USize.size_eq <;> omega
  let mask := USize.ofNat (cap - 1)
  have hMaskVal : mask.toNat = cap - 1 := USize.toNat_ofNat_of_lt' (by omega)
  let slots := Array.replicate cap 0
  have hSz : slots.size = cap := Array.size_replicate
  { slots     := slots
    cap       := cap
    capU      := USize.ofNat cap
    mask      := mask
    count     := 0
    threshold := (cap * 5) / 8
    hasZero   := false
    hMaskSize := by omega
    hCapMask  := by omega }

instance : Inhabited FastFp63Set := ⟨empty 4⟩

@[inline] def size (s : FastFp63Set) : Nat :=
  s.count + (if s.hasZero then 1 else 0)

/-- Zero-allocation, zero-bounds-check linear probe for non-zero 63-bit key:
    returns empty slot index `(< slots.size)` if absent, or `capU` if already present! -/
def probeSlot (slots : Array Nat) (mask capU : USize)
    (hMaskSize : mask.toNat < slots.size)
    (key : Nat) (slot : USize) (hSlot : slot.toNat < slots.size) (fuel : Nat) : USize :=
  match fuel with
  | 0 => capU
  | fuel' + 1 =>
    let cur := slots.uget slot hSlot
    if cur == 0 then
      slot
    else if cur == key then
      capU
    else
      let next := (slot + 1) &&& mask
      probeSlot slots mask capU hMaskSize key next (usize_and_lt hMaskSize (slot + 1)) fuel'

def containsLoop (slots : Array Nat) (mask : USize)
    (hMaskSize : mask.toNat < slots.size)
    (key : Nat) (slot : USize) (hSlot : slot.toNat < slots.size) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let cur := slots.uget slot hSlot
    if cur == 0 then
      false
    else if cur == key then
      true
    else
      let next := (slot + 1) &&& mask
      containsLoop slots mask hMaskSize key next (usize_and_lt hMaskSize (slot + 1)) fuel'

@[inline] def contains (s : FastFp63Set) (fp63 : Nat) : Bool :=
  if fp63 == 0 then
    s.hasZero
  else
    let start := probeIdxNat fp63 s.mask
    containsLoop s.slots s.mask s.hMaskSize fp63 start (usize_and_lt s.hMaskSize _) s.cap

@[inline] def containsUInt64 (s : FastFp63Set) (fp64 : UInt64) : Bool :=
  s.contains (fp63OfUInt64 fp64)

def findEmptySlot (slots : Array Nat) (mask : USize)
    (hMaskSize : mask.toNat < slots.size)
    (slot : USize) (hSlot : slot.toNat < slots.size) (fuel : Nat) : USize :=
  match fuel with
  | 0 => slot
  | fuel' + 1 =>
    if slots.uget slot hSlot == 0 then
      slot
    else
      let next := (slot + 1) &&& mask
      findEmptySlot slots mask hMaskSize next (usize_and_lt hMaskSize (slot + 1)) fuel'

@[noinline] def grow (s : FastFp63Set) : FastFp63Set :=
  let newCap := s.cap * 2
  if hSmall : newCap < USize.size then
    have hPos : 0 < newCap := by
      have := s.hCapMask; omega
    let newMask := USize.ofNat (newCap - 1)
    have hMaskVal : newMask.toNat = newCap - 1 := USize.toNat_ofNat_of_lt' (by omega)
    let initSlots := Array.replicate newCap 0
    have hInitSz : initSlots.size = newCap := Array.size_replicate
    let ⟨newSlots, hNewSz⟩ := rehashLoop s.slots s.cap 0 newCap newMask initSlots hInitSz (by omega)
    { slots     := newSlots
      cap       := newCap
      capU      := USize.ofNat newCap
      mask      := newMask
      count     := s.count
      threshold := (newCap * 5) / 8
      hasZero   := s.hasZero
      hMaskSize := by omega
      hCapMask  := by omega }
  else
    s
where
  rehashLoop (old : Array Nat) (oldCap i newCap : Nat) (newMask : USize) (dst : Array Nat)
      (hDstSz : dst.size = newCap)
      (hMS : newMask.toNat < newCap) : { a : Array Nat // a.size = newCap } :=
    if i < oldCap then
      let k := old.getD i 0
      if k == 0 then
        rehashLoop old oldCap (i + 1) newCap newMask dst hDstSz hMS
      else
        let start := probeIdxNat k newMask
        have hM : newMask.toNat < dst.size := by omega
        let slot := findEmptySlot dst newMask hM start (usize_and_lt hM _) newCap
        let dst' :=
          if hSl : slot.toNat < dst.size then
            dst.uset slot k hSl
          else
            dst
        have hDstSz' : dst'.size = newCap := by
          dsimp only [dst']
          split
          · rw [Array.size_uset]; exact hDstSz
          · exact hDstSz
        rehashLoop old oldCap (i + 1) newCap newMask dst' hDstSz' hMS
    else
      ⟨dst, hDstSz⟩
  termination_by oldCap - i

/-- Insert a 63-bit tagged-scalar `Nat` fingerprint into `s`. -/
@[inline] def insert (s : FastFp63Set) (fp63 : Nat) : FastFp63Set × Bool :=
  if fp63 == 0 then
    if s.hasZero then (s, false)
    else ({ s with hasZero := true }, true)
  else
    let s := if s.count ≥ s.threshold then s.grow else s
    let { slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask } := s
    let start := probeIdxNat fp63 mask
    let idx := probeSlot slots mask capU hMaskSize fp63 start (usize_and_lt hMaskSize _) cap
    if hNew : idx.toNat < slots.size then
      let slots' := slots.uset idx fp63 hNew
      have hMS' : mask.toNat < slots'.size := by rw [Array.size_uset]; exact hMaskSize
      ({ slots := slots', cap, capU, mask, count := count + 1, threshold, hasZero,
         hMaskSize := hMS', hCapMask }, true)
    else
      ({ slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask }, false)

/-- Zero-allocation probe checking whether `fp63` is absent:
    returns `s.capU` if ALREADY PRESENT (zero allocations, zero writes!),
    or an empty slot index `slot` (with `slot.toNat < s.slots.size`) if absent.
    Note: for `fp63 == 0`, returns `s.capU` if `s.hasZero`, else `s.capU + 1`. -/
@[inline] def probeIfAbsent (s : FastFp63Set) (fp63 : Nat) : USize :=
  if fp63 == 0 then
    if s.hasZero then s.capU else s.capU + 1
  else
    let start := probeIdxNat fp63 s.mask
    probeSlot s.slots s.mask s.capU s.hMaskSize fp63 start (usize_and_lt s.hMaskSize _) s.cap

/-- Insert `fp63` known to be absent (after `probeIfAbsent` returned `slot ≠ s.capU`).
    Writes directly to `slot` without re-probing unless table growth is needed! -/
@[inline] def insertAbsentAt (s : FastFp63Set) (slot : USize) (fp63 : Nat) : FastFp63Set :=
  if fp63 == 0 then
    { s with hasZero := true }
  else if s.count ≥ s.threshold then
    (s.grow.insert fp63).1
  else
    let { slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask } := s
    if hNew : slot.toNat < slots.size then
      let slots' := slots.uset slot fp63 hNew
      have hMS' : mask.toNat < slots'.size := by rw [Array.size_uset]; exact hMaskSize
      { slots := slots', cap, capU, mask, count := count + 1, threshold, hasZero,
        hMaskSize := hMS', hCapMask }
    else
      { slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask }

@[inline] def insertUInt64 (s : FastFp63Set) (fp64 : UInt64) : FastFp63Set × Bool :=
  s.insert (fp63OfUInt64 fp64)

/-- Unpacked zero-allocation batch insert of `n` packed 64-bit fps (projected to 63-bit tagged `Nat`)
    with parallel `stride`-byte states, appending only newly discovered states to `outStates`. -/
def insertBatch (s : FastFp63Set) (fps : ByteArray) (states : ByteArray) (stride : Nat)
    (n : Nat) (outStates : ByteArray) : FastFp63Set × ByteArray × Nat :=
  let { slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask } := s
  go slots cap capU mask count threshold hasZero hMaskSize hCapMask 0 n outStates 0
where
  go (slots : Array Nat) (cap : Nat) (capU mask : USize) (count threshold : Nat) (hasZero : Bool)
      (hMaskSize : mask.toNat < slots.size) (hCapMask : mask.toNat + 1 = cap)
      (i n : Nat) (outStates : ByteArray) (added : Nat) :
      FastFp63Set × ByteArray × Nat :=
    if i < n then
      let key := fp63OfUInt64 (readUInt64LE fps (i * 8))
      if key == 0 then
        if hasZero then
          go slots cap capU mask count threshold hasZero hMaskSize hCapMask (i + 1) n outStates added
        else
          let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
          go slots cap capU mask count threshold true hMaskSize hCapMask (i + 1) n outStates' (added + 1)
      else
        if count ≥ threshold then
          let sGrown := FastFp63Set.grow { slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask }
          let { slots := sl2, cap := c2, capU := cu2, mask := m2, count := cnt2, threshold := th2,
                hasZero := hz2, hMaskSize := hms2, hCapMask := hcm2 } := sGrown
          let start := probeIdxNat key m2
          let idx := probeSlot sl2 m2 cu2 hms2 key start (usize_and_lt hms2 _) c2
          if hNew : idx.toNat < sl2.size then
            let sl3 := sl2.uset idx key hNew
            have hms3 : m2.toNat < sl3.size := by rw [Array.size_uset]; exact hms2
            let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
            go sl3 c2 cu2 m2 (cnt2 + 1) th2 hz2 hms3 hcm2 (i + 1) n outStates' (added + 1)
          else
            go sl2 c2 cu2 m2 cnt2 th2 hz2 hms2 hcm2 (i + 1) n outStates added
        else
          let start := probeIdxNat key mask
          let idx := probeSlot slots mask capU hMaskSize key start (usize_and_lt hMaskSize _) cap
          if hNew : idx.toNat < slots.size then
            let slots' := slots.uset idx key hNew
            have hMS' : mask.toNat < slots'.size := by rw [Array.size_uset]; exact hMaskSize
            let outStates' := ByteArray.copySlice states (i * stride) outStates outStates.size stride false
            go slots' cap capU mask (count + 1) threshold hasZero hMS' hCapMask (i + 1) n outStates' (added + 1)
          else
            go slots cap capU mask count threshold hasZero hMaskSize hCapMask (i + 1) n outStates added
    else
      ({ slots, cap, capU, mask, count, threshold, hasZero, hMaskSize, hCapMask }, outStates, added)
  termination_by n - i

end FastFp63Set

-- ============================================================================
-- 5. `StateArena`: Contiguous Fixed-Stride `ByteArray` State Buffer
-- ============================================================================

/-- Contiguous flat byte buffer storing fixed-stride encoded states.
    Every push copies `stride` bytes via `ByteArray.copySlice ... (exact := false)`
    for amortized O(1) `memcpy` with zero per-state heap allocation. -/
structure StateArena where
  stride : Nat
  data   : ByteArray
  count  : Nat
  deriving Inhabited

namespace StateArena

def empty (stride : Nat) (initCapStates : Nat := 1024) : StateArena :=
  { stride := stride
    data   := ByteArray.emptyWithCapacity (stride * initCapStates)
    count  := 0 }

@[inline] def pushState (arena : StateArena) (stateBuf : ByteArray) (srcOff : Nat := 0) :
    StateArena :=
  let { stride, data, count } := arena
  let data' := ByteArray.copySlice stateBuf srcOff data data.size stride false
  { stride, data := data', count := count + 1 }

/-- Extract state `idx` into a fresh `ByteArray` of length `stride`. -/
@[inline] def getStateBytes (arena : StateArena) (idx : Nat) : ByteArray :=
  arena.data.extract (idx * arena.stride) ((idx + 1) * arena.stride)

/-- Copy state `idx` into a reusable `stride`-byte destination buffer in place. -/
@[inline] def copyStateInto (arena : StateArena) (idx : Nat) (dst : ByteArray) : ByteArray :=
  ByteArray.copySlice arena.data (idx * arena.stride) dst 0 arena.stride true

@[inline] def hashState (arena : StateArena) (idx : Nat) : UInt64 :=
  hashByteSlice64 arena.data (idx * arena.stride) arena.stride

end StateArena

-- ============================================================================
-- 6. Sharded MapReduce Parallel Fingerprint Sets (`ShardedFpSet` / `ShardedFp63Set`)
-- ============================================================================

/-- Per-worker local bucket destined for a single shard during MapReduce BFS expansion. -/
structure ShardBucket where
  fps    : ByteArray   -- packed LE `UInt64` keys (8 bytes each)
  states : ByteArray   -- packed fixed-stride states (`stride` bytes each)
  count  : Nat
  deriving Inhabited

namespace ShardBucket

def empty (stride : Nat) (initCap : Nat := 64) : ShardBucket :=
  { fps    := ByteArray.emptyWithCapacity (initCap * 8)
    states := ByteArray.emptyWithCapacity (initCap * stride)
    count  := 0 }

@[inline] def push (b : ShardBucket) (fp : UInt64) (stateBuf : ByteArray)
    (srcOff stride : Nat) : ShardBucket :=
  let { fps, states, count } := b
  let fps' := pushUInt64LE fps fp
  let states' := ByteArray.copySlice stateBuf srcOff states states.size stride false
  { fps := fps', states := states', count := count + 1 }

end ShardBucket

/-- Sharded open-addressing 64-bit hash set (`2^shardBits` shards indexed by top bits of key).
    Designed for zero-lock-contention multi-threaded MapReduce BFS via `Task.spawn`. -/
structure ShardedFpSet where
  shardBits : Nat
  numShards : Nat
  shardMask : Nat
  shards    : Array FastFpSet
  deriving Inhabited

namespace ShardedFpSet

/-- Create a sharded 64-bit table (default `2^6 = 64` shards, `2^10 = 1024` initial slots/shard). -/
def empty (shardBits : Nat := 6) (perShardCapLog2 : Nat := 10) : ShardedFpSet :=
  let bits := if shardBits == 0 then 1 else if shardBits > 10 then 10 else shardBits
  let n := 1 <<< bits
  let shards := Array.ofFn (n := n) fun _ => FastFpSet.empty perShardCapLog2
  { shardBits := bits
    numShards := n
    shardMask := n - 1
    shards    := shards }

/-- Shard index from the top `shardBits` of the 64-bit fingerprint. -/
@[inline] def shardIndex (shardBits shardMask : Nat) (fp : UInt64) : Nat :=
  (fp >>> (64 - shardBits).toUInt64).toNat &&& shardMask

@[inline] def shardOf (s : ShardedFpSet) (fp : UInt64) : Nat :=
  shardIndex s.shardBits s.shardMask fp

/-- Total distinct keys across all shards. -/
def size (s : ShardedFpSet) : Nat :=
  s.shards.foldl (fun acc sh => acc + sh.size) 0

/-- Read-only membership test (safe to invoke concurrently from many threads!). -/
@[inline] def contains (s : ShardedFpSet) (fp : UInt64) : Bool :=
  let idx := s.shardOf fp
  (s.shards[idx]!).contains fp

/-- Single-threaded insert (mutates target shard in-place via unique ownership). -/
@[inline] def insert (s : ShardedFpSet) (fp : UInt64) : ShardedFpSet × Bool :=
  let idx := s.shardOf fp
  let { shardBits, numShards, shardMask, shards } := s
  let sh := shards[idx]!
  -- Drop array's reference to `sh` before mutating so RC=1 (Perceus in-place update)!
  let shards := shards.set! idx (FastFpSet.empty 4)
  let (sh', isNew) := sh.insert fp
  let shards := shards.set! idx sh'
  ({ shardBits, numShards, shardMask, shards }, isNew)

/-- Merge a range of shards `[lo .. lo + ownedShards.size)` against all workers' buckets. -/
private def mergeShardGroup (ownedShards : Array FastFpSet) (lo : Nat)
    (workerBuckets : Array (Array ShardBucket)) (stride : Nat) :
    Array FastFpSet × ByteArray × Nat :=
  let n := ownedShards.size
  go ownedShards 0 n (ByteArray.emptyWithCapacity (stride * 256)) 0
where
  go (accShards : Array FastFpSet) (k n : Nat) (outStates : ByteArray) (added : Nat) :
      Array FastFpSet × ByteArray × Nat :=
    if k < n then
      let shardId := lo + k
      let sh := accShards[k]!
      let accShards := accShards.set! k (FastFpSet.empty 4)
      let (sh', outStates', added') := mergeWorkers sh shardId 0 workerBuckets.size outStates added
      let accShards := accShards.set! k sh'
      go accShards (k + 1) n outStates' added'
    else
      (accShards, outStates, added)
  termination_by n - k
  mergeWorkers (sh : FastFpSet) (shardId w numW : Nat) (outStates : ByteArray) (added : Nat) :
      FastFpSet × ByteArray × Nat :=
    if w < numW then
      let b := (workerBuckets[w]!)[shardId]!
      if b.count == 0 then
        mergeWorkers sh shardId (w + 1) numW outStates added
      else
        let (sh', outStates', d) := sh.insertBatch b.fps b.states stride b.count outStates
        mergeWorkers sh' shardId (w + 1) numW outStates' (added + d)
    else
      (sh, outStates, added)
  termination_by numW - w

/-- Partition an array of shards into `numGroups` disjoint owned sub-arrays,
    releasing the original array so every sub-array shard has Perceus RC=1. -/
private def splitShardsOwned (shards : Array FastFpSet) (numGroups : Nat) :
    Array (Nat × Array FastFpSet) :=
  let total := shards.size
  let groups := if numGroups == 0 then 1 else if numGroups > total then total else numGroups
  let base := total / groups
  let rem := total % groups
  let rec build (src : Array FastFpSet) (g start : Nat)
      (acc : Array (Nat × Array FastFpSet)) : Array (Nat × Array FastFpSet) :=
    if g < groups then
      let len := base + (if g < rem then 1 else 0)
      let (src', chunk) := takeRange src start len (Array.mkEmpty len)
      build src' (g + 1) (start + len) (acc.push (start, chunk))
    else
      acc
  termination_by groups - g
  build shards 0 0 (Array.mkEmpty groups)
where
  takeRange (src : Array FastFpSet) (pos remaining : Nat) (dst : Array FastFpSet) :
      Array FastFpSet × Array FastFpSet :=
    match remaining with
    | 0 => (src, dst)
    | r + 1 =>
      let sh := src[pos]!
      let src := src.set! pos (FastFpSet.empty 4)
      takeRange src (pos + 1) r (dst.push sh)

/-- Parallel zero-lock-contention MapReduce shard merge across `numWorkers` threads.
    Returns `(updatedSet, nextFrontierChunks, totalNewStates)`.
    Each worker group exclusively owns its shards (RC=1) so every insert mutates in place. -/
def mergeBucketsParallel (s : ShardedFpSet) (workerBuckets : Array (Array ShardBucket))
    (stride : Nat) (numWorkers : Nat) : IO (ShardedFpSet × Array ByteArray × Nat) := do
  let { shardBits, numShards, shardMask, shards } := s
  let groups := splitShardsOwned shards numWorkers
  if groups.size <= 1 then
    let (lo, owned) := groups[0]!
    let (mergedShards, newBytes, added) := mergeShardGroup owned lo workerBuckets stride
    let nextChunks := if added > 0 then #[newBytes] else #[]
    return ({ shardBits, numShards, shardMask, shards := mergedShards }, nextChunks, added)
  else
    let mut tasks : Array (Task (Array FastFpSet × ByteArray × Nat)) := Array.mkEmpty groups.size
    for (lo, owned) in groups do
      let t := Task.spawn fun _ =>
        mergeShardGroup owned lo workerBuckets stride
      tasks := tasks.push t
    let mut mergedAll : Array FastFpSet := Array.mkEmpty numShards
    let mut nextChunks : Array ByteArray := Array.mkEmpty groups.size
    let mut totalAdded : Nat := 0
    for t in tasks do
      let (partShards, newBytes, added) := t.get
      mergedAll := mergedAll ++ partShards
      if added > 0 then
        nextChunks := nextChunks.push newBytes
        totalAdded := totalAdded + added
    return ({ shardBits, numShards, shardMask, shards := mergedAll }, nextChunks, totalAdded)

end ShardedFpSet

-- ============================================================================
-- 7. Sharded 63-Bit Tagged-Scalar MapReduce Table (`ShardedFp63Set`)
-- ============================================================================

/-- Sharded Veil-style 63-bit tagged-scalar hash set for ultra-fast parallel MapReduce BFS. -/
structure ShardedFp63Set where
  shardBits : Nat
  numShards : Nat
  shardMask : Nat
  shards    : Array FastFp63Set
  deriving Inhabited

namespace ShardedFp63Set

def empty (shardBits : Nat := 6) (perShardCapLog2 : Nat := 10) : ShardedFp63Set :=
  let bits := if shardBits == 0 then 1 else if shardBits > 10 then 10 else shardBits
  let n := 1 <<< bits
  let shards := Array.ofFn (n := n) fun _ => FastFp63Set.empty perShardCapLog2
  { shardBits := bits
    numShards := n
    shardMask := n - 1
    shards    := shards }

@[inline] def shardOf (s : ShardedFp63Set) (fp : UInt64) : Nat :=
  ShardedFpSet.shardIndex s.shardBits s.shardMask fp

def size (s : ShardedFp63Set) : Nat :=
  s.shards.foldl (fun acc sh => acc + sh.size) 0

@[inline] def contains (s : ShardedFp63Set) (fp : UInt64) : Bool :=
  (s.shards[s.shardOf fp]!).containsUInt64 fp

@[inline] def insert (s : ShardedFp63Set) (fp : UInt64) : ShardedFp63Set × Bool :=
  let idx := s.shardOf fp
  let { shardBits, numShards, shardMask, shards } := s
  let sh := shards[idx]!
  let shards := shards.set! idx (FastFp63Set.empty 4)
  let (sh', isNew) := sh.insertUInt64 fp
  let shards := shards.set! idx sh'
  ({ shardBits, numShards, shardMask, shards }, isNew)

private def mergeShardGroup63 (ownedShards : Array FastFp63Set) (lo : Nat)
    (workerBuckets : Array (Array ShardBucket)) (stride : Nat) :
    Array FastFp63Set × ByteArray × Nat :=
  let n := ownedShards.size
  go ownedShards 0 n (ByteArray.emptyWithCapacity (stride * 256)) 0
where
  go (accShards : Array FastFp63Set) (k n : Nat) (outStates : ByteArray) (added : Nat) :
      Array FastFp63Set × ByteArray × Nat :=
    if k < n then
      let shardId := lo + k
      let sh := accShards[k]!
      let accShards := accShards.set! k (FastFp63Set.empty 4)
      let (sh', outStates', added') := mergeWorkers sh shardId 0 workerBuckets.size outStates added
      let accShards := accShards.set! k sh'
      go accShards (k + 1) n outStates' added'
    else
      (accShards, outStates, added)
  termination_by n - k
  mergeWorkers (sh : FastFp63Set) (shardId w numW : Nat) (outStates : ByteArray) (added : Nat) :
      FastFp63Set × ByteArray × Nat :=
    if w < numW then
      let b := (workerBuckets[w]!)[shardId]!
      if b.count == 0 then
        mergeWorkers sh shardId (w + 1) numW outStates added
      else
        let (sh', outStates', d) := sh.insertBatch b.fps b.states stride b.count outStates
        mergeWorkers sh' shardId (w + 1) numW outStates' (added + d)
    else
      (sh, outStates, added)
  termination_by numW - w

private def splitShardsOwned63 (shards : Array FastFp63Set) (numGroups : Nat) :
    Array (Nat × Array FastFp63Set) :=
  let total := shards.size
  let groups := if numGroups == 0 then 1 else if numGroups > total then total else numGroups
  let base := total / groups
  let rem := total % groups
  let rec build (src : Array FastFp63Set) (g start : Nat)
      (acc : Array (Nat × Array FastFp63Set)) : Array (Nat × Array FastFp63Set) :=
    if g < groups then
      let len := base + (if g < rem then 1 else 0)
      let (src', chunk) := takeRange src start len (Array.mkEmpty len)
      build src' (g + 1) (start + len) (acc.push (start, chunk))
    else
      acc
  termination_by groups - g
  build shards 0 0 (Array.mkEmpty groups)
where
  takeRange (src : Array FastFp63Set) (pos remaining : Nat) (dst : Array FastFp63Set) :
      Array FastFp63Set × Array FastFp63Set :=
    match remaining with
    | 0 => (src, dst)
    | r + 1 =>
      let sh := src[pos]!
      let src := src.set! pos (FastFp63Set.empty 4)
      takeRange src (pos + 1) r (dst.push sh)

def mergeBucketsParallel (s : ShardedFp63Set) (workerBuckets : Array (Array ShardBucket))
    (stride : Nat) (numWorkers : Nat) : IO (ShardedFp63Set × Array ByteArray × Nat) := do
  let { shardBits, numShards, shardMask, shards } := s
  let groups := splitShardsOwned63 shards numWorkers
  if groups.size <= 1 then
    let (lo, owned) := groups[0]!
    let (mergedShards, newBytes, added) := mergeShardGroup63 owned lo workerBuckets stride
    let nextChunks := if added > 0 then #[newBytes] else #[]
    return ({ shardBits, numShards, shardMask, shards := mergedShards }, nextChunks, added)
  else
    let mut tasks : Array (Task (Array FastFp63Set × ByteArray × Nat)) := Array.mkEmpty groups.size
    for (lo, owned) in groups do
      let t := Task.spawn fun _ =>
        mergeShardGroup63 owned lo workerBuckets stride
      tasks := tasks.push t
    let mut mergedAll : Array FastFp63Set := Array.mkEmpty numShards
    let mut nextChunks : Array ByteArray := Array.mkEmpty groups.size
    let mut totalAdded : Nat := 0
    for t in tasks do
      let (partShards, newBytes, added) := t.get
      mergedAll := mergedAll ++ partShards
      if added > 0 then
        nextChunks := nextChunks.push newBytes
        totalAdded := totalAdded + added
    return ({ shardBits, numShards, shardMask, shards := mergedAll }, nextChunks, totalAdded)

end ShardedFp63Set

-- ============================================================================
-- 8. Compact Parent Trace Logs (Veil `LogEntry` & `tla-ts` 1-Bit `BitTraceLog`)
-- ============================================================================

/-- Sentinel indicating an initial state with no parent. -/
def noParentIdx : UInt32 := 0xffffffff

/-- Sentinel indicating an initial state with no action. -/
def noActionIdx : UInt32 := 0xffffffff

/-- Compact decoded parent-pointer log entry (Veil pattern). -/
structure LogEntry where
  parentIdx : UInt32
  actionIdx : UInt32
  succIdx   : UInt32 := 0
  deriving Repr, BEq, Inhabited

/-- Flat `ByteArray`-backed parent log storing 8 bytes per state `(parentIdx, actionIdx)`.
    Eliminates per-state heap objects and reconstructs violation traces in O(depth) time. -/
structure CompactTraceLog where
  data  : ByteArray
  count : Nat
  deriving Inhabited

namespace CompactTraceLog

def empty (initCap : Nat := 4096) : CompactTraceLog :=
  { data := ByteArray.emptyWithCapacity (initCap * 8), count := 0 }

@[inline] def pushInit (log : CompactTraceLog) : CompactTraceLog :=
  let { data, count } := log
  let data := pushUInt32LE data noParentIdx
  let data := pushUInt32LE data noActionIdx
  { data, count := count + 1 }

@[inline] def pushStep (log : CompactTraceLog) (parentIdx actionIdx : UInt32) : CompactTraceLog :=
  let { data, count } := log
  let data := pushUInt32LE data parentIdx
  let data := pushUInt32LE data actionIdx
  { data, count := count + 1 }

@[inline] def getParent (log : CompactTraceLog) (stateIdx : Nat) : UInt32 :=
  readUInt32LE log.data (stateIdx * 8)

@[inline] def getAction (log : CompactTraceLog) (stateIdx : Nat) : UInt32 :=
  readUInt32LE log.data (stateIdx * 8 + 4)

/-- Reconstruct the path of `(stateIdx, incomingActionIdx)` from initial state to `targetIdx`. -/
def reconstructPath (log : CompactTraceLog) (targetIdx : Nat) : Array (Nat × UInt32) :=
  let rev := go targetIdx log.count #[]
  rev.reverse
where
  go (cur fuel : Nat) (acc : Array (Nat × UInt32)) : Array (Nat × UInt32) :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      if cur >= log.count then
        acc
      else
        let p := log.getParent cur
        let act := log.getAction cur
        let acc := acc.push (cur, act)
        if p == noParentIdx then acc else go p.toNat fuel' acc

end CompactTraceLog

/-- Ultra-compact 1-bit-per-discovery + 1-bit-per-parent-end trace log (matching `tla-ts`'s `finds`).
    Costs only 2 bits per distinct state (~70 KiB for 282,251 states!) while supporting exact
    parent-index reconstruction on violation. -/
structure BitTraceLog where
  bytes    : ByteArray
  curByte  : UInt8
  bitPos   : UInt8
  numBits  : Nat
  numInits : Nat
  deriving Inhabited

namespace BitTraceLog

def empty (numInits : Nat := 0) (initByteCap : Nat := 1024) : BitTraceLog :=
  { bytes    := ByteArray.emptyWithCapacity initByteCap
    curByte  := 0
    bitPos   := 0
    numBits  := 0
    numInits := numInits }

@[inline] def pushBit (log : BitTraceLog) (isOne : Bool) : BitTraceLog :=
  let { bytes, curByte, bitPos, numBits, numInits } := log
  let curByte' := if isOne then curByte ||| ((1 : UInt8) <<< bitPos) else curByte
  if bitPos == 7 then
    { bytes := bytes.push curByte', curByte := 0, bitPos := 0, numBits := numBits + 1, numInits }
  else
    { bytes, curByte := curByte', bitPos := bitPos + 1, numBits := numBits + 1, numInits }

@[inline] def pushChild (log : BitTraceLog) : BitTraceLog := log.pushBit true
@[inline] def pushParentEnd (log : BitTraceLog) : BitTraceLog := log.pushBit false

@[inline] def getBit (log : BitTraceLog) (bitIdx : Nat) : Bool :=
  let byteIdx := bitIdx / 8
  let shift := (bitIdx % 8).toUInt8
  let b := if byteIdx < log.bytes.size then log.bytes.get! byteIdx else log.curByte
  ((b >>> shift) &&& 1) != 0

def findParent? (log : BitTraceLog) (targetIdx : Nat) : Option Nat :=
  if targetIdx < log.numInits then
    none
  else
    let targetOnes := targetIdx - log.numInits + 1
    go 0 0 0 targetOnes
where
  go (bitIdx ones zeros targetOnes : Nat) : Option Nat :=
    if bitIdx < log.numBits then
      if log.getBit bitIdx then
        let ones' := ones + 1
        if ones' == targetOnes then some zeros
        else go (bitIdx + 1) ones' zeros targetOnes
      else
        go (bitIdx + 1) ones (zeros + 1) targetOnes
    else
      none
  termination_by log.numBits - bitIdx

def reconstructStateIndices (log : BitTraceLog) (targetIdx : Nat) : Array Nat :=
  (go targetIdx (targetIdx + 1) #[]).reverse
where
  go (cur fuel : Nat) (acc : Array Nat) : Array Nat :=
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      let acc := acc.push cur
      match log.findParent? cur with
      | none => acc
      | some p => go p fuel' acc

end BitTraceLog

-- ============================================================================
-- 9. `ExactStateTable`: Collision-Free Open-Addressing State Table
-- ============================================================================

/-- Exact, collision-free open-addressing state table for interpreter, statechart,
    and small-model exact modes.
    Each hash slot packs `(hash31 <<< 32) ||| (stateIdx + 1)` into a single 63-bit
    tagged-scalar `Nat` (zero heap allocation per slot!), verifying exact state equality
    via `eq` whenever the 31-bit hash tag matches. -/
structure ExactStateTable (S : Type) where
  slots     : Array Nat
  cap       : Nat
  mask      : USize
  threshold : Nat
  states    : Array S
  deriving Inhabited

namespace ExactStateTable

@[inline] private def packSlot (h31 : Nat) (idxPlus1 : Nat) : Nat :=
  ((h31 &&& 0x7fffffff) <<< 32) ||| (idxPlus1 &&& 0xffffffff)

@[inline] private def slotHash31 (entry : Nat) : Nat :=
  entry >>> 32

@[inline] private def slotIdxPlus1 (entry : Nat) : Nat :=
  entry &&& 0xffffffff

@[inline] private def hash31OfUInt64 (h : UInt64) : Nat :=
  (splitMix64 h).toNat &&& 0x7fffffff

def empty {S : Type} (capLog2 : Nat := 12) : ExactStateTable S :=
  let bits := if capLog2 < 4 then 4 else if capLog2 > 26 then 26 else capLog2
  let cap := 1 <<< bits
  { slots     := Array.replicate cap 0
    cap       := cap
    mask      := (cap - 1).toUSize
    threshold := (cap * 5) / 8
    states    := Array.mkEmpty (cap / 2) }

@[inline] def size {S : Type} (t : ExactStateTable S) : Nat :=
  t.states.size

@[inline] def getState! {S : Type} [Inhabited S] (t : ExactStateTable S) (idx : Nat) : S :=
  t.states[idx]!

/-- Look up `s` by its 64-bit hash `h` and exact equality predicate `eq`. -/
@[specialize eq] def findIdx? {S : Type} [Inhabited S] (t : ExactStateTable S)
    (eq : S → S → Bool) (h : UInt64) (s : S) : Option Nat :=
  let h31 := hash31OfUInt64 h
  let start := h31.toUSize &&& t.mask
  go t.slots t.states t.mask h31 start t.cap
where
  go (slots : Array Nat) (states : Array S) (mask : USize) (h31 : Nat)
      (slot : USize) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let entry := slots.getD slot.toNat 0
      if entry == 0 then
        none
      else
        let idx := slotIdxPlus1 entry - 1
        if slotHash31 entry == h31 && eq states[idx]! s then
          some idx
        else
          go slots states mask h31 ((slot + 1) &&& mask) fuel'

private def insertFreshEntry (slots : Array Nat) (mask : USize) (entry : Nat)
    (slot : USize) (fuel : Nat) : Array Nat :=
  match fuel with
  | 0 => slots
  | fuel' + 1 =>
    let idx := slot.toNat
    if slots.getD idx 0 == 0 then
      slots.set! idx entry
    else
      insertFreshEntry slots mask entry ((slot + 1) &&& mask) fuel'

@[noinline] def grow {S : Type} (t : ExactStateTable S) : ExactStateTable S :=
  let newCap := t.cap * 2
  let newMask := (newCap - 1).toUSize
  let newSlots := rehashLoop t.slots t.cap 0 (Array.replicate newCap 0) newMask newCap
  { t with
    slots     := newSlots
    cap       := newCap
    mask      := newMask
    threshold := (newCap * 5) / 8 }
where
  rehashLoop (old : Array Nat) (oldCap i : Nat) (dst : Array Nat)
      (newMask : USize) (newCap : Nat) : Array Nat :=
    if i < oldCap then
      let entry := old.getD i 0
      let dst :=
        if entry == 0 then dst
        else
          let h31 := slotHash31 entry
          insertFreshEntry dst newMask entry (h31.toUSize &&& newMask) newCap
      rehashLoop old oldCap (i + 1) dst newMask newCap
    else
      dst
  termination_by oldCap - i

/-- Insert `s` if absent; returns `(table', stateIdx, isNew)`. -/
@[specialize eq] def insertIfAbsent {S : Type} [Inhabited S] (t : ExactStateTable S)
    (eq : S → S → Bool) (h : UInt64) (s : S) : ExactStateTable S × Nat × Bool :=
  let t := if t.states.size ≥ t.threshold then t.grow else t
  let h31 := hash31OfUInt64 h
  let { slots, cap, mask, threshold, states } := t
  let start := h31.toUSize &&& mask
  probe slots states cap mask threshold h31 start cap
where
  probe (slots : Array Nat) (states : Array S) (cap : Nat) (mask : USize) (threshold : Nat)
      (h31 : Nat) (slot : USize) (fuel : Nat) : ExactStateTable S × Nat × Bool :=
    match fuel with
    | 0 => ({ slots, cap, mask, threshold, states }, 0, false)
    | fuel' + 1 =>
      let pos := slot.toNat
      let entry := slots.getD pos 0
      if entry == 0 then
        let newIdx := states.size
        let states' := states.push s
        let slots' := slots.set! pos (packSlot h31 (newIdx + 1))
        ({ slots := slots', cap, mask, threshold, states := states' }, newIdx, true)
      else
        let idx := slotIdxPlus1 entry - 1
        if slotHash31 entry == h31 && eq states[idx]! s then
          ({ slots, cap, mask, threshold, states }, idx, false)
        else
          probe slots states cap mask threshold h31 ((slot + 1) &&& mask) fuel'

end ExactStateTable

end Tla.Engine
