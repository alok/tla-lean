/-
  Tla/Proofs/Bitmask.lean
  Kernel-verified 64-element bitset backed by an unboxed `UInt64`, with SWAR popcount
  and zero-sorry, zero-custom-axiom refinement proofs against `Fin 64 → Bool`.
-/

namespace Tla.Proofs

/-- A 64-element finite bitset stored as a single unboxed `UInt64`. -/
structure BitSet64 where
  bits : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited, Hashable

namespace BitSet64

@[inline] def empty : BitSet64 := ⟨0⟩

@[inline] def singleton (i : Fin 64) : BitSet64 :=
  ⟨(1 : UInt64) <<< i.val.toUInt64⟩

@[inline] def insert (s : BitSet64) (i : Fin 64) : BitSet64 :=
  ⟨s.bits ||| ((1 : UInt64) <<< i.val.toUInt64)⟩

@[inline] def erase (s : BitSet64) (i : Fin 64) : BitSet64 :=
  ⟨s.bits &&& ~~~((1 : UInt64) <<< i.val.toUInt64)⟩

@[inline] def mem (s : BitSet64) (i : Fin 64) : Bool :=
  ((s.bits >>> i.val.toUInt64) &&& (1 : UInt64)) == (1 : UInt64)

@[inline] def union (a b : BitSet64) : BitSet64 :=
  ⟨a.bits ||| b.bits⟩

@[inline] def inter (a b : BitSet64) : BitSet64 :=
  ⟨a.bits &&& b.bits⟩

@[inline] def diff (a b : BitSet64) : BitSet64 :=
  ⟨a.bits &&& ~~~b.bits⟩

@[inline] def isSubset (a b : BitSet64) : Bool :=
  (a.bits &&& ~~~b.bits) == (0 : UInt64)

@[inline] def isEmpty (a : BitSet64) : Bool :=
  a.bits == (0 : UInt64)

@[inline] def disjoint (a b : BitSet64) : Bool :=
  (a.bits &&& b.bits) == (0 : UInt64)

/-- Fast branchless SWAR (SIMD Within A Register) popcount on `UInt64`. -/
@[inline] def popcount64 (x : UInt64) : Nat :=
  let x1 : UInt64 := x - ((x >>> (1 : UInt64)) &&& (0x5555555555555555 : UInt64))
  let x2 : UInt64 :=
    (x1 &&& (0x3333333333333333 : UInt64)) +
    ((x1 >>> (2 : UInt64)) &&& (0x3333333333333333 : UInt64))
  let x3 : UInt64 := (x2 + (x2 >>> (4 : UInt64))) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((x3 * (0x0101010101010101 : UInt64)) >>> (56 : UInt64)).toNat

@[inline] def card (s : BitSet64) : Nat :=
  popcount64 s.bits

@[inline] def ofFinList (xs : List (Fin 64)) : BitSet64 :=
  xs.foldl (fun acc i => acc.insert i) empty

def toFinListAux (s : BitSet64) : (n : Nat) → n ≤ 64 → List (Fin 64) → List (Fin 64)
  | 0, _, acc => acc
  | n + 1, h, acc =>
    let idx : Fin 64 := ⟨n, by omega⟩
    let acc' := if s.mem idx then idx :: acc else acc
    toFinListAux s n (by omega) acc'

@[inline] def toFinList (s : BitSet64) : List (Fin 64) :=
  toFinListAux s 64 (Nat.le_refl 64) []

@[inline] def fold {α : Type _} (s : BitSet64) (init : α) (f : α → Fin 64 → α) : α :=
  let rec go (n : Nat) (acc : α) : α :=
    if h : n < 64 then
      let idx : Fin 64 := ⟨n, h⟩
      let acc' := if s.mem idx then f acc idx else acc
      go (n + 1) acc'
    else
      acc
  termination_by 64 - n
  go 0 init

/-! ### Nat-indexed convenience helpers for hot typed-tier loops -/

@[inline] def memNat (s : BitSet64) (i : Nat) : Bool :=
  if h : i < 64 then s.mem ⟨i, h⟩ else false

@[inline] def insertNat (s : BitSet64) (i : Nat) : BitSet64 :=
  if h : i < 64 then s.insert ⟨i, h⟩ else s

@[inline] def eraseNat (s : BitSet64) (i : Nat) : BitSet64 :=
  if h : i < 64 then s.erase ⟨i, h⟩ else s

@[inline] def singletonNat (i : Nat) : BitSet64 :=
  if h : i < 64 then singleton ⟨i, h⟩ else empty

/-! ### Low-level `UInt64` / `BitVec 64` bridge lemmas -/

private theorem toBitVec_toUInt64_mod64 (i : Fin 64) :
    (i.val.toUInt64.toBitVec % (64 : BitVec 64)).toNat = i.val := by
  have hi : i.val < 64 := i.isLt
  have h1 : i.val.toUInt64.toBitVec.toNat = i.val := by
    rw [UInt64.toNat_toBitVec, Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have h64 : (64 : BitVec 64).toNat = 64 := by decide
  rw [BitVec.toNat_umod, h1, h64]
  exact Nat.mod_eq_of_lt hi

private theorem toBitVec_shiftLeft_fin (x : UInt64) (i : Fin 64) :
    (x <<< i.val.toUInt64).toBitVec = x.toBitVec <<< i.val := by
  rw [UInt64.toBitVec_shiftLeft]
  change x.toBitVec <<< (i.val.toUInt64.toBitVec % (64 : BitVec 64)).toNat = x.toBitVec <<< i.val
  rw [toBitVec_toUInt64_mod64]

private theorem toBitVec_shiftRight_fin (x : UInt64) (i : Fin 64) :
    (x >>> i.val.toUInt64).toBitVec = x.toBitVec >>> i.val := by
  rw [UInt64.toBitVec_shiftRight]
  change x.toBitVec >>> (i.val.toUInt64.toBitVec % (64 : BitVec 64)).toNat = x.toBitVec >>> i.val
  rw [toBitVec_toUInt64_mod64]

private theorem toBitVec_complement' (x : UInt64) :
    (~~~x).toBitVec = ~~~x.toBitVec := by
  cases x
  rfl

private theorem getLsbD_zero_64 (k : Nat) :
    ((0 : UInt64).toBitVec).getLsbD k = false := by
  change (0#64).getLsbD k = false
  exact BitVec.getLsbD_zero

private theorem getLsbD_one_64 (k : Nat) :
    ((1 : UInt64).toBitVec).getLsbD k = decide (k = 0) := by
  change (BitVec.ofNat 64 1).getLsbD k = decide (k = 0)
  rw [BitVec.getLsbD_ofNat]
  cases k with
  | zero => decide
  | succ m =>
    have hdiv : 1 / 2 ^ (m + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem getLsbD_shiftLeft_one (i j : Fin 64) :
    (((1 : UInt64) <<< i.val.toUInt64).toBitVec).getLsbD j.val = decide (j = i) := by
  rw [toBitVec_shiftLeft_fin, BitVec.getLsbD_shiftLeft, getLsbD_one_64]
  have hi := i.isLt
  have hj := j.isLt
  by_cases hji : j = i
  · subst hji
    simp [hj]
  · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
    by_cases hlt : j.val < i.val
    · simp [hj, hlt, hji]
    · have hsub : j.val - i.val ≠ 0 := by omega
      simp [hj, hlt, hsub, hji]

/-- Fundamental bridge: `s.mem i` is identically `s.bits.toBitVec.getLsbD i.val`. -/
theorem mem_eq_getLsbD (s : BitSet64) (i : Fin 64) :
    s.mem i = s.bits.toBitVec.getLsbD i.val := by
  unfold mem
  have hbit : (((s.bits >>> i.val.toUInt64) &&& (1 : UInt64)).toBitVec).getLsbD 0 =
      s.bits.toBitVec.getLsbD i.val := by
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, toBitVec_shiftRight_fin,
      BitVec.getLsbD_ushiftRight, getLsbD_one_64]
    simp
  have hhi : ∀ k : Nat, k < 64 → k ≠ 0 →
      (((s.bits >>> i.val.toUInt64) &&& (1 : UInt64)).toBitVec).getLsbD k = false := by
    intro k _ hk
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_one_64]
    simp [hk]
  cases hval : s.bits.toBitVec.getLsbD i.val with
  | true =>
    have heq : ((s.bits >>> i.val.toUInt64) &&& (1 : UInt64)) = (1 : UInt64) := by
      rw [← UInt64.toBitVec_inj]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hbit, hval, getLsbD_one_64]; rfl
      · rw [hhi k hk hk0, getLsbD_one_64]
        simp [hk0]
    simp [heq]
  | false =>
    have heq : ((s.bits >>> i.val.toUInt64) &&& (1 : UInt64)) = (0 : UInt64) := by
      rw [← UInt64.toBitVec_inj]
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hbit, hval, getLsbD_zero_64]
      · rw [hhi k hk hk0, getLsbD_zero_64]
    simp [heq]

/-- Extensionality: two `BitSet64`s are equal iff they have the same membership predicate. -/
theorem ext {a b : BitSet64} (h : ∀ i : Fin 64, a.mem i = b.mem i) : a = b := by
  cases a with | mk ab =>
  cases b with | mk bb =>
  congr 1
  rw [← UInt64.toBitVec_inj]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hk' := h ⟨k, hk⟩
  simpa [mem_eq_getLsbD] using hk'

/-! ### Exact refinement theorems to `Fin 64 → Bool` -/

@[simp] theorem mem_empty (i : Fin 64) : empty.mem i = false := by
  rw [mem_eq_getLsbD]
  exact getLsbD_zero_64 i.val

@[simp] theorem mem_singleton (i j : Fin 64) : (singleton i).mem j = (j == i) := by
  rw [mem_eq_getLsbD]
  unfold singleton
  rw [getLsbD_shiftLeft_one]
  by_cases h : j = i <;> simp [h]

@[simp] theorem mem_insert (s : BitSet64) (i j : Fin 64) :
    (s.insert i).mem j = (s.mem j || (j == i)) := by
  rw [mem_eq_getLsbD, mem_eq_getLsbD]
  unfold insert
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, getLsbD_shiftLeft_one]
  by_cases h : j = i <;> simp [h]

@[simp] theorem mem_erase (s : BitSet64) (i j : Fin 64) :
    (s.erase i).mem j = (s.mem j && !(j == i)) := by
  rw [mem_eq_getLsbD, mem_eq_getLsbD]
  unfold erase
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, toBitVec_complement', BitVec.getLsbD_not,
    getLsbD_shiftLeft_one]
  have hj : j.val < 64 := j.isLt
  by_cases h : j = i <;> simp [hj, h]

@[simp] theorem mem_union (a b : BitSet64) (i : Fin 64) :
    (a.union b).mem i = (a.mem i || b.mem i) := by
  rw [mem_eq_getLsbD, mem_eq_getLsbD, mem_eq_getLsbD]
  unfold union
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or]

@[simp] theorem mem_inter (a b : BitSet64) (i : Fin 64) :
    (a.inter b).mem i = (a.mem i && b.mem i) := by
  rw [mem_eq_getLsbD, mem_eq_getLsbD, mem_eq_getLsbD]
  unfold inter
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and]

@[simp] theorem mem_diff (a b : BitSet64) (i : Fin 64) :
    (a.diff b).mem i = (a.mem i && !b.mem i) := by
  rw [mem_eq_getLsbD, mem_eq_getLsbD, mem_eq_getLsbD]
  unfold diff
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, toBitVec_complement', BitVec.getLsbD_not]
  simp [i.isLt]

theorem isEmpty_iff (a : BitSet64) :
    a.isEmpty = true ↔ ∀ i : Fin 64, a.mem i = false := by
  unfold isEmpty
  constructor
  · intro h i
    have h0 : a.bits = 0 := eq_of_beq h
    have : a = empty := by cases a; simp_all [empty]
    rw [this, mem_empty]
  · intro h
    have ha : a = empty := ext (fun i => by rw [h i, mem_empty])
    rw [ha]; rfl

theorem isSubset_iff (a b : BitSet64) :
    a.isSubset b = true ↔ ∀ i : Fin 64, a.mem i = true → b.mem i = true := by
  have hsub : a.isSubset b = (a.diff b).isEmpty := rfl
  rw [hsub, isEmpty_iff]
  constructor
  · intro h i hai
    have hdi := h i
    rw [mem_diff, hai] at hdi
    cases hbi : b.mem i <;> simp_all
  · intro h i
    rw [mem_diff]
    cases hai : a.mem i
    · simp
    · simp [h i hai]

theorem disjoint_iff (a b : BitSet64) :
    a.disjoint b = true ↔ ∀ i : Fin 64, ¬(a.mem i = true ∧ b.mem i = true) := by
  have hd : a.disjoint b = (a.inter b).isEmpty := rfl
  rw [hd, isEmpty_iff]
  constructor
  · intro h i ⟨ha, hb⟩
    have hi := h i
    rw [mem_inter, ha, hb] at hi
    contradiction
  · intro h i
    rw [mem_inter]
    cases ha : a.mem i <;> cases hb : b.mem i
    · rfl
    · rfl
    · rfl
    · exact absurd ⟨ha, hb⟩ (h i)

/-! ### Boolean algebra laws -/

theorem union_comm (a b : BitSet64) : a.union b = b.union a :=
  ext fun i => by simp [mem_union, Bool.or_comm]

theorem union_assoc (a b c : BitSet64) : (a.union b).union c = a.union (b.union c) :=
  ext fun i => by simp [mem_union, Bool.or_assoc]

theorem inter_comm (a b : BitSet64) : a.inter b = b.inter a :=
  ext fun i => by simp [mem_inter, Bool.and_comm]

theorem inter_assoc (a b c : BitSet64) : (a.inter b).inter c = a.inter (b.inter c) :=
  ext fun i => by simp [mem_inter, Bool.and_assoc]

theorem inter_union_distrib (a b c : BitSet64) :
    a.inter (b.union c) = (a.inter b).union (a.inter c) :=
  ext fun i => by simp [mem_inter, mem_union, Bool.and_or_distrib_left]

theorem union_empty (a : BitSet64) : a.union empty = a :=
  ext fun i => by simp [mem_union, mem_empty]

theorem empty_union (a : BitSet64) : empty.union a = a :=
  ext fun i => by simp [mem_union, mem_empty]

theorem inter_empty (a : BitSet64) : a.inter empty = empty :=
  ext fun i => by simp [mem_inter, mem_empty]

theorem union_self (a : BitSet64) : a.union a = a :=
  ext fun i => by simp [mem_union]

theorem inter_self (a : BitSet64) : a.inter a = a :=
  ext fun i => by simp [mem_inter]

theorem diff_self (a : BitSet64) : a.diff a = empty :=
  ext fun i => by simp [mem_diff, mem_empty]

theorem subset_refl (a : BitSet64) : a.isSubset a = true :=
  (isSubset_iff a a).2 fun _ h => h

theorem subset_trans {a b c : BitSet64}
    (hab : a.isSubset b = true) (hbc : b.isSubset c = true) :
    a.isSubset c = true :=
  (isSubset_iff a c).2 fun i ha => (isSubset_iff b c).1 hbc i ((isSubset_iff a b).1 hab i ha)

theorem subset_antisymm {a b : BitSet64}
    (hab : a.isSubset b = true) (hba : b.isSubset a = true) : a = b := by
  apply ext
  intro i
  have h1 := (isSubset_iff a b).1 hab i
  have h2 := (isSubset_iff b a).1 hba i
  cases ha : a.mem i <;> cases hb : b.mem i
  · rfl
  · exact absurd (h2 hb) (by rw [ha]; decide)
  · exact absurd (h1 ha) (by rw [hb]; decide)
  · rfl

/-! ### List conversion lemmas -/

private theorem mem_ofFinList_aux (init : BitSet64) (xs : List (Fin 64)) (j : Fin 64) :
    (xs.foldl (fun acc i => acc.insert i) init).mem j = (init.mem j || xs.contains j) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_insert, List.contains_cons, Bool.or_assoc]

theorem mem_ofFinList (xs : List (Fin 64)) (j : Fin 64) :
    (ofFinList xs).mem j = xs.contains j := by
  unfold ofFinList
  rw [mem_ofFinList_aux, mem_empty, Bool.false_or]

private theorem mem_toFinListAux (s : BitSet64) (n : Nat) (hn : n ≤ 64)
    (acc : List (Fin 64)) (j : Fin 64) :
    j ∈ toFinListAux s n hn acc ↔ (j.val < n ∧ s.mem j = true) ∨ j ∈ acc := by
  induction n generalizing acc with
  | zero =>
    simp [toFinListAux]
  | succ m ih =>
    unfold toFinListAux
    rw [ih (by omega)]
    constructor
    · intro h
      cases h with
      | inl hlt => exact Or.inl ⟨by omega, hlt.2⟩
      | inr hacc =>
        cases hm : s.mem ⟨m, by omega⟩ with
        | true =>
          simp only [hm, ite_true, List.mem_cons] at hacc
          cases hacc with
          | inl heq =>
            rw [heq]
            exact Or.inl ⟨by simp, hm⟩
          | inr hin => exact Or.inr hin
        | false =>
          simp only [hm, Bool.false_eq_true, ite_false] at hacc
          exact Or.inr hacc
    · intro h
      cases h with
      | inl hlt =>
        by_cases hjm : j.val = m
        · have hjEq : j = ⟨m, by omega⟩ := Fin.ext hjm
          right
          have hm : s.mem ⟨m, by omega⟩ = true := hjEq ▸ hlt.2
          simp only [hm, ite_true, List.mem_cons]
          exact Or.inl hjEq
        · exact Or.inl ⟨by omega, hlt.2⟩
      | inr hacc =>
        right
        cases s.mem ⟨m, by omega⟩ <;> simp [hacc]

theorem mem_toFinList (s : BitSet64) (j : Fin 64) :
    j ∈ s.toFinList ↔ s.mem j = true := by
  unfold toFinList
  rw [mem_toFinListAux]
  simp [j.isLt]

/-! ### Exact kernel-checked proof of 64-bit SWAR popcount (`card_eq_count`)

We decompose the 64-bit word into 8 independent bytes, verify the single-byte SWAR
formula over all 256 byte values via a 16×16 `decide` grid (recursion depth 16,
zero custom axioms), prove zero cross-byte borrow/carry across all 3 SWAR stages
via 8-bit `a + 256 * q` splitting, and close the `0x0101010101010101` horizontal sum
explicitly with linear arithmetic.
-/

private def byteSwar1 (b : Nat) : Nat := b - ((b / 2) &&& 0x55)
private def byteSwar2 (b : Nat) : Nat :=
  (byteSwar1 b &&& 0x33) + ((byteSwar1 b / 4) &&& 0x33)
private def byteSwar3 (b : Nat) : Nat :=
  (byteSwar2 b + (byteSwar2 b / 16)) &&& 0x0f
private def bytePop (b : Nat) : Nat :=
  (b % 2) + ((b / 2) % 2) + ((b / 4) % 2) + ((b / 8) % 2) +
  ((b / 16) % 2) + ((b / 32) % 2) + ((b / 64) % 2) + ((b / 128) % 2)

/-- Split any predicate on `b < 256` into a 16×16 grid so `decide` has recursion depth 16. -/
private theorem forall_byte_of_grid (P : Nat → Prop)
    (h : ∀ hi : Fin 16, ∀ lo : Fin 16, P (16 * hi.val + lo.val)) :
    ∀ b : Nat, b < 256 → P b := by
  intro b hb
  have h1 := h ⟨b / 16, by omega⟩ ⟨b % 16, by omega⟩
  have heq : 16 * (b / 16) + b % 16 = b := by omega
  simpa [heq] using h1

private theorem byte_swar_correct : ∀ b : Nat, b < 256 → byteSwar3 b = bytePop b :=
  forall_byte_of_grid _ (by decide)

private theorem byte_swar1_no_borrow : ∀ b : Nat, b < 256 → ((b / 2) &&& 0x55) ≤ b :=
  forall_byte_of_grid _ (by decide)

private theorem byte_swar1_lt : ∀ b : Nat, b < 256 → byteSwar1 b < 256 :=
  forall_byte_of_grid _ (by decide)

private theorem byte_swar2_nibbles : ∀ b : Nat, b < 256 →
    byteSwar2 b < 256 ∧ byteSwar2 b / 16 ≤ 4 ∧ byteSwar2 b % 16 ≤ 4 :=
  forall_byte_of_grid _ (by decide)

private theorem byte_pop_le : ∀ b : Nat, b < 256 → bytePop b ≤ 8 :=
  forall_byte_of_grid _ (by decide)

private theorem add_two_pow_div_mod2 (a c k i : Nat) (hi : i < k) :
    (a + 2 ^ k * c) / 2 ^ i % 2 = a / 2 ^ i % 2 := by
  have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hmul : 2 ^ k * c = 2 ^ i * (2 * (2 ^ (k - i - 1) * c)) := by
    rw [hpow, hpow2, Nat.mul_assoc, Nat.mul_assoc]
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  omega

private theorem testBit_eq_mod2 (n i : Nat) :
    n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem testBit_add_256 (a q i : Nat) (ha : a < 256) :
    (a + 256 * q).testBit i = if i < 8 then a.testBit i else q.testBit (i - 8) := by
  have h256 : 256 = 2 ^ 8 := by decide
  rw [h256]
  by_cases hi : i < 8
  · simp only [hi, ite_true, testBit_eq_mod2]
    rw [add_two_pow_div_mod2 a q 8 i hi]
  · simp only [hi, ite_false, testBit_eq_mod2]
    have hpow : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv8 : (a + 2 ^ 8 * q) / 2 ^ 8 = q := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < 2 ^ 8), Nat.div_eq_of_lt (by omega : a < 2 ^ 8)]
      omega
    rw [hdiv8]

private theorem land_256_split (a q mlo mhi : Nat) (ha : a < 256) (hmlo : mlo < 256) :
    (a + 256 * q) &&& (mlo + 256 * mhi) = (a &&& mlo) + 256 * (q &&& mhi) := by
  have hlt : (a &&& mlo) < 256 := Nat.and_lt_two_pow a (by omega : mlo < 2 ^ 8)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_add_256 a q i ha, testBit_add_256 mlo mhi i hmlo,
    testBit_add_256 (a &&& mlo) (q &&& mhi) i hlt]
  by_cases hi : i < 8 <;> simp [hi, Nat.testBit_and]

private theorem land_low_mask (a c m k : Nat) (hm : m < 2 ^ k) :
    (a + 2 ^ k * c) &&& m = a &&& m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < k
  · simp only [testBit_eq_mod2]
    rw [add_two_pow_div_mod2 a c k i hi]
  · have hm0 : m.testBit i = false := Nat.testBit_lt_two_pow (by
      have : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      omega)
    simp [hm0]

private theorem swar1_byte_step (a q mhi : Nat) (ha : a < 256) :
    ((a + 256 * q) / 2) &&& (0x55 + 256 * mhi) =
      ((a / 2) &&& 0x55) + 256 * ((q / 2) &&& mhi) := by
  have hdiv : (a + 256 * q) / 2 = ((a / 2) + 128 * (q % 2)) + 256 * (q / 2) := by omega
  have hlo : (a / 2) + 128 * (q % 2) < 256 := by omega
  rw [hdiv, land_256_split _ _ 0x55 mhi hlo (by omega)]
  have hmask : ((a / 2) + 128 * (q % 2)) &&& 0x55 = (a / 2) &&& 0x55 :=
    land_low_mask (a / 2) (q % 2) 0x55 7 (by omega)
  rw [hmask]

private theorem swar2_shift_step (a q mhi : Nat) (ha : a < 256) :
    ((a + 256 * q) / 4) &&& (0x33 + 256 * mhi) =
      ((a / 4) &&& 0x33) + 256 * ((q / 4) &&& mhi) := by
  have hdiv : (a + 256 * q) / 4 = ((a / 4) + 64 * (q % 4)) + 256 * (q / 4) := by omega
  have hlo : (a / 4) + 64 * (q % 4) < 256 := by omega
  rw [hdiv, land_256_split _ _ 0x33 mhi hlo (by omega)]
  have hmask : ((a / 4) + 64 * (q % 4)) &&& 0x33 = (a / 4) &&& 0x33 :=
    land_low_mask (a / 4) (q % 4) 0x33 6 (by omega)
  rw [hmask]

private theorem swar3_byte_step (a q mhi : Nat)
    (ha_hi : a / 16 ≤ 4) (ha_lo : a % 16 ≤ 4) (hq_lo : q % 16 ≤ 4) :
    ((a + 256 * q) + (a + 256 * q) / 16) &&& (0x0f + 256 * mhi) =
      ((a + a / 16) &&& 0x0f) + 256 * ((q + q / 16) &&& mhi) := by
  have hsum : (a + 256 * q) + (a + 256 * q) / 16 =
      ((a + a / 16) + 16 * (q % 16)) + 256 * (q + q / 16) := by omega
  have hlo : (a + a / 16) + 16 * (q % 16) < 256 := by omega
  rw [hsum, land_256_split _ _ 0x0f mhi hlo (by omega)]
  have hmod1 : ((a + a / 16) + 16 * (q % 16)) &&& 0x0f = (a + a / 16) &&& 0x0f := by
    have hr1 : ((a + a / 16) + 16 * (q % 16)) =
        ((a % 16) + (a / 16)) + 2 ^ 4 * ((a / 16) + (q % 16)) := by omega
    have hr2 : (a + a / 16) =
        ((a % 16) + (a / 16)) + 2 ^ 4 * (a / 16) := by omega
    rw [hr1, land_low_mask _ _ 0x0f 4 (by omega),
      hr2, land_low_mask _ _ 0x0f 4 (by omega)]
  rw [hmod1]

/-- Pack 8 bytes (least-significant first) into a `Nat`. -/
private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private theorem pack8_lt (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  unfold pack8; omega

private theorem nat_swar1_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let n := pack8 b0 b1 b2 b3 b4 b5 b6 b7
    ((n / 2) &&& 0x5555555555555555) ≤ n ∧
    n - ((n / 2) &&& 0x5555555555555555) =
      pack8 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3)
            (byteSwar1 b4) (byteSwar1 b5) (byteSwar1 b6) (byteSwar1 b7) := by
  intro n
  have hmask : (0x5555555555555555 : Nat) =
      pack8 0x55 0x55 0x55 0x55 0x55 0x55 0x55 0x55 := by decide
  have hsplit : (n / 2) &&& 0x5555555555555555 =
      pack8 ((b0 / 2) &&& 0x55) ((b1 / 2) &&& 0x55) ((b2 / 2) &&& 0x55) ((b3 / 2) &&& 0x55)
            ((b4 / 2) &&& 0x55) ((b5 / 2) &&& 0x55) ((b6 / 2) &&& 0x55) ((b7 / 2) &&& 0x55) := by
    show (pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2) &&& 0x5555555555555555 = _
    rw [hmask]
    unfold pack8
    rw [swar1_byte_step _ _ _ h0, swar1_byte_step _ _ _ h1, swar1_byte_step _ _ _ h2,
      swar1_byte_step _ _ _ h3, swar1_byte_step _ _ _ h4, swar1_byte_step _ _ _ h5,
      swar1_byte_step _ _ _ h6]
  have hb0 := byte_swar1_no_borrow b0 h0
  have hb1 := byte_swar1_no_borrow b1 h1
  have hb2 := byte_swar1_no_borrow b2 h2
  have hb3 := byte_swar1_no_borrow b3 h3
  have hb4 := byte_swar1_no_borrow b4 h4
  have hb5 := byte_swar1_no_borrow b5 h5
  have hb6 := byte_swar1_no_borrow b6 h6
  have hb7 := byte_swar1_no_borrow b7 h7
  rw [hsplit]
  dsimp only [n, pack8, byteSwar1]
  omega

private theorem nat_swar2_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (_h7 : b7 < 256) :
    let n1 := pack8 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3)
                    (byteSwar1 b4) (byteSwar1 b5) (byteSwar1 b6) (byteSwar1 b7)
    (n1 &&& 0x3333333333333333) + ((n1 / 4) &&& 0x3333333333333333) =
      pack8 (byteSwar2 b0) (byteSwar2 b1) (byteSwar2 b2) (byteSwar2 b3)
            (byteSwar2 b4) (byteSwar2 b5) (byteSwar2 b6) (byteSwar2 b7) := by
  intro n1
  have hmask : (0x3333333333333333 : Nat) =
      pack8 0x33 0x33 0x33 0x33 0x33 0x33 0x33 0x33 := by decide
  have hs0 := byte_swar1_lt b0 h0
  have hs1 := byte_swar1_lt b1 h1
  have hs2 := byte_swar1_lt b2 h2
  have hs3 := byte_swar1_lt b3 h3
  have hs4 := byte_swar1_lt b4 h4
  have hs5 := byte_swar1_lt b5 h5
  have hs6 := byte_swar1_lt b6 h6
  have ha : n1 &&& 0x3333333333333333 =
      pack8 (byteSwar1 b0 &&& 0x33) (byteSwar1 b1 &&& 0x33) (byteSwar1 b2 &&& 0x33)
            (byteSwar1 b3 &&& 0x33) (byteSwar1 b4 &&& 0x33) (byteSwar1 b5 &&& 0x33)
            (byteSwar1 b6 &&& 0x33) (byteSwar1 b7 &&& 0x33) := by
    dsimp only [n1]
    rw [hmask]; unfold pack8
    rw [land_256_split _ _ 0x33 _ hs0 (by omega),
      land_256_split _ _ 0x33 _ hs1 (by omega),
      land_256_split _ _ 0x33 _ hs2 (by omega),
      land_256_split _ _ 0x33 _ hs3 (by omega),
      land_256_split _ _ 0x33 _ hs4 (by omega),
      land_256_split _ _ 0x33 _ hs5 (by omega),
      land_256_split _ _ 0x33 _ hs6 (by omega)]
  have hb : (n1 / 4) &&& 0x3333333333333333 =
      pack8 ((byteSwar1 b0 / 4) &&& 0x33) ((byteSwar1 b1 / 4) &&& 0x33)
            ((byteSwar1 b2 / 4) &&& 0x33) ((byteSwar1 b3 / 4) &&& 0x33)
            ((byteSwar1 b4 / 4) &&& 0x33) ((byteSwar1 b5 / 4) &&& 0x33)
            ((byteSwar1 b6 / 4) &&& 0x33) ((byteSwar1 b7 / 4) &&& 0x33) := by
    dsimp only [n1]
    rw [hmask]; unfold pack8
    rw [swar2_shift_step _ _ _ hs0, swar2_shift_step _ _ _ hs1, swar2_shift_step _ _ _ hs2,
      swar2_shift_step _ _ _ hs3, swar2_shift_step _ _ _ hs4, swar2_shift_step _ _ _ hs5,
      swar2_shift_step _ _ _ hs6]
  rw [ha, hb]
  unfold pack8 byteSwar2
  omega

private theorem nat_swar3_pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let n2 := pack8 (byteSwar2 b0) (byteSwar2 b1) (byteSwar2 b2) (byteSwar2 b3)
                    (byteSwar2 b4) (byteSwar2 b5) (byteSwar2 b6) (byteSwar2 b7)
    (n2 + n2 / 16) &&& 0x0f0f0f0f0f0f0f0f =
      pack8 (bytePop b0) (bytePop b1) (bytePop b2) (bytePop b3)
            (bytePop b4) (bytePop b5) (bytePop b6) (bytePop b7) := by
  intro n2
  have hmask : (0x0f0f0f0f0f0f0f0f : Nat) =
      pack8 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f 0x0f := by decide
  have ⟨_, hh0, hm0⟩ := byte_swar2_nibbles b0 h0
  have ⟨_, hh1, hm1⟩ := byte_swar2_nibbles b1 h1
  have ⟨_, hh2, hm2⟩ := byte_swar2_nibbles b2 h2
  have ⟨_, hh3, hm3⟩ := byte_swar2_nibbles b3 h3
  have ⟨_, hh4, hm4⟩ := byte_swar2_nibbles b4 h4
  have ⟨_, hh5, hm5⟩ := byte_swar2_nibbles b5 h5
  have ⟨_, hh6, hm6⟩ := byte_swar2_nibbles b6 h6
  have ⟨_, _, hm7⟩ := byte_swar2_nibbles b7 h7
  have hstep : (n2 + n2 / 16) &&& 0x0f0f0f0f0f0f0f0f =
      pack8 (byteSwar3 b0) (byteSwar3 b1) (byteSwar3 b2) (byteSwar3 b3)
            (byteSwar3 b4) (byteSwar3 b5) (byteSwar3 b6) (byteSwar3 b7) := by
    dsimp only [n2]
    rw [hmask]; unfold pack8 byteSwar3
    rw [swar3_byte_step _ _ _ hh0 hm0 (by omega),
      swar3_byte_step _ _ _ hh1 hm1 (by omega),
      swar3_byte_step _ _ _ hh2 hm2 (by omega),
      swar3_byte_step _ _ _ hh3 hm3 (by omega),
      swar3_byte_step _ _ _ hh4 hm4 (by omega),
      swar3_byte_step _ _ _ hh5 hm5 (by omega),
      swar3_byte_step _ _ _ hh6 hm6 (by omega)]
  rw [hstep]
  rw [byte_swar_correct b0 h0, byte_swar_correct b1 h1, byte_swar_correct b2 h2,
    byte_swar_correct b3 h3, byte_swar_correct b4 h4, byte_swar_correct b5 h5,
    byte_swar_correct b6 h6, byte_swar_correct b7 h7]

private theorem nat_swar4_mul (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (h0 : d0 ≤ 8) (h1 : d1 ≤ 8) (h2 : d2 ≤ 8) (h3 : d3 ≤ 8)
    (h4 : d4 ≤ 8) (h5 : d5 ≤ 8) (h6 : d6 ≤ 8) (h7 : d7 ≤ 8) :
    ((pack8 d0 d1 d2 d3 d4 d5 d6 d7 * 0x0101010101010101) % 2 ^ 64) / 2 ^ 56 =
      d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
  let rem := pack8
    d0
    (d0 + d1)
    (d0 + d1 + d2)
    (d0 + d1 + d2 + d3)
    (d0 + d1 + d2 + d3 + d4)
    (d0 + d1 + d2 + d3 + d4 + d5)
    (d0 + d1 + d2 + d3 + d4 + d5 + d6)
    (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7)
  let quot :=
    (d1 + d2 + d3 + d4 + d5 + d6 + d7) +
    256 * ((d2 + d3 + d4 + d5 + d6 + d7) +
    256 * ((d3 + d4 + d5 + d6 + d7) +
    256 * ((d4 + d5 + d6 + d7) +
    256 * ((d5 + d6 + d7) +
    256 * ((d6 + d7) +
    256 * d7)))))
  have hmul : pack8 d0 d1 d2 d3 d4 d5 d6 d7 * 0x0101010101010101 = rem + 2 ^ 64 * quot := by
    dsimp only [rem, quot, pack8]; omega
  have hrem_lt : rem < 2 ^ 64 := by
    dsimp only [rem, pack8]; omega
  rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
  dsimp only [rem, pack8]; omega

private theorem ui64_toNat_shiftRight_const (x k : UInt64) (hk : k.toNat < 64) :
    (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  have hk' : (k.toBitVec % (64 : BitVec 64)).toNat = k.toNat := by
    have h64 : (64 : BitVec 64).toNat = 64 := by decide
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec, h64]
    exact Nat.mod_eq_of_lt hk
  rw [← UInt64.toNat_toBitVec, UInt64.toBitVec_shiftRight]
  change (x.toBitVec >>> (k.toBitVec % (64 : BitVec 64)).toNat).toNat = x.toNat / 2 ^ k.toNat
  rw [hk', BitVec.toNat_ushiftRight, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow]

private theorem ui64_toNat_and (a b : UInt64) :
    (a &&& b).toNat = a.toNat &&& b.toNat := by
  rw [← UInt64.toNat_toBitVec, UInt64.toBitVec_and, BitVec.toNat_and,
    UInt64.toNat_toBitVec, UInt64.toNat_toBitVec]

private theorem ui64_toNat_sub_of_le (a b : UInt64) (hle : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  exact UInt64.toNat_sub_of_le a b hle

private theorem ui64_toNat_add_of_lt (a b : UInt64) (hlt : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]

private theorem ui64_toNat_mul (a b : UInt64) :
    (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 :=
  UInt64.toNat_mul a b

private theorem popcount64_eq_bytePop_sum (x : UInt64) :
    let n := x.toNat
    let b0 := n % 256
    let b1 := (n / 256) % 256
    let b2 := (n / 256 ^ 2) % 256
    let b3 := (n / 256 ^ 3) % 256
    let b4 := (n / 256 ^ 4) % 256
    let b5 := (n / 256 ^ 5) % 256
    let b6 := (n / 256 ^ 6) % 256
    let b7 := (n / 256 ^ 7) % 256
    popcount64 x =
      bytePop b0 + bytePop b1 + bytePop b2 + bytePop b3 +
      bytePop b4 + bytePop b5 + bytePop b6 + bytePop b7 := by
  intro n b0 b1 b2 b3 b4 b5 b6 b7
  have hxn : n < 2 ^ 64 := x.toBitVec.isLt
  have hpack : n = pack8 b0 b1 b2 b3 b4 b5 b6 b7 := by
    dsimp only [n, b0, b1, b2, b3, b4, b5, b6, b7, pack8]; omega
  have h0 : b0 < 256 := Nat.mod_lt _ (by omega)
  have h1 : b1 < 256 := Nat.mod_lt _ (by omega)
  have h2 : b2 < 256 := Nat.mod_lt _ (by omega)
  have h3 : b3 < 256 := Nat.mod_lt _ (by omega)
  have h4 : b4 < 256 := Nat.mod_lt _ (by omega)
  have h5 : b5 < 256 := Nat.mod_lt _ (by omega)
  have h6 : b6 < 256 := Nat.mod_lt _ (by omega)
  have h7 : b7 < 256 := Nat.mod_lt _ (by omega)
  unfold popcount64
  let m55 : UInt64 := 0x5555555555555555
  let m33 : UInt64 := 0x3333333333333333
  let m0f : UInt64 := 0x0f0f0f0f0f0f0f0f
  let m01 : UInt64 := 0x0101010101010101
  let x1 : UInt64 := x - ((x >>> (1 : UInt64)) &&& m55)
  let x2 : UInt64 := (x1 &&& m33) + ((x1 >>> (2 : UInt64)) &&& m33)
  let x3 : UInt64 := (x2 + (x2 >>> (4 : UInt64))) &&& m0f
  show ((x3 * m01) >>> (56 : UInt64)).toNat = _
  have h1s := nat_swar1_pack8 b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
  have hle1 := h1s.1
  have hx1_eq := h1s.2
  have hx1_nat : x1.toNat =
      pack8 (byteSwar1 b0) (byteSwar1 b1) (byteSwar1 b2) (byteSwar1 b3)
            (byteSwar1 b4) (byteSwar1 b5) (byteSwar1 b6) (byteSwar1 b7) := by
    have hshift : ((x >>> (1 : UInt64)) &&& m55).toNat = (x.toNat / 2) &&& 0x5555555555555555 := by
      rw [ui64_toNat_and, ui64_toNat_shiftRight_const x 1 (by decide)]
      rfl
    have hle : ((x >>> (1 : UInt64)) &&& m55).toNat ≤ x.toNat := by
      rw [hshift]; simpa [← hpack] using hle1
    change (x - ((x >>> (1 : UInt64)) &&& m55)).toNat = _
    rw [ui64_toNat_sub_of_le _ _ hle, hshift]
    simpa [← hpack] using hx1_eq
  have hx2_eq := nat_swar2_pack8 b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
  have hx2_lt : pack8 (byteSwar2 b0) (byteSwar2 b1) (byteSwar2 b2) (byteSwar2 b3)
                      (byteSwar2 b4) (byteSwar2 b5) (byteSwar2 b6) (byteSwar2 b7) < 2 ^ 64 :=
    pack8_lt _ _ _ _ _ _ _ _
      (byte_swar2_nibbles b0 h0).1 (byte_swar2_nibbles b1 h1).1
      (byte_swar2_nibbles b2 h2).1 (byte_swar2_nibbles b3 h3).1
      (byte_swar2_nibbles b4 h4).1 (byte_swar2_nibbles b5 h5).1
      (byte_swar2_nibbles b6 h6).1 (byte_swar2_nibbles b7 h7).1
  have hx2_nat : x2.toNat =
      pack8 (byteSwar2 b0) (byteSwar2 b1) (byteSwar2 b2) (byteSwar2 b3)
            (byteSwar2 b4) (byteSwar2 b5) (byteSwar2 b6) (byteSwar2 b7) := by
    have ha : (x1 &&& m33).toNat = x1.toNat &&& 0x3333333333333333 := by
      rw [ui64_toNat_and]; rfl
    have hb : ((x1 >>> (2 : UInt64)) &&& m33).toNat = (x1.toNat / 4) &&& 0x3333333333333333 := by
      rw [ui64_toNat_and, ui64_toNat_shiftRight_const x1 2 (by decide)]; rfl
    have hsum_eq : (x1 &&& m33).toNat + ((x1 >>> (2 : UInt64)) &&& m33).toNat =
        pack8 (byteSwar2 b0) (byteSwar2 b1) (byteSwar2 b2) (byteSwar2 b3)
              (byteSwar2 b4) (byteSwar2 b5) (byteSwar2 b6) (byteSwar2 b7) := by
      rw [ha, hb, hx1_nat]; exact hx2_eq
    change ((x1 &&& m33) + ((x1 >>> (2 : UInt64)) &&& m33)).toNat = _
    rw [ui64_toNat_add_of_lt _ _ (by rw [hsum_eq]; exact hx2_lt), hsum_eq]
  have hx3_eq := nat_swar3_pack8 b0 b1 b2 b3 b4 b5 b6 b7 h0 h1 h2 h3 h4 h5 h6 h7
  have hx2_add_lt : x2.toNat + (x2 >>> (4 : UInt64)).toNat < 2 ^ 64 := by
    rw [ui64_toNat_shiftRight_const x2 4 (by decide), hx2_nat]
    change pack8 _ _ _ _ _ _ _ _ + pack8 _ _ _ _ _ _ _ _ / 16 < 2 ^ 64
    have h7b := (byte_swar2_nibbles b7 h7).2.1
    have h7l := (byte_swar2_nibbles b7 h7).2.2
    have h0b := (byte_swar2_nibbles b0 h0).1
    have h1b := (byte_swar2_nibbles b1 h1).1
    have h2b := (byte_swar2_nibbles b2 h2).1
    have h3b := (byte_swar2_nibbles b3 h3).1
    have h4b := (byte_swar2_nibbles b4 h4).1
    have h5b := (byte_swar2_nibbles b5 h5).1
    have h6b := (byte_swar2_nibbles b6 h6).1
    unfold pack8; omega
  have hx3_nat : x3.toNat =
      pack8 (bytePop b0) (bytePop b1) (bytePop b2) (bytePop b3)
            (bytePop b4) (bytePop b5) (bytePop b6) (bytePop b7) := by
    change ((x2 + (x2 >>> (4 : UInt64))) &&& m0f).toNat = _
    rw [ui64_toNat_and, ui64_toNat_add_of_lt _ _ hx2_add_lt,
      ui64_toNat_shiftRight_const x2 4 (by decide), hx2_nat]
    exact hx3_eq
  rw [ui64_toNat_shiftRight_const _ 56 (by decide), ui64_toNat_mul, hx3_nat]
  exact nat_swar4_mul _ _ _ _ _ _ _ _
    (byte_pop_le b0 h0) (byte_pop_le b1 h1) (byte_pop_le b2 h2) (byte_pop_le b3 h3)
    (byte_pop_le b4 h4) (byte_pop_le b5 h5) (byte_pop_le b6 h6) (byte_pop_le b7 h7)

private theorem mem_toNat_bit (s : BitSet64) (i : Fin 64) :
    (if s.mem i then 1 else 0) = (s.bits.toNat / 2 ^ i.val) % 2 := by
  rw [mem_eq_getLsbD]
  have hget : s.bits.toBitVec.getLsbD i.val = s.bits.toNat.testBit i.val := by
    rw [← UInt64.toNat_toBitVec]
    rfl
  rw [hget, testBit_eq_mod2]
  cases Nat.mod_two_eq_zero_or_one (s.bits.toNat / 2 ^ i.val) with
  | inl h => simp [h]
  | inr h => simp [h]

private theorem bytePop_eq_bits (n k : Nat) :
    bytePop ((n / 256 ^ k) % 256) =
      (n / 2 ^ (8 * k)) % 2 +
      (n / 2 ^ (8 * k + 1)) % 2 +
      (n / 2 ^ (8 * k + 2)) % 2 +
      (n / 2 ^ (8 * k + 3)) % 2 +
      (n / 2 ^ (8 * k + 4)) % 2 +
      (n / 2 ^ (8 * k + 5)) % 2 +
      (n / 2 ^ (8 * k + 6)) % 2 +
      (n / 2 ^ (8 * k + 7)) % 2 := by
  have h256 : 256 ^ k = 2 ^ (8 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [h256]
  have hstep : ∀ (m j : Nat), j < 8 → ((m % 256) / 2 ^ j) % 2 = (m / 2 ^ j) % 2 := by
    intro m j hj
    have hm : m = m % 256 + 2 ^ 8 * (m / 256) := by
      have := (Nat.mod_add_div m 256).symm
      simpa [show (2 ^ 8 : Nat) = 256 by decide] using this
    calc
      ((m % 256) / 2 ^ j) % 2
          = ((m % 256 + 2 ^ 8 * (m / 256)) / 2 ^ j) % 2 :=
            (add_two_pow_div_mod2 (m % 256) (m / 256) 8 j hj).symm
      _ = (m / 2 ^ j) % 2 := by rw [← hm]
  have hdiv : ∀ j : Nat, n / 2 ^ (8 * k + j) = (n / 2 ^ (8 * k)) / 2 ^ j := by
    intro j
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  unfold bytePop
  have s0 := hstep (n / 2 ^ (8 * k)) 0 (by omega)
  have s1 := hstep (n / 2 ^ (8 * k)) 1 (by omega)
  have s2 := hstep (n / 2 ^ (8 * k)) 2 (by omega)
  have s3 := hstep (n / 2 ^ (8 * k)) 3 (by omega)
  have s4 := hstep (n / 2 ^ (8 * k)) 4 (by omega)
  have s5 := hstep (n / 2 ^ (8 * k)) 5 (by omega)
  have s6 := hstep (n / 2 ^ (8 * k)) 6 (by omega)
  have s7 := hstep (n / 2 ^ (8 * k)) 7 (by omega)
  simp only [Nat.pow_zero, Nat.div_one] at s0
  simp only [hdiv]
  rw [s0, s1, s2, s3, s4, s5, s6, s7]

/-- Reference exact bit count over `Fin 64`. -/
def bitCount (s : BitSet64) : Nat :=
  ((List.finRange 64).filter (fun i => s.mem i)).length

private theorem filter_length_eq_sum (s : BitSet64) (xs : List (Fin 64)) :
    (xs.filter (fun i => s.mem i)).length =
      (xs.map (fun i => if s.mem i then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : s.mem x <;> simp [hx, ih, Nat.add_comm]

/-- **Main SWAR Popcount Theorem**: `BitSet64.card` (branchless 64-bit SWAR popcount)
    equals the exact number of set bits over `Fin 64`, proved in the Lean kernel with
    zero `sorry` and zero extra axioms. -/
theorem card_eq_count (s : BitSet64) :
    s.card = ((List.finRange 64).filter (fun i => s.mem i)).length := by
  rw [filter_length_eq_sum]
  unfold card
  rw [popcount64_eq_bytePop_sum]
  have hb0 := bytePop_eq_bits s.bits.toNat 0
  have hb1 := bytePop_eq_bits s.bits.toNat 1
  have hb2 := bytePop_eq_bits s.bits.toNat 2
  have hb3 := bytePop_eq_bits s.bits.toNat 3
  have hb4 := bytePop_eq_bits s.bits.toNat 4
  have hb5 := bytePop_eq_bits s.bits.toNat 5
  have hb6 := bytePop_eq_bits s.bits.toNat 6
  have hb7 := bytePop_eq_bits s.bits.toNat 7
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hb0 hb1
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hfun : (fun i : Fin 64 => if s.mem i = true then 1 else 0) =
      (fun i : Fin 64 => (s.bits.toNat / 2 ^ i.val) % 2) := by
    funext i; exact mem_toNat_bit s i
  rw [hfun]
  have hsum : ∀ (f : Nat → Nat),
      ((List.finRange 64).map (fun i => f i.val)).sum =
        (f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7) +
        (f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15) +
        (f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23) +
        (f 24 + f 25 + f 26 + f 27 + f 28 + f 29 + f 30 + f 31) +
        (f 32 + f 33 + f 34 + f 35 + f 36 + f 37 + f 38 + f 39) +
        (f 40 + f 41 + f 42 + f 43 + f 44 + f 45 + f 46 + f 47) +
        (f 48 + f 49 + f 50 + f 51 + f 52 + f 53 + f 54 + f 55) +
        (f 56 + f 57 + f 58 + f 59 + f 60 + f 61 + f 62 + f 63) := by
    intro f
    simp only [List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Fin.val_zero, Fin.val_succ, Nat.add_assoc, Nat.add_zero]
  rw [hsum (fun k => (s.bits.toNat / 2 ^ k) % 2)]

theorem card_eq_bitCount (s : BitSet64) : s.card = s.bitCount :=
  card_eq_count s

theorem card_le_64 (s : BitSet64) : s.card ≤ 64 := by
  rw [card_eq_count]
  calc
    ((List.finRange 64).filter (fun i => s.mem i)).length
        ≤ (List.finRange 64).length := List.length_filter_le _ _
    _ = 64 := by simp

theorem card_empty : empty.card = 0 := by
  rw [card_eq_count]
  have hpred : (fun i : Fin 64 => empty.mem i) = (fun _ => false) := by
    funext i; exact mem_empty i
  rw [hpred]
  decide

theorem card_singleton (i : Fin 64) : (singleton i).card = 1 := by
  rw [card_eq_count]
  have hfilt : ((List.finRange 64).filter (fun j => (singleton i).mem j)) = [i] := by
    have hpred : (fun j : Fin 64 => (singleton i).mem j) = (fun j => j == i) := by
      funext j; exact mem_singleton i j
    rw [hpred]
    have hnd : (List.finRange 64).Nodup := List.nodup_finRange 64
    have hmem : i ∈ List.finRange 64 := List.mem_finRange i
    have haux : ∀ (l : List (Fin 64)), l.Nodup → i ∈ l → l.filter (fun j => j == i) = [i] := by
      intro l hnd' hmem'
      induction l with
      | nil => cases hmem'
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd'
        rw [List.mem_cons] at hmem'
        cases hmem' with
        | inl hix =>
          subst hix
          simp only [List.filter_cons, beq_self_eq_true, ite_true]
          congr 1
          rw [List.filter_eq_nil_iff]
          intro y hy
          simp only [beq_iff_eq]
          intro hyi
          subst hyi
          exact hnd'.1 hy
        | inr hixs =>
          have hne : (x == i) = false := by
            simp only [beq_eq_false_iff_ne]
            intro h; subst h; exact hnd'.1 hixs
          simp [hne, ih hnd'.2 hixs]
    exact haux (List.finRange 64) hnd hmem
  rw [hfilt]
  rfl

end BitSet64

end Tla.Proofs
