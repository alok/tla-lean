/-
  Tla/Proofs/ValueOrder.lean
  Kernel-checked canonical ordering, sorted set deduplication/insertion (`dedupSorted`,
  `insertSorted`, `lowerBound`, `findSortedIdx`, `setMem`, `mkSet`), `EXCEPT` domain/key
  preservation (`exceptSingle`, `exceptUpdate`), and `Tla.Core.fp63` bound proofs.
  Zero `sorry`, zero custom axioms.
-/

import Tla.Core.Value
import Tla.Core.Fingerprint
import Tla.Proofs.BfsSoundness

namespace Tla.Proofs

open Tla.Core

/-! ### 1. Fundamental `Ordering` and `TlaValue.cmp` Reflexivity / Skew-Symmetry -/

private theorem ordering_swap_swap (o : Ordering) : o.swap.swap = o := by
  cases o <;> rfl

private theorem compare_nat_refl (n : Nat) : compare n n = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem compare_uint8_refl (n : UInt8) : compare n n = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem compare_int_refl (n : Int) : compare n n = .eq := by
  simp [compare, compareOfLessAndEq]

private theorem compare_bool_refl (b : Bool) : compare b b = .eq := by
  cases b <;> rfl

private theorem compare_string_refl (s : String) : compare s s = .eq :=
  Std.ReflCmp.compare_self (a := s)

private theorem compare_nat_swap (a b : Nat) : (compare a b).swap = compare b a := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : ¬ b = a := by omega
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

private theorem compare_uint8_swap (a b : UInt8) : (compare a b).swap = compare b a := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ b < a := Nat.not_lt_of_gt h1
    have h3 : ¬ b = a := fun h => by subst h; exact Nat.lt_irrefl _ h1
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have hlt : b < a := by
        have hne : a.toBitVec.toNat ≠ b.toBitVec.toNat := fun h =>
          h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
        change b.toBitVec.toNat < a.toBitVec.toNat
        change ¬ (a.toBitVec.toNat < b.toBitVec.toNat) at h1
        omega
      simp [h1, h2, hlt]

private theorem compare_int_swap (a b : Int) : (compare a b).swap = compare b a := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by omega
    have h3 : ¬ b = a := by omega
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2; simp
    · have h3 : b < a := by omega
      simp [h1, h2, h3]

private theorem compare_bool_swap (a b : Bool) : (compare a b).swap = compare b a := by
  cases a <;> cases b <;> rfl

private theorem compare_string_eq_iff (a b : String) : compare a b = .eq ↔ a = b :=
  Std.LawfulEqCmp.compare_eq_iff_eq

private theorem cmpRecordKeys_refl_go (a : Array (String × TlaValue)) (i : Nat) :
    TlaValue.cmpRecordKeys.go a a i = .eq := by
  unfold TlaValue.cmpRecordKeys.go
  split
  · dsimp only
    rw [compare_string_refl]
    exact cmpRecordKeys_refl_go a (i + 1)
  · exact compare_nat_refl a.size
termination_by a.size - i

private theorem cmpRecordKeys_refl (a : Array (String × TlaValue)) :
    TlaValue.cmpRecordKeys a a = .eq :=
  cmpRecordKeys_refl_go a 0

private theorem array_get_sizeOf_lt' {α : Type} [SizeOf α] (a : Array α) (i : Nat) (h : i < a.size) :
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

private theorem pair_fst_sizeOf_lt' {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.1 < sizeOf p := by
  cases p; simp only [Prod.mk.sizeOf_spec]; omega

private theorem pair_snd_sizeOf_lt' {α β : Type} [SizeOf α] [SizeOf β] (p : α × β) :
    sizeOf p.2 < sizeOf p := by
  cases p; simp only [Prod.mk.sizeOf_spec]; omega

mutual
  /-- Reflexivity of `TlaValue.cmp`: every `TlaValue` compares equal to itself. -/
  theorem cmp_refl (v : TlaValue) : TlaValue.cmp v v = .eq := by
    unfold TlaValue.cmp
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases v with
    | modelVal n => exact compare_string_refl n
    | bool b => exact compare_bool_refl b
    | int n => exact compare_int_refl n
    | str s => exact compare_string_refl s
    | set e =>
      simp only [compare_nat_refl]
      exact cmpArray_refl e 0
    | interval lo hi =>
      simp only [compare_nat_refl]
      split
      · rfl
      · exact compare_int_refl lo
    | tuple e =>
      simp only [compare_nat_refl]
      exact cmpArray_refl e 0
    | record f =>
      simp only [compare_nat_refl, cmpRecordKeys_refl]
      exact cmpRecordVals_refl f 0
    | fn p =>
      simp only [compare_nat_refl]
      rw [cmpFnKeys_refl p 0]
      exact cmpFnVals_refl p 0
    | lazySet s =>
      cases s with
      | boolean => rfl
      | nat => exact cmpLazySet_refl .nat
      | int => exact cmpLazySet_refl .int
      | string => exact cmpLazySet_refl .string
      | any => exact cmpLazySet_refl .any
      | subset b => exact cmpLazySet_refl (.subset b)
      | funcSet d r => exact cmpLazySet_refl (.funcSet d r)
      | recSet fs => exact cmpLazySet_refl (.recSet fs)
      | product fs => exact cmpLazySet_refl (.product fs)
      | seqSet b => exact cmpLazySet_refl (.seqSet b)
      | union b => exact cmpLazySet_refl (.union b)
      | setOp op l r => exact cmpLazySet_refl (.setOp op l r)
    | opVal n a id =>
      dsimp only
      rw [compare_string_refl, compare_nat_refl, compare_nat_refl]
  termination_by (sizeOf v, 0)

  theorem cmpLazySet_refl (s : LazySet) : TlaValue.cmpLazySet s s = .eq := by
    unfold TlaValue.cmpLazySet
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    cases s with
    | nat => rfl
    | int => rfl
    | string => rfl
    | boolean => rfl
    | any => rfl
    | subset b => exact cmp_refl b
    | funcSet d r =>
      dsimp only
      rw [cmp_refl d, cmp_refl r]
    | recSet f =>
      dsimp only
      rw [compare_nat_refl, cmpRecordKeys_refl]
      exact cmpRecordVals_refl f 0
    | product p =>
      dsimp only
      rw [compare_nat_refl]
      exact cmpArray_refl p 0
    | seqSet b => exact cmp_refl b
    | union b => exact cmp_refl b
    | setOp op l r =>
      dsimp only
      rw [compare_uint8_refl, cmp_refl l, cmp_refl r]
  termination_by (sizeOf s, 0)

  theorem cmpArray_refl (a : Array TlaValue) (i : Nat) :
      TlaValue.cmpArray a a i = .eq := by
    unfold TlaValue.cmpArray
    split
    · next h =>
      have _ : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt' a i h.1
      rw [cmp_refl a[i]]
      exact cmpArray_refl a (i + 1)
    · exact compare_nat_refl a.size
  termination_by (sizeOf a, a.size - i)

  theorem cmpRecordVals_refl (a : Array (String × TlaValue)) (i : Nat) :
      TlaValue.cmpRecordVals a a i = .eq := by
    unfold TlaValue.cmpRecordVals
    split
    · next h =>
      have h1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt' a i h.1
      have h2 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt' a[i]
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans h2 h1
      rw [cmp_refl a[i].2]
      exact cmpRecordVals_refl a (i + 1)
    · exact compare_nat_refl a.size
  termination_by (sizeOf a, a.size - i)

  theorem cmpFnKeys_refl (a : Array (TlaValue × TlaValue)) (i : Nat) :
      TlaValue.cmpFnKeys a a i = .eq := by
    unfold TlaValue.cmpFnKeys
    split
    · next h =>
      have h1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt' a i h.1
      have h2 : sizeOf a[i].1 < sizeOf a[i] := pair_fst_sizeOf_lt' a[i]
      have _ : sizeOf a[i].1 < sizeOf a := Nat.lt_trans h2 h1
      rw [cmp_refl a[i].1]
      exact cmpFnKeys_refl a (i + 1)
    · exact compare_nat_refl a.size
  termination_by (sizeOf a, a.size - i)

  theorem cmpFnVals_refl (a : Array (TlaValue × TlaValue)) (i : Nat) :
      TlaValue.cmpFnVals a a i = .eq := by
    unfold TlaValue.cmpFnVals
    split
    · next h =>
      have h1 : sizeOf a[i] < sizeOf a := array_get_sizeOf_lt' a i h.1
      have h2 : sizeOf a[i].2 < sizeOf a[i] := pair_snd_sizeOf_lt' a[i]
      have _ : sizeOf a[i].2 < sizeOf a := Nat.lt_trans h2 h1
      rw [cmp_refl a[i].2]
      exact cmpFnVals_refl a (i + 1)
    · exact compare_nat_refl a.size
  termination_by (sizeOf a, a.size - i)
end

/-- `TlaValue`'s `BEq` instance is reflexive. -/
theorem tlaValue_beq_refl (v : TlaValue) : (v == v) = true := by
  change (TlaValue.cmp v v == .eq) = true
  rw [cmp_refl]; rfl

/-! ### 2. Sortedness Predicates & Order Laws -/

/-- Weak sortedness by `TlaValue.cmp` (`a[i] ≤ a[j]` for all `i < j`). -/
def SortedByCmp (arr : Array TlaValue) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i < j →
    TlaValue.cmp arr[i] arr[j] ≠ .gt

/-- Strict sortedness by `TlaValue.cmp` (`a[i] < a[j]` for all `i < j`).
    Implies zero duplicate (or `cmp`-equivalent) elements. -/
def StrictSortedByCmp (arr : Array TlaValue) : Prop :=
  ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i < j →
    TlaValue.cmp arr[i] arr[j] = .lt

/-- Semantic membership modulo `TlaValue.cmp` equality. -/
def MemCmp (v : TlaValue) (arr : Array TlaValue) : Prop :=
  ∃ (i : Nat) (h : i < arr.size), TlaValue.cmp arr[i] v = .eq

/-- Strict weak order laws for `TlaValue.cmp` on a domain of values `P`. -/
structure CmpOrderOn (P : TlaValue → Prop) : Prop where
  symm : ∀ a b, P a → P b → (TlaValue.cmp a b).swap = TlaValue.cmp b a
  trans_lt_le : ∀ a b c, P a → P b → P c →
    TlaValue.cmp a b = .lt → TlaValue.cmp b c ≠ .gt → TlaValue.cmp a c = .lt
  trans_le_lt : ∀ a b c, P a → P b → P c →
    TlaValue.cmp a b ≠ .gt → TlaValue.cmp b c = .lt → TlaValue.cmp a c = .lt
  trans_eq : ∀ a b c, P a → P b → P c →
    TlaValue.cmp a b = .eq → TlaValue.cmp b c = .eq → TlaValue.cmp a c = .eq

theorem StrictSortedByCmp.toSorted {arr : Array TlaValue}
    (h : StrictSortedByCmp arr) : SortedByCmp arr := by
  intro i j hi hj hij
  rw [h i j hi hj hij]
  decide

theorem StrictSortedByCmp.nodup {arr : Array TlaValue}
    (h : StrictSortedByCmp arr) :
    ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size),
      i ≠ j → arr[i] ≠ arr[j] := by
  intro i j hi hj hne heq
  by_cases hlt : i < j
  · have hc := h i j hi hj hlt
    rw [heq, cmp_refl] at hc
    cases hc
  · have hgt : j < i := by omega
    have hc := h j i hj hi hgt
    rw [heq, cmp_refl] at hc
    cases hc

theorem StrictSortedByCmp.nodup_cmp {arr : Array TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (h : StrictSortedByCmp arr)
    (hArrP : ∀ (i : Nat) (hi : i < arr.size), P arr[i]) :
    ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size),
      i ≠ j → TlaValue.cmp arr[i] arr[j] ≠ .eq := by
  intro i j hi hj hne
  by_cases hlt : i < j
  · rw [h i j hi hj hlt]; decide
  · have hgt : j < i := by omega
    have hlt' := h j i hj hi hgt
    have hs := hOrd.symm arr[j] arr[i] (hArrP j hj) (hArrP i hi)
    rw [hlt'] at hs
    rw [← hs]; decide

/-! ### 3. `lowerBound`, `findSortedIdx`, and `setMem` Verification -/

private theorem lowerBound_go_bounds (arr : Array TlaValue) (v : TlaValue) (lo hi : Nat)
    (hle : lo ≤ hi) (hhi : hi ≤ arr.size) :
    lo ≤ TlaValue.lowerBound.go arr v lo hi ∧ TlaValue.lowerBound.go arr v lo hi ≤ hi := by
  unfold TlaValue.lowerBound.go
  split
  · next hlt =>
    have hmid : lo + (hi - lo) / 2 < arr.size := by omega
    simp only [hmid, dite_true]
    split
    · have ih := lowerBound_go_bounds arr v (lo + (hi - lo) / 2 + 1) hi (by omega) hhi
      omega
    · have ih := lowerBound_go_bounds arr v lo (lo + (hi - lo) / 2) (by omega) (by omega)
      omega
  · omega
termination_by hi - lo

/-- `lowerBound arr v` always lies within `0 .. arr.size`. -/
theorem lowerBound_le_size (arr : Array TlaValue) (v : TlaValue) :
    TlaValue.lowerBound arr v ≤ arr.size :=
  (lowerBound_go_bounds arr v 0 arr.size (Nat.zero_le _) (Nat.le_refl _)).2

private theorem lowerBound_go_spec (arr : Array TlaValue) (v : TlaValue)
    (hMono : ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j →
      (TlaValue.cmp arr[j] v = .lt → TlaValue.cmp arr[i] v = .lt) ∧
      (TlaValue.cmp arr[i] v ≠ .lt → TlaValue.cmp arr[j] v ≠ .lt))
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ arr.size)
    (hLeft : ∀ (k : Nat) (hk : k < arr.size), k < lo → TlaValue.cmp arr[k] v = .lt)
    (hRight : ∀ (k : Nat) (hk : k < arr.size), hi ≤ k → TlaValue.cmp arr[k] v ≠ .lt) :
    let idx := TlaValue.lowerBound.go arr v lo hi
    (∀ (k : Nat) (hk : k < arr.size), k < idx → TlaValue.cmp arr[k] v = .lt) ∧
    (∀ (k : Nat) (hk : k < arr.size), idx ≤ k → TlaValue.cmp arr[k] v ≠ .lt) := by
  unfold TlaValue.lowerBound.go
  split
  · next hlt =>
    have hmid : lo + (hi - lo) / 2 < arr.size := by omega
    simp only [hmid, dite_true]
    cases hcmp : TlaValue.cmp arr[lo + (hi - lo) / 2] v with
    | lt =>
      apply lowerBound_go_spec arr v hMono (lo + (hi - lo) / 2 + 1) hi (by omega) hhi
      · intro k hk hkl
        exact (hMono k (lo + (hi - lo) / 2) hk hmid (by omega)).1 hcmp
      · exact hRight
    | eq =>
      apply lowerBound_go_spec arr v hMono lo (lo + (hi - lo) / 2) (by omega) (by omega)
      · exact hLeft
      · intro k hk hkr
        exact (hMono (lo + (hi - lo) / 2) k hmid hk hkr).2 (by rw [hcmp]; decide)
    | gt =>
      apply lowerBound_go_spec arr v hMono lo (lo + (hi - lo) / 2) (by omega) (by omega)
      · exact hLeft
      · intro k hk hkr
        exact (hMono (lo + (hi - lo) / 2) k hmid hk hkr).2 (by rw [hcmp]; decide)
  · have hEq : lo = hi := by omega
    subst hEq
    exact ⟨hLeft, hRight⟩
termination_by hi - lo

/-- Exact binary-search partition specification of `TlaValue.lowerBound`. -/
theorem lowerBound_spec (arr : Array TlaValue) (v : TlaValue)
    (hMono : ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j →
      (TlaValue.cmp arr[j] v = .lt → TlaValue.cmp arr[i] v = .lt) ∧
      (TlaValue.cmp arr[i] v ≠ .lt → TlaValue.cmp arr[j] v ≠ .lt)) :
    let idx := TlaValue.lowerBound arr v
    idx ≤ arr.size ∧
    (∀ (k : Nat) (hk : k < arr.size), k < idx → TlaValue.cmp arr[k] v = .lt) ∧
    (∀ (k : Nat) (hk : k < arr.size), idx ≤ k → TlaValue.cmp arr[k] v ≠ .lt) := by
  have hle := lowerBound_le_size arr v
  have hsp := lowerBound_go_spec arr v hMono 0 arr.size (Nat.zero_le _) (Nat.le_refl _)
    (fun _ _ h => by omega) (fun _ hk h => by omega)
  exact ⟨hle, hsp.1, hsp.2⟩

/-- Monotonicity against any query `v` follows from `SortedByCmp arr` and `CmpOrderOn`. -/
theorem sorted_mono_query {arr : Array TlaValue} {v : TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (hSorted : SortedByCmp arr)
    (hArrP : ∀ (i : Nat) (h : i < arr.size), P arr[i]) (hvP : P v) :
    ∀ (i j : Nat) (hi : i < arr.size) (hj : j < arr.size), i ≤ j →
      (TlaValue.cmp arr[j] v = .lt → TlaValue.cmp arr[i] v = .lt) ∧
      (TlaValue.cmp arr[i] v ≠ .lt → TlaValue.cmp arr[j] v ≠ .lt) := by
  intro i j hi hj hij
  by_cases hEq : i = j
  · subst hEq; exact ⟨fun h => h, fun h => h⟩
  · have hlt : i < j := by omega
    have hle : TlaValue.cmp arr[i] arr[j] ≠ .gt := hSorted i j hi hj hlt
    constructor
    · intro hjv
      exact hOrd.trans_le_lt arr[i] arr[j] v (hArrP i hi) (hArrP j hj) hvP hle hjv
    · intro hiv hjv
      exact hiv (hOrd.trans_le_lt arr[i] arr[j] v (hArrP i hi) (hArrP j hj) hvP hle hjv)

/-- Unconditional soundness of `findSortedIdx`: if it returns `some idx`, `arr[idx]` compares
    equal to `v`. -/
theorem findSortedIdx_sound (arr : Array TlaValue) (v : TlaValue) (idx : Nat)
    (h : TlaValue.findSortedIdx arr v = some idx) :
    ∃ hlt : idx < arr.size, TlaValue.cmp arr[idx] v = .eq := by
  unfold TlaValue.findSortedIdx at h
  dsimp only at h
  split at h
  · next hlt =>
    split at h
    · next heq =>
      cases h
      exact ⟨hlt, eq_of_beq heq⟩
    · cases h
  · cases h

/-- Unconditional soundness of `setMem`: if `setMem v arr = true`, then `MemCmp v arr`. -/
theorem setMem_sound (arr : Array TlaValue) (v : TlaValue)
    (h : TlaValue.setMem v arr = true) : MemCmp v arr := by
  unfold TlaValue.setMem at h
  cases hf : TlaValue.findSortedIdx arr v with
  | none => rw [hf] at h; cases h
  | some idx =>
    have ⟨hlt, heq⟩ := findSortedIdx_sound arr v idx hf
    exact ⟨idx, hlt, heq⟩

/-- Completeness of `setMem` on sorted arrays with order laws. -/
theorem setMem_iff {arr : Array TlaValue} {v : TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (hSorted : SortedByCmp arr)
    (hArrP : ∀ (i : Nat) (h : i < arr.size), P arr[i]) (hvP : P v) :
    TlaValue.setMem v arr = true ↔ MemCmp v arr := by
  constructor
  · exact setMem_sound arr v
  · intro ⟨i, hi, hieq⟩
    have hMono := sorted_mono_query hOrd hSorted hArrP hvP
    have ⟨_, hLeft, hRight⟩ := lowerBound_spec arr v hMono
    let idx := TlaValue.lowerBound arr v
    have hIdxLe : idx ≤ i := by
      by_cases hlt : i < idx
      · have h1 := hLeft i hi hlt
        rw [hieq] at h1; cases h1
      · omega
    have hIdxLt : idx < arr.size := by omega
    have hNotLt : TlaValue.cmp arr[idx] v ≠ .lt := hRight idx hIdxLt (Nat.le_refl _)
    have hNotGt : TlaValue.cmp arr[idx] v ≠ .gt := by
      by_cases hEq : idx = i
      · subst hEq; rw [hieq]; decide
      · have hle : TlaValue.cmp arr[idx] arr[i] ≠ .gt := hSorted idx i hIdxLt hi (by omega)
        intro hgt
        have hltVI : TlaValue.cmp v arr[idx] = .lt := by
          have hs := hOrd.symm arr[idx] v (hArrP idx hIdxLt) hvP
          rw [hgt] at hs; exact hs.symm
        have hltVI' : TlaValue.cmp v arr[i] = .lt :=
          hOrd.trans_lt_le v arr[idx] arr[i] hvP (hArrP idx hIdxLt) (hArrP i hi) hltVI hle
        have hEqVI : TlaValue.cmp v arr[i] = .eq := by
          have hs := hOrd.symm arr[i] v (hArrP i hi) hvP
          rw [hieq] at hs; exact hs.symm
        rw [hEqVI] at hltVI'; cases hltVI'
    have hEqIdx : TlaValue.cmp arr[idx] v = .eq := by
      cases h : TlaValue.cmp arr[idx] v
      · exact absurd h hNotLt
      · rfl
      · exact absurd h hNotGt
    unfold TlaValue.setMem TlaValue.findSortedIdx
    simp [idx, hIdxLt, hEqIdx]

/-! ### 4. `insertSorted` Soundness & Invariant Preservation -/

private theorem insertIdxIfInBounds_of_lt {α : Type} (arr : Array α) (idx : Nat) (v : α)
    (h : idx < arr.size) :
    arr.insertIdxIfInBounds idx v = arr.insertIdx idx v (Nat.le_of_lt h) := by
  unfold Array.insertIdxIfInBounds
  have hle : idx ≤ arr.size := Nat.le_of_lt h
  simp [hle]

/-- Exact size formula for `insertSorted`: unchanged iff `setMem v arr = true`, else `+ 1`. -/
theorem insertSorted_size (arr : Array TlaValue) (v : TlaValue) :
    (TlaValue.insertSorted arr v).size =
      if TlaValue.setMem v arr then arr.size else arr.size + 1 := by
  unfold TlaValue.insertSorted TlaValue.setMem TlaValue.findSortedIdx
  dsimp only
  split
  · next hlt =>
    split
    · simp
    · rw [insertIdxIfInBounds_of_lt arr _ v hlt, Array.size_insertIdx]
      simp
  · simp [Array.size_push]

/-- Unconditional self-membership: `v` is always `cmp`-present in `insertSorted arr v`. -/
theorem insertSorted_mem_self (arr : Array TlaValue) (v : TlaValue) :
    MemCmp v (TlaValue.insertSorted arr v) := by
  unfold TlaValue.insertSorted
  dsimp only
  split
  · next hlt =>
    split
    · next heq =>
      exact ⟨TlaValue.lowerBound arr v, hlt, eq_of_beq heq⟩
    · rw [insertIdxIfInBounds_of_lt arr _ v hlt]
      refine ⟨TlaValue.lowerBound arr v, ?_, ?_⟩
      · rw [Array.size_insertIdx]; omega
      · rw [Array.getElem_insertIdx_self]; exact cmp_refl v
  · refine ⟨arr.size, by simp [Array.size_push], ?_⟩
    simp [Array.getElem_push_eq, cmp_refl]

/-- Unconditional element preservation for `insertSorted`: every element of `arr` stays in
    `insertSorted arr v`, and every element of `insertSorted arr v` is either in `arr` or `= v`. -/
theorem insertSorted_mem_preserved (arr : Array TlaValue) (v x : TlaValue) :
    (x ∈ arr.toList → x ∈ (TlaValue.insertSorted arr v).toList) ∧
    (x ∈ (TlaValue.insertSorted arr v).toList → x ∈ arr.toList ∨ x = v) := by
  unfold TlaValue.insertSorted
  dsimp only
  split
  · next hlt =>
    split
    · exact ⟨fun h => h, fun h => Or.inl h⟩
    · rw [insertIdxIfInBounds_of_lt arr _ v hlt]
      constructor
      · intro hx
        rw [Array.mem_toList_iff] at hx ⊢
        exact Array.mem_insertIdx.2 (Or.inr hx)
      · intro hx
        rw [Array.mem_toList_iff] at hx ⊢
        cases Array.mem_insertIdx.1 hx with
        | inl heq => exact Or.inr heq
        | inr hin => exact Or.inl hin
  · constructor
    · intro hx
      rw [Array.mem_toList_iff] at hx ⊢
      exact Array.mem_push.2 (Or.inl hx)
    · intro hx
      rw [Array.mem_toList_iff] at hx ⊢
      exact Array.mem_push.1 hx

/-- `insertSorted` preserves `StrictSortedByCmp` when the elements satisfy `CmpOrderOn`. -/
theorem insertSorted_preserves_strictSorted {arr : Array TlaValue} {v : TlaValue}
    {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (hStrict : StrictSortedByCmp arr)
    (hArrP : ∀ (i : Nat) (h : i < arr.size), P arr[i]) (hvP : P v) :
    StrictSortedByCmp (TlaValue.insertSorted arr v) := by
  have hMono := sorted_mono_query hOrd hStrict.toSorted hArrP hvP
  have ⟨hBoundLe, hLeft, hRight⟩ := lowerBound_spec arr v hMono
  unfold TlaValue.insertSorted
  dsimp only
  let idx := TlaValue.lowerBound arr v
  change StrictSortedByCmp (if h : idx < arr.size then
    if (TlaValue.cmp arr[idx] v == .eq) = true then arr else arr.insertIdxIfInBounds idx v
    else arr.push v)
  split
  · next hlt =>
    split
    · exact hStrict
    · next hne =>
      rw [insertIdxIfInBounds_of_lt arr idx v hlt]
      have hGt : TlaValue.cmp v arr[idx] = .lt := by
        have h1 : TlaValue.cmp arr[idx] v ≠ .lt := hRight idx hlt (Nat.le_refl _)
        have h2 : TlaValue.cmp arr[idx] v ≠ .eq := fun heq => hne (by simp [heq])
        have h3 : TlaValue.cmp arr[idx] v = .gt := by
          cases hc : TlaValue.cmp arr[idx] v
          · exact absurd hc h1
          · exact absurd hc h2
          · rfl
        have hs := hOrd.symm arr[idx] v (hArrP idx hlt) hvP
        rw [h3] at hs; exact hs.symm
      intro i j hi hj hij
      have hsz : (arr.insertIdx idx v (Nat.le_of_lt hlt)).size = arr.size + 1 :=
        Array.size_insertIdx _
      rw [Array.getElem_insertIdx, Array.getElem_insertIdx]
      split
      · next hiLt =>
        split
        · next hjLt => exact hStrict i j (by omega) (by omega) hij
        · next hjGe =>
          split
          · exact hLeft i (by omega) hiLt
          · exact hStrict i (j - 1) (by omega) (by omega) (by omega)
      · next hiGe =>
        split
        · next hiEq =>
          have hjGt : ¬ j < idx := by omega
          have hjNe : ¬ j = idx := by omega
          simp only [hjGt, dite_false, hjNe]
          have hj1Lt : j - 1 < arr.size := by omega
          by_cases hj1 : j - 1 = idx
          · simpa [hj1] using hGt
          · exact hOrd.trans_lt_le v arr[idx] arr[j - 1]
              hvP (hArrP idx hlt) (hArrP (j - 1) hj1Lt) hGt
              (hStrict.toSorted idx (j - 1) hlt hj1Lt (by omega))
        · next hiNe =>
          have hjGt : ¬ j < idx := by omega
          have hjNe : ¬ j = idx := by omega
          simp only [hjGt, dite_false, hjNe]
          exact hStrict (i - 1) (j - 1) (by omega) (by omega) (by omega)
  · next hge =>
    have hIdxEq : idx = arr.size := by omega
    intro i j hi hj hij
    rw [Array.size_push] at hi hj
    by_cases hjLast : j = arr.size
    · subst hjLast
      have hiLt : i < arr.size := by omega
      rw [Array.getElem_push_lt hiLt, Array.getElem_push_eq]
      exact hLeft i hiLt (by omega)
    · have hiLt : i < arr.size := by omega
      have hjLt : j < arr.size := by omega
      rw [Array.getElem_push_lt hiLt, Array.getElem_push_lt hjLt]
      exact hStrict i j hiLt hjLt hij

/-! ### 5. `dedupSorted` Verification -/

private structure DedupGoInv (arr : Array TlaValue) (i : Nat)
    (acc : Array TlaValue) (prev : TlaValue) : Prop where
  pos : 0 < acc.size
  size_le : acc.size ≤ i
  last_eq : acc[acc.size - 1] = prev
  sub : ∀ x ∈ acc.toList, x ∈ arr.toList
  covers : ∀ (k : Nat) (hk : k < arr.size), k < i →
    ∃ (j : Nat) (hj : j < acc.size), TlaValue.cmp acc[j] arr[k] = .eq
  adj_ne : ∀ (j : Nat) (hj : j + 1 < acc.size),
    TlaValue.cmp acc[j] acc[j + 1] ≠ .eq
  orig_idx : ∃ (idxs : Nat → Nat),
    (∀ (j : Nat) (hj : j < acc.size), ∃ h : idxs j < arr.size, arr[idxs j] = acc[j]) ∧
    (∀ (j1 j2 : Nat), j1 < j2 → j2 < acc.size → idxs j1 < idxs j2) ∧
    (∀ (j : Nat), j < acc.size → idxs j < i)

private def DedupResultProp (arr res : Array TlaValue) : Prop :=
  0 < res.size ∧
  res.size ≤ arr.size ∧
  (∀ x ∈ res.toList, x ∈ arr.toList) ∧
  (∀ (k : Nat) (hk : k < arr.size), ∃ (j : Nat) (hj : j < res.size),
    TlaValue.cmp res[j] arr[k] = .eq) ∧
  (∀ (j : Nat) (hj : j + 1 < res.size), TlaValue.cmp res[j] res[j + 1] ≠ .eq) ∧
  (∃ (idxs : Nat → Nat),
    (∀ (j : Nat) (hj : j < res.size), ∃ h : idxs j < arr.size, arr[idxs j] = res[j]) ∧
    (∀ (j1 j2 : Nat), j1 < j2 → j2 < res.size → idxs j1 < idxs j2))

private theorem dedupSorted_go_inv (arr : Array TlaValue)
    (i : Nat) (hi : i ≤ arr.size) (acc : Array TlaValue) (prev : TlaValue)
    (hInv : DedupGoInv arr i acc prev) :
    DedupResultProp arr (TlaValue.dedupSorted.go arr i acc prev) := by
  rw [TlaValue.dedupSorted.go]
  by_cases hlt : i < arr.size
  · simp only [hlt, dite_true]
    by_cases heq : (TlaValue.cmp prev arr[i] == .eq) = true
    · simp only [heq, ite_true]
      have hcmpEq : TlaValue.cmp prev arr[i] = .eq := eq_of_beq heq
      have hInv' : DedupGoInv arr (i + 1) acc prev := {
        pos := hInv.pos
        size_le := by have := hInv.size_le; omega
        last_eq := hInv.last_eq
        sub := hInv.sub
        covers := fun k hk hki => by
          by_cases hkeq : k = i
          · subst hkeq
            refine ⟨acc.size - 1, by have := hInv.pos; omega, ?_⟩
            rw [hInv.last_eq]; exact hcmpEq
          · exact hInv.covers k hk (by omega)
        adj_ne := hInv.adj_ne
        orig_idx := by
          rcases hInv.orig_idx with ⟨idxs, hval, hinc, hlti⟩
          exact ⟨idxs, hval, hinc, fun j hj => by have := hlti j hj; omega⟩
      }
      exact dedupSorted_go_inv arr (i + 1) (by omega) acc prev hInv'
    · simp only [heq]
      have hcmpNe : TlaValue.cmp prev arr[i] ≠ .eq := fun h => heq (by simp [h])
      have hPos' : 0 < (acc.push arr[i]).size := by simp [Array.size_push]
      have hInv' : DedupGoInv arr (i + 1) (acc.push arr[i]) arr[i] := {
        pos := hPos'
        size_le := by rw [Array.size_push]; have := hInv.size_le; omega
        last_eq := by simp [Array.getElem_push_eq]
        sub := fun x hx => by
          rw [Array.mem_toList_iff] at hx ⊢
          cases Array.mem_push.1 hx with
          | inl hin => exact Array.mem_toList_iff.1 (hInv.sub x (Array.mem_toList_iff.2 hin))
          | inr hEq => subst hEq; exact Array.getElem_mem hlt
        covers := fun k hk hki => by
          by_cases hkeq : k = i
          · subst hkeq
            refine ⟨acc.size, by rw [Array.size_push]; omega, ?_⟩
            rw [Array.getElem_push_eq]; exact cmp_refl arr[k]
          · rcases hInv.covers k hk (by omega) with ⟨j, hj, hjEq⟩
            refine ⟨j, by rw [Array.size_push]; omega, ?_⟩
            rw [Array.getElem_push_lt hj]; exact hjEq
        adj_ne := fun j hj => by
          rw [Array.size_push] at hj
          by_cases hjLast : j + 1 = acc.size
          · have hjEq : j = acc.size - 1 := by omega
            have hjLt : j < acc.size := by omega
            rw [Array.getElem_push_lt hjLt]
            simp only [hjLast, Array.getElem_push_eq]
            have hlast : acc[j] = prev := by simpa [hjEq] using hInv.last_eq
            rw [hlast]; exact hcmpNe
          · have hj1 : j < acc.size := by omega
            have hj2 : j + 1 < acc.size := by omega
            rw [Array.getElem_push_lt hj1, Array.getElem_push_lt hj2]
            exact hInv.adj_ne j hj2
        orig_idx := by
          rcases hInv.orig_idx with ⟨idxs, hval, hinc, hlti⟩
          let idxs' : Nat → Nat := fun j => if j < acc.size then idxs j else i
          refine ⟨idxs', ?_, ?_, ?_⟩
          · intro j hj
            rw [Array.size_push] at hj
            dsimp only [idxs']
            by_cases hjLt : j < acc.size
            · simp only [hjLt, ite_true]
              rcases hval j hjLt with ⟨h1, h2⟩
              exact ⟨h1, by rw [Array.getElem_push_lt hjLt]; exact h2⟩
            · simp only [hjLt, ite_false]
              have hEq : j = acc.size := by omega
              exact ⟨hlt, by simp [hEq, Array.getElem_push_eq]⟩
          · intro j1 j2 hj12 hj2
            rw [Array.size_push] at hj2
            dsimp only [idxs']
            have hj1Lt : j1 < acc.size := by omega
            simp only [hj1Lt, ite_true]
            by_cases hj2Lt : j2 < acc.size
            · simp only [hj2Lt, ite_true]
              exact hinc j1 j2 hj12 hj2Lt
            · simp only [hj2Lt, ite_false]
              exact hlti j1 hj1Lt
          · intro j hj
            rw [Array.size_push] at hj
            dsimp only [idxs']
            by_cases hjLt : j < acc.size
            · simp only [hjLt, ite_true]
              have := hlti j hjLt; omega
            · simp only [hjLt, ite_false]; omega
      }
      exact dedupSorted_go_inv arr (i + 1) (by omega) (acc.push arr[i]) arr[i] hInv'
  · simp only [hlt, dite_false]
    have hiEq : i = arr.size := by omega
    have hszLe : acc.size ≤ arr.size := by have := hInv.size_le; omega
    rcases hInv.orig_idx with ⟨idxs, hval, hinc, _⟩
    exact ⟨hInv.pos, hszLe, hInv.sub,
      fun k hk => hInv.covers k hk (by omega), hInv.adj_ne, ⟨idxs, hval, hinc⟩⟩
termination_by arr.size - i

private theorem dedupSorted_master (arr : Array TlaValue) :
    let res := TlaValue.dedupSorted arr
    res.size ≤ arr.size ∧
    (∀ x ∈ res.toList, x ∈ arr.toList) ∧
    (∀ (k : Nat) (hk : k < arr.size), ∃ (j : Nat) (hj : j < res.size),
      TlaValue.cmp res[j] arr[k] = .eq) ∧
    (∀ (j : Nat) (hj : j + 1 < res.size), TlaValue.cmp res[j] res[j + 1] ≠ .eq) ∧
    (∃ (idxs : Nat → Nat),
      (∀ (j : Nat) (hj : j < res.size), ∃ h : idxs j < arr.size, arr[idxs j] = res[j]) ∧
      (∀ (j1 j2 : Nat), j1 < j2 → j2 < res.size → idxs j1 < idxs j2)) := by
  dsimp only
  unfold TlaValue.dedupSorted
  by_cases hle : arr.size ≤ 1
  · simp only [hle, dite_true]
    refine ⟨Nat.le_refl _, fun _ h => h, fun k hk => ⟨k, hk, cmp_refl arr[k]⟩,
      fun j hj => by omega, ?_⟩
    exact ⟨fun j => j, fun j hj => ⟨hj, rfl⟩, fun _ _ h _ => h⟩
  · simp only [hle, dite_false]
    have hpos : 0 < arr.size := by omega
    let acc0 : Array TlaValue := (Array.mkEmpty arr.size).push arr[0]
    have hacc0_size : acc0.size = 1 := by simp [acc0]
    have hacc0_get0 : ∀ (h : 0 < acc0.size), acc0[0] = arr[0] := by
      intro h; simp [acc0]
    have hInv0 : DedupGoInv arr 1 acc0 arr[0] := {
      pos := by omega
      size_le := by omega
      last_eq := by simp [hacc0_size, hacc0_get0]
      sub := fun x hx => by
        rw [Array.mem_toList_iff] at hx ⊢
        simp [acc0] at hx
        subst hx
        exact Array.getElem_mem hpos
      covers := fun k hk hk1 => by
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨0, by omega, by rw [hacc0_get0]; exact cmp_refl arr[0]⟩
      adj_ne := fun j hj => by omega
      orig_idx := ⟨fun _ => 0,
        fun j hj => ⟨hpos, by
          have hj0 : j = 0 := by omega
          subst hj0
          exact (hacc0_get0 hj).symm⟩,
        fun j1 j2 h hj2 => by omega,
        fun _ _ => Nat.zero_lt_one⟩
    }
    have hres := dedupSorted_go_inv arr 1 (by omega) acc0 arr[0] hInv0
    exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

/-- `dedupSorted` never increases array length. -/
theorem dedupSorted_size_le (arr : Array TlaValue) :
    (TlaValue.dedupSorted arr).size ≤ arr.size :=
  (dedupSorted_master arr).1

/-- Every element of `dedupSorted arr` comes directly from `arr`. -/
theorem dedupSorted_subset (arr : Array TlaValue) :
    ∀ x ∈ (TlaValue.dedupSorted arr).toList, x ∈ arr.toList :=
  (dedupSorted_master arr).2.1

/-- Unconditional coverage: every element of `arr` has a `cmp`-equal representative
    in `dedupSorted arr`. -/
theorem dedupSorted_covers (arr : Array TlaValue) :
    ∀ (k : Nat) (hk : k < arr.size),
      ∃ (j : Nat) (hj : j < (TlaValue.dedupSorted arr).size),
        TlaValue.cmp (TlaValue.dedupSorted arr)[j] arr[k] = .eq :=
  (dedupSorted_master arr).2.2.1

/-- Unconditional adjacent distinctness: no two adjacent elements in `dedupSorted arr`
    compare equal. -/
theorem dedupSorted_adj_ne (arr : Array TlaValue) :
    ∀ (j : Nat) (hj : j + 1 < (TlaValue.dedupSorted arr).size),
      TlaValue.cmp (TlaValue.dedupSorted arr)[j] (TlaValue.dedupSorted arr)[j + 1] ≠ .eq :=
  (dedupSorted_master arr).2.2.2.1

/-- `dedupSorted` preserves `SortedByCmp` (and makes adjacent pairs strictly increasing). -/
theorem dedupSorted_preserves_sorted {arr : Array TlaValue} (hSorted : SortedByCmp arr) :
    SortedByCmp (TlaValue.dedupSorted arr) ∧
    (∀ (j : Nat) (hj : j + 1 < (TlaValue.dedupSorted arr).size),
      TlaValue.cmp (TlaValue.dedupSorted arr)[j] (TlaValue.dedupSorted arr)[j + 1] = .lt) := by
  have hm := dedupSorted_master arr
  rcases hm.2.2.2.2 with ⟨idxs, hval, hinc⟩
  have hS : SortedByCmp (TlaValue.dedupSorted arr) := by
    intro j1 j2 hj1 hj2 hj12
    rcases hval j1 hj1 with ⟨hi1, heq1⟩
    rcases hval j2 hj2 with ⟨hi2, heq2⟩
    rw [← heq1, ← heq2]
    exact hSorted _ _ hi1 hi2 (hinc j1 j2 hj12 hj2)
  refine ⟨hS, fun j hj => ?_⟩
  have hnotGt := hS j (j + 1) (by omega) hj (by omega)
  have hnotEq := hm.2.2.2.1 j hj
  cases h : TlaValue.cmp (TlaValue.dedupSorted arr)[j] (TlaValue.dedupSorted arr)[j + 1]
  · rfl
  · exact absurd h hnotEq
  · exact absurd h hnotGt

/-- Full strict sortedness of `dedupSorted arr`: when `arr` is `SortedByCmp` and its
    elements satisfy `CmpOrderOn`, `dedupSorted arr` is strictly sorted (zero duplicates). -/
theorem dedupSorted_strictSorted {arr : Array TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (hSorted : SortedByCmp arr)
    (hArrP : ∀ (i : Nat) (h : i < arr.size), P arr[i]) :
    StrictSortedByCmp (TlaValue.dedupSorted arr) := by
  have ⟨hS, hAdj⟩ := dedupSorted_preserves_sorted hSorted
  have hSub := dedupSorted_subset arr
  have hResP : ∀ (k : Nat) (hk : k < (TlaValue.dedupSorted arr).size),
      P (TlaValue.dedupSorted arr)[k] := by
    intro k hk
    have hmem : (TlaValue.dedupSorted arr)[k] ∈ arr.toList :=
      hSub _ (Array.mem_toList_iff.2 (Array.getElem_mem hk))
    rw [Array.mem_toList_iff] at hmem
    rcases Array.mem_iff_getElem.1 hmem with ⟨idx, hidx, heq⟩
    rw [← heq]; exact hArrP idx hidx
  intro i j hi hj hij
  by_cases hNext : i + 1 = j
  · subst hNext; exact hAdj i hj
  · have hlt1 : TlaValue.cmp (TlaValue.dedupSorted arr)[i] (TlaValue.dedupSorted arr)[i + 1] = .lt :=
      hAdj i (by omega)
    have hle2 : TlaValue.cmp (TlaValue.dedupSorted arr)[i + 1] (TlaValue.dedupSorted arr)[j] ≠ .gt :=
      hS (i + 1) j (by omega) hj (by omega)
    exact hOrd.trans_lt_le _ _ _ (hResP i hi) (hResP (i + 1) (by omega)) (hResP j hj) hlt1 hle2

/-- Exact membership equivalence for `dedupSorted`: deduplication neither adds nor loses
    any element modulo `TlaValue.cmp`. -/
theorem dedupSorted_mem_iff {arr : Array TlaValue} {v : TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P)
    (hArrP : ∀ (i : Nat) (h : i < arr.size), P arr[i]) (hvP : P v) :
    MemCmp v (TlaValue.dedupSorted arr) ↔ MemCmp v arr := by
  constructor
  · intro ⟨j, hj, hjEq⟩
    have hmem : (TlaValue.dedupSorted arr)[j] ∈ arr.toList :=
      dedupSorted_subset arr _ (Array.mem_toList_iff.2 (Array.getElem_mem hj))
    rw [Array.mem_toList_iff] at hmem
    rcases Array.mem_iff_getElem.1 hmem with ⟨k, hk, hkeq⟩
    exact ⟨k, hk, by rw [hkeq]; exact hjEq⟩
  · intro ⟨k, hk, hkEq⟩
    rcases dedupSorted_covers arr k hk with ⟨j, hj, hjEq⟩
    have hmem : (TlaValue.dedupSorted arr)[j] ∈ arr.toList :=
      dedupSorted_subset arr _ (Array.mem_toList_iff.2 (Array.getElem_mem hj))
    rw [Array.mem_toList_iff] at hmem
    rcases Array.mem_iff_getElem.1 hmem with ⟨m, hm, hmeq⟩
    have hjP : P (TlaValue.dedupSorted arr)[j] := by rw [← hmeq]; exact hArrP m hm
    exact ⟨j, hj, hOrd.trans_eq _ _ _ hjP (hArrP k hk) hvP hjEq hkEq⟩

/-! ### 6. `mkSet` & Verified Canonical Set Construction (`mkSetCanonical`) -/

private theorem array_qsort_size {α : Type} (as : Array α) (lt : α → α → Bool) :
    (as.qsort lt).size = as.size := by
  unfold Array.qsort
  split
  · rfl
  · simp

/-- `TlaValue.mkSet` always returns a `.set` value whose cardinality does not exceed
    the input array size. -/
theorem mkSet_is_set (elems : Array TlaValue) :
    ∃ out : Array TlaValue, TlaValue.mkSet elems = .set out ∧ out.size ≤ elems.size := by
  unfold TlaValue.mkSet
  split
  · exact ⟨elems, rfl, Nat.le_refl _⟩
  · refine ⟨TlaValue.dedupSorted (elems.qsort (fun a b => TlaValue.cmp a b == .lt)), rfl, ?_⟩
    calc
      (TlaValue.dedupSorted (elems.qsort (fun a b => TlaValue.cmp a b == .lt))).size
          ≤ (elems.qsort (fun a b => TlaValue.cmp a b == .lt)).size := dedupSorted_size_le _
      _ = elems.size := array_qsort_size _ _

/-- Membership equivalence for `mkSet` on trivial sets (`elems.size ≤ 1`). -/
theorem mkSet_mem_of_size_le_one (elems : Array TlaValue) (h : elems.size ≤ 1) :
    TlaValue.mkSet elems = .set elems := by
  unfold TlaValue.mkSet
  simp [h]

/-- Verified canonical set builder using Lean's kernel-verified `List.mergeSort` +
    `TlaValue.dedupSorted`. -/
def mkSetCanonicalElems (elems : Array TlaValue) : Array TlaValue :=
  TlaValue.dedupSorted ((elems.toList.mergeSort (fun a b => TlaValue.cmp a b != .gt)).toArray)

def mkSetCanonical (elems : Array TlaValue) : TlaValue :=
  .set (mkSetCanonicalElems elems)

/-- Every element in the merge-sorted array comes from `elems` and vice versa (permutation). -/
private theorem mergeSort_toArray_perm (elems : Array TlaValue) :
    ((elems.toList.mergeSort (fun a b => TlaValue.cmp a b != .gt)).toArray).toList.Perm
      elems.toList := by
  simpa using List.mergeSort_perm elems.toList (fun a b => TlaValue.cmp a b != .gt)

/-- Total-order helper: `le a b := (cmp a b != .gt)` is transitive and total on `P`. -/
private theorem cmp_le_total {P : TlaValue → Prop} (hOrd : CmpOrderOn P)
    {a b : TlaValue} (ha : P a) (hb : P b) :
    ((TlaValue.cmp a b != .gt) || (TlaValue.cmp b a != .gt)) = true := by
  cases h : TlaValue.cmp a b with
  | lt => rfl
  | eq => rfl
  | gt =>
    have hs := hOrd.symm a b ha hb
    rw [h] at hs
    simp [← hs]

private theorem cmp_le_trans {P : TlaValue → Prop} (hOrd : CmpOrderOn P)
    {a b c : TlaValue} (ha : P a) (hb : P b) (hc : P c)
    (hab : (TlaValue.cmp a b != .gt) = true) (hbc : (TlaValue.cmp b c != .gt) = true) :
    (TlaValue.cmp a c != .gt) = true := by
  have h1 : TlaValue.cmp a b ≠ .gt := by simpa using hab
  have h2 : TlaValue.cmp b c ≠ .gt := by simpa using hbc
  cases h : TlaValue.cmp a b with
  | lt =>
    have hlt := hOrd.trans_lt_le a b c ha hb hc h h2
    simp [hlt]
  | eq =>
    cases h' : TlaValue.cmp b c with
    | lt =>
      have hlt := hOrd.trans_le_lt a b c ha hb hc h1 h'
      simp [hlt]
    | eq =>
      have heq := hOrd.trans_eq a b c ha hb hc h h'
      simp [heq]
    | gt => exact absurd h' h2
  | gt => exact absurd h h1

/-- Exact membership equivalence for canonical set construction (`mkSetCanonicalElems`):
    `MemCmp v (mkSetCanonicalElems elems) ↔ MemCmp v elems`! -/
theorem mkSetCanonical_mem_iff {elems : Array TlaValue} {v : TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P)
    (hElemsP : ∀ x ∈ elems.toList, P x) (hvP : P v) :
    MemCmp v (mkSetCanonicalElems elems) ↔ MemCmp v elems := by
  unfold mkSetCanonicalElems
  let sorted := (elems.toList.mergeSort (fun a b => TlaValue.cmp a b != .gt)).toArray
  have hPerm : sorted.toList.Perm elems.toList := mergeSort_toArray_perm elems
  have hSortedP : ∀ (i : Nat) (h : i < sorted.size), P sorted[i] := by
    intro i hi
    have hmem : sorted[i] ∈ sorted.toList := Array.mem_toList_iff.2 (Array.getElem_mem hi)
    exact hElemsP _ (hPerm.subset hmem)
  rw [dedupSorted_mem_iff hOrd hSortedP hvP]
  constructor
  · intro ⟨i, hi, hiEq⟩
    have hmem : sorted[i] ∈ elems.toList :=
      hPerm.subset (Array.mem_toList_iff.2 (Array.getElem_mem hi))
    rw [Array.mem_toList_iff] at hmem
    rcases Array.mem_iff_getElem.1 hmem with ⟨k, hk, hkeq⟩
    exact ⟨k, hk, by rw [hkeq]; exact hiEq⟩
  · intro ⟨k, hk, hkEq⟩
    have hmem : elems[k] ∈ sorted.toList :=
      hPerm.symm.subset (Array.mem_toList_iff.2 (Array.getElem_mem hk))
    rw [Array.mem_toList_iff] at hmem
    rcases Array.mem_iff_getElem.1 hmem with ⟨i, hi, hieq⟩
    exact ⟨i, hi, by rw [hieq]; exact hkEq⟩

/-- Verified set construction by repeated `insertSorted` (no `qsort` needed):
    guarantees BOTH `StrictSortedByCmp` and exact `setMem` equivalence! -/
def mkSetByInsert (elems : Array TlaValue) : Array TlaValue :=
  elems.foldl TlaValue.insertSorted #[]

private theorem mkSetByInsert_foldl_inv {P : TlaValue → Prop} (hOrd : CmpOrderOn P)
    (xs : List TlaValue) (acc : Array TlaValue)
    (hXsP : ∀ x ∈ xs, P x)
    (hAccP : ∀ (i : Nat) (h : i < acc.size), P acc[i])
    (hAccStrict : StrictSortedByCmp acc) :
    let res := xs.foldl TlaValue.insertSorted acc
    StrictSortedByCmp res ∧
    (∀ (i : Nat) (h : i < res.size), P res[i]) ∧
    (∀ v, P v → (MemCmp v res ↔ MemCmp v acc ∨ ∃ x ∈ xs, TlaValue.cmp x v = .eq)) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨hAccStrict, hAccP, fun v _ => ?_⟩
    simp
  | cons x xs ih =>
    have hxP : P x := hXsP x (List.mem_cons_self ..)
    have hRestP : ∀ y ∈ xs, P y := fun y hy => hXsP y (List.mem_cons_of_mem x hy)
    let acc1 := TlaValue.insertSorted acc x
    have hAcc1Strict : StrictSortedByCmp acc1 :=
      insertSorted_preserves_strictSorted hOrd hAccStrict hAccP hxP
    have hAcc1P : ∀ (i : Nat) (h : i < acc1.size), P acc1[i] := by
      intro i hi
      have hmem := (insertSorted_mem_preserved acc x acc1[i]).2
        (Array.mem_toList_iff.2 (Array.getElem_mem hi))
      cases hmem with
      | inl hin =>
        rw [Array.mem_toList_iff] at hin
        rcases Array.mem_iff_getElem.1 hin with ⟨k, hk, hkeq⟩
        rw [← hkeq]; exact hAccP k hk
      | inr heq => rw [heq]; exact hxP
    have ⟨hS, hP, hM⟩ := ih acc1 hRestP hAcc1P hAcc1Strict
    refine ⟨hS, hP, fun v hvP => ?_⟩
    rw [List.foldl_cons, hM v hvP]
    constructor
    · intro h
      rcases h with hIn1 | ⟨y, hy, hyEq⟩
      · rcases hIn1 with ⟨i, hi, hiEq⟩
        have hmem := (insertSorted_mem_preserved acc x acc1[i]).2
          (Array.mem_toList_iff.2 (Array.getElem_mem hi))
        cases hmem with
        | inl hin =>
          rw [Array.mem_toList_iff] at hin
          rcases Array.mem_iff_getElem.1 hin with ⟨k, hk, hkeq⟩
          exact Or.inl ⟨k, hk, by rw [hkeq]; exact hiEq⟩
        | inr heq =>
          exact Or.inr ⟨x, List.mem_cons_self .., by rw [← heq]; exact hiEq⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hyEq⟩
    · intro h
      rcases h with ⟨k, hk, hkEq⟩ | ⟨y, hy, hyEq⟩
      · have hmem := (insertSorted_mem_preserved acc x acc[k]).1
          (Array.mem_toList_iff.2 (Array.getElem_mem hk))
        rw [Array.mem_toList_iff] at hmem
        rcases Array.mem_iff_getElem.1 hmem with ⟨i, hi, hieq⟩
        exact Or.inl ⟨i, hi, by rw [hieq]; exact hkEq⟩
      · cases List.mem_cons.1 hy with
        | inl hyx =>
          subst hyx
          rcases insertSorted_mem_self acc y with ⟨i, hi, hiEq⟩
          exact Or.inl ⟨i, hi, hOrd.trans_eq _ _ _ (hAcc1P i hi) hxP hvP hiEq hyEq⟩
        | inr hyxs =>
          exact Or.inr ⟨y, hyxs, hyEq⟩

/-- `mkSetByInsert` produces a strictly sorted canonical set with exact `setMem`
    equivalence to membership in the input array! -/
theorem mkSetByInsert_spec {elems : Array TlaValue} {P : TlaValue → Prop}
    (hOrd : CmpOrderOn P) (hElemsP : ∀ x ∈ elems.toList, P x) :
    StrictSortedByCmp (mkSetByInsert elems) ∧
    (∀ v, P v → (TlaValue.setMem v (mkSetByInsert elems) = true ↔ MemCmp v elems)) := by
  unfold mkSetByInsert
  rw [← Array.foldl_toList]
  have hEmptyStrict : StrictSortedByCmp #[] := fun _ _ hi => by simp at hi
  have hEmptyP : ∀ (i : Nat) (h : i < (#[] : Array TlaValue).size), P (#[] : Array TlaValue)[i] :=
    fun _ hi => by simp at hi
  have ⟨hS, hP, hM⟩ := mkSetByInsert_foldl_inv hOrd elems.toList #[] hElemsP hEmptyP hEmptyStrict
  refine ⟨hS, fun v hvP => ?_⟩
  rw [setMem_iff hOrd hS.toSorted hP hvP, hM v hvP]
  constructor
  · intro h
    rcases h with ⟨_, hi, _⟩ | ⟨x, hx, hxEq⟩
    · simp at hi
    · rw [Array.mem_toList_iff] at hx
      rcases Array.mem_iff_getElem.1 hx with ⟨k, hk, hkeq⟩
      exact ⟨k, hk, by rw [hkeq]; exact hxEq⟩
  · intro ⟨k, hk, hkEq⟩
    exact Or.inr ⟨elems[k], Array.mem_toList_iff.2 (Array.getElem_mem hk), hkEq⟩

/-! ### 7. `EXCEPT` Key-Preservation Theorems (Unconditional on `TlaValue`) -/

private theorem findRecordFieldIdx_go_eq (fields : Array (String × TlaValue)) (key : String)
    (lo hi idx : Nat) (h : TlaValue.findRecordFieldIdx.go fields key lo hi = some idx) :
    ∃ hlt : idx < fields.size, fields[idx].1 = key := by
  unfold TlaValue.findRecordFieldIdx.go at h
  split at h
  · dsimp only at h
    split at h
    · next hmid =>
      cases hcmp : compare fields[lo + (hi - lo) / 2].1 key with
      | eq =>
        simp only [hcmp] at h
        cases h
        exact ⟨hmid, (compare_string_eq_iff _ _).1 hcmp⟩
      | lt =>
        simp only [hcmp] at h
        exact findRecordFieldIdx_go_eq fields key (lo + (hi - lo) / 2 + 1) hi idx h
      | gt =>
        simp only [hcmp] at h
        exact findRecordFieldIdx_go_eq fields key lo (lo + (hi - lo) / 2) idx h
    · cases h
  · cases h
termination_by hi - lo

/-- Whenever `findRecordFieldIdx fields key = some idx`, `idx` is in bounds and
    `fields[idx].1 = key`. -/
theorem findRecordFieldIdx_eq (fields : Array (String × TlaValue)) (key : String) (idx : Nat)
    (h : TlaValue.findRecordFieldIdx fields key = some idx) :
    ∃ hlt : idx < fields.size, fields[idx].1 = key :=
  findRecordFieldIdx_go_eq fields key 0 fields.size idx h

private theorem findFnKeyIdx_go_eq (entries : Array (TlaValue × TlaValue)) (key : TlaValue)
    (lo hi idx : Nat) (h : TlaValue.findFnKeyIdx.go entries key lo hi = some idx) :
    ∃ hlt : idx < entries.size, TlaValue.cmp entries[idx].1 key = .eq := by
  unfold TlaValue.findFnKeyIdx.go at h
  split at h
  · dsimp only at h
    split at h
    · next hmid =>
      cases hcmp : TlaValue.cmp entries[lo + (hi - lo) / 2].1 key with
      | eq =>
        simp only [hcmp] at h
        cases h
        exact ⟨hmid, hcmp⟩
      | lt =>
        simp only [hcmp] at h
        exact findFnKeyIdx_go_eq entries key (lo + (hi - lo) / 2 + 1) hi idx h
      | gt =>
        simp only [hcmp] at h
        exact findFnKeyIdx_go_eq entries key lo (lo + (hi - lo) / 2) idx h
    · cases h
  · cases h
termination_by hi - lo

/-- Whenever `findFnKeyIdx entries key = some idx`, `idx` is in bounds and
    `entries[idx].1` compares equal to `key`. -/
theorem findFnKeyIdx_eq (entries : Array (TlaValue × TlaValue)) (key : TlaValue) (idx : Nat)
    (h : TlaValue.findFnKeyIdx entries key = some idx) :
    ∃ hlt : idx < entries.size, TlaValue.cmp entries[idx].1 key = .eq :=
  findFnKeyIdx_go_eq entries key 0 entries.size idx h

private theorem array_set_map_eq_self {α β : Type} (arr : Array α) (f : α → β)
    (i : Nat) (hi : i < arr.size) (v : α) (hf : f v = f arr[i]) :
    (arr.set i v hi).map f = arr.map f := by
  apply Array.ext
  · simp [Array.size_set]
  · intro j hj1 hj2
    rw [Array.getElem_map, Array.getElem_map, Array.getElem_set]
    split
    · next heq => subst heq; exact hf
    · rfl

/-- **`EXCEPT` Key-Preservation (Records)**: `[r EXCEPT ![k] = v]` preserves the exact
    record key array verbatim (and therefore record canonical key ordering). -/
theorem exceptSingle_record_keys_eq (fields : Array (String × TlaValue))
    (key newVal out : TlaValue)
    (h : TlaValue.exceptSingle (.record fields) key newVal = .ok out) :
    ∃ fields' : Array (String × TlaValue),
      out = .record fields' ∧ fields'.map Prod.fst = fields.map Prod.fst := by
  unfold TlaValue.exceptSingle at h
  cases key with
  | str name =>
    dsimp only at h
    cases hfind : TlaValue.findRecordFieldIdx fields name with
    | none =>
      simp only [hfind] at h
      cases h
      exact ⟨fields, rfl, rfl⟩
    | some idx =>
      simp only [hfind] at h
      have ⟨hlt, hname⟩ := findRecordFieldIdx_eq fields name idx hfind
      simp only [hlt, dite_true] at h
      cases h
      refine ⟨fields.set idx (name, newVal) hlt, rfl, ?_⟩
      exact array_set_map_eq_self fields Prod.fst idx hlt (name, newVal) hname.symm
  | bool _ | int _ | modelVal _ | set _ | tuple _ | record _ | fn _
  | interval _ _ | lazySet _ | opVal _ _ _ =>
    cases h
    exact ⟨fields, rfl, rfl⟩

/-- **`EXCEPT` Key-Preservation (Functions)**: `[f EXCEPT ![k] = v]` preserves the exact
    function domain key array verbatim (and therefore domain canonical key ordering). -/
theorem exceptSingle_fn_keys_eq (entries : Array (TlaValue × TlaValue))
    (key newVal out : TlaValue)
    (h : TlaValue.exceptSingle (.fn entries) key newVal = .ok out) :
    ∃ entries' : Array (TlaValue × TlaValue),
      out = .fn entries' ∧ entries'.map Prod.fst = entries.map Prod.fst := by
  unfold TlaValue.exceptSingle at h
  dsimp only at h
  cases hfind : TlaValue.findFnKeyIdx entries key with
  | none =>
    simp only [hfind] at h
    cases h
    exact ⟨entries, rfl, rfl⟩
  | some idx =>
    simp only [hfind] at h
    split at h
    · next hlt =>
      cases h
      refine ⟨entries.set idx (entries[idx].1, newVal) hlt, rfl, ?_⟩
      exact array_set_map_eq_self entries Prod.fst idx hlt (entries[idx].1, newVal) rfl
    · cases h
      exact ⟨entries, rfl, rfl⟩

/-- **`EXCEPT` Size-Preservation (Tuples)**: `[t EXCEPT ![i] = v]` preserves tuple length. -/
theorem exceptSingle_tuple_size_eq (elems : Array TlaValue)
    (key newVal out : TlaValue)
    (h : TlaValue.exceptSingle (.tuple elems) key newVal = .ok out) :
    ∃ elems' : Array TlaValue, out = .tuple elems' ∧ elems'.size = elems.size := by
  unfold TlaValue.exceptSingle at h
  cases key with
  | int idx =>
    dsimp only at h
    split at h
    · split at h
      · next hlt =>
        cases h
        exact ⟨elems.set (idx - 1).toNat newVal hlt, rfl, Array.size_set ..⟩
      · cases h; exact ⟨elems, rfl, rfl⟩
    · cases h; exact ⟨elems, rfl, rfl⟩
  | bool _ | str _ | modelVal _ | set _ | tuple _ | record _ | fn _
  | interval _ _ | lazySet _ | opVal _ _ _ =>
    cases h
    exact ⟨elems, rfl, rfl⟩

/-- **Unified `EXCEPT` Domain-Preservation Theorem (`exceptSingle`)**:
    For ANY TLA+ value `fnVal`, `key`, `newVal`, if `exceptSingle fnVal key newVal = .ok out`,
    then `DOMAIN out = DOMAIN fnVal` unconditionally! -/
theorem exceptSingle_preserves_domain (fnVal key newVal out : TlaValue)
    (h : TlaValue.exceptSingle fnVal key newVal = .ok out) :
    TlaValue.domain out = TlaValue.domain fnVal := by
  cases fnVal with
  | tuple elems =>
    rcases exceptSingle_tuple_size_eq elems key newVal out h with ⟨elems', hout, hsz⟩
    rw [hout]
    simp [TlaValue.domain, hsz]
  | record fields =>
    rcases exceptSingle_record_keys_eq fields key newVal out h with ⟨fields', hout, hkeys⟩
    rw [hout]
    simp only [TlaValue.domain]
    have hmap : fields'.map (fun (k, _) => TlaValue.str k) =
        fields.map (fun (k, _) => TlaValue.str k) := by
      have h1 : (fun p : String × TlaValue => TlaValue.str p.1) = TlaValue.str ∘ Prod.fst := rfl
      change fields'.map (TlaValue.str ∘ Prod.fst) = fields.map (TlaValue.str ∘ Prod.fst)
      rw [← Array.map_map, ← Array.map_map, hkeys]
    rw [hmap]
  | fn entries =>
    rcases exceptSingle_fn_keys_eq entries key newVal out h with ⟨entries', hout, hkeys⟩
    rw [hout]
    simp [TlaValue.domain, hkeys]
  | bool _ | int _ | str _ | modelVal _ | set _ | interval _ _ | lazySet _ | opVal _ _ _ =>
    unfold TlaValue.exceptSingle evalErr at h
    cases h

/-- **Multi-level `EXCEPT` Domain-Preservation Theorem (`exceptUpdate`)**:
    For ANY non-empty update path `key :: rest`, updating `fnVal` via `exceptUpdate`
    preserves `DOMAIN fnVal` verbatim! -/
theorem exceptUpdate_preserves_domain (fnVal : TlaValue)
    (key : TlaValue) (rest : List TlaValue)
    (update : TlaValue → EvalM TlaValue) (out : TlaValue)
    (h : TlaValue.exceptUpdate fnVal (key :: rest) update = .ok out) :
    TlaValue.domain out = TlaValue.domain fnVal := by
  unfold TlaValue.exceptUpdate at h
  cases fnVal with
  | tuple elems =>
    cases key with
    | int idx =>
      dsimp only at h
      split at h
      · split at h
        · simp only [bind, Except.bind, pure, Except.pure] at h
          split at h
          · cases h
          · cases h
            simp [TlaValue.domain, Array.size_set]
        · simp [pure, Except.pure] at h; rw [← h]
      · simp [pure, Except.pure] at h; rw [← h]
    | bool _ | str _ | modelVal _ | set _ | tuple _ | record _ | fn _
    | interval _ _ | lazySet _ | opVal _ _ _ =>
      simp [pure, Except.pure] at h; rw [← h]
  | record fields =>
    cases key with
    | str name =>
      dsimp only at h
      cases hfind : TlaValue.findRecordFieldIdx fields name with
      | none => simp [hfind, pure, Except.pure] at h; rw [← h]
      | some idx =>
        have ⟨hlt, hname⟩ := findRecordFieldIdx_eq fields name idx hfind
        simp only [hfind, hlt, dite_true] at h
        cases hrec : TlaValue.exceptUpdate fields[idx].2 rest update with
        | error e => simp [hrec, bind, Except.bind] at h
        | ok updated =>
          simp [hrec, bind, Except.bind, pure, Except.pure] at h
          rw [← h]
          simp only [TlaValue.domain]
          have hkeys : (fields.set idx (name, updated) hlt).map Prod.fst = fields.map Prod.fst :=
            array_set_map_eq_self fields Prod.fst idx hlt (name, updated) hname.symm
          change Except.ok (TlaValue.set ((fields.set idx (name, updated) hlt).map (TlaValue.str ∘ Prod.fst))) =
                 Except.ok (TlaValue.set (fields.map (TlaValue.str ∘ Prod.fst)))
          rw [← Array.map_map, ← Array.map_map, hkeys]
    | bool _ | int _ | modelVal _ | set _ | tuple _ | record _ | fn _
    | interval _ _ | lazySet _ | opVal _ _ _ =>
      simp [pure, Except.pure] at h; rw [← h]
  | fn entries =>
    dsimp only at h
    cases hfind : TlaValue.findFnKeyIdx entries key with
    | none => simp [hfind, pure, Except.pure] at h; rw [← h]
    | some idx =>
      simp only [hfind] at h
      split at h
      · next hlt =>
        cases hrec : TlaValue.exceptUpdate entries[idx].2 rest update with
        | error e => simp [hrec, bind, Except.bind] at h
        | ok updated =>
          simp [hrec, bind, Except.bind, pure, Except.pure] at h
          rw [← h]
          have hkeys : (entries.set idx (entries[idx].1, updated) hlt).map Prod.fst =
              entries.map Prod.fst :=
            array_set_map_eq_self entries Prod.fst idx hlt (entries[idx].1, updated) rfl
          simp [TlaValue.domain, hkeys]
      · simp [pure, Except.pure] at h; rw [← h]
  | bool _ | int _ | str _ | modelVal _ | set _ | interval _ _ | lazySet _ | opVal _ _ _ =>
    unfold evalErr at h
    cases h

/-! ### 8. Direct Bridge to `Tla.Core.Fingerprint.fp63` -/

/-- Direct verification of `Tla.Core.fp63`: every 63-bit fingerprint produced by
    `Tla.Core.Fingerprint` fits strictly below `2^63` (unboxed tagged immediate). -/
theorem core_fp63_lt_bound (h : UInt64) : Tla.Core.fp63 h < 2 ^ 63 :=
  fp63_lt_bound h

end Tla.Proofs
