/-
  Tla/Proofs/LivenessSoundness.lean
  Formal soundness proofs for lasso counterexamples refuting LTL / TLA+ temporal
  properties (`<>P`, `[]<>P`, `<>[]P`, `P ~> Q`). Zero `sorry`, zero custom axioms.
-/

import Tla.Proofs.BfsSoundness

namespace Tla.Proofs

/-- An infinite sequence of states `s_0, s_1, s_2, ...`. -/
abbrev InfiniteRun (S : Type _) := Nat → S

/-- A run is valid over transition system `ts` iff it starts in `ts.init` and every
    consecutive pair `(run i, run (i + 1))` is a legal transition in `ts.next`. -/
def ValidRun {S A : Type _} (ts : TS S A) (run : InfiniteRun S) : Prop :=
  run 0 ∈ ts.init ∧ ∀ i : Nat, ∃ a : A, (a, run (i + 1)) ∈ ts.next (run i)

/-- A finite representation of an ultimately periodic infinite behavior (stem + non-empty cycle). -/
structure Lasso (S : Type _) where
  prefix_ : List S
  cycle : List S
  cycle_ne : cycle ≠ []

private theorem list_length_pos {α : Type _} {l : List α} (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons _ _ => simp

/-- Unroll a `Lasso` into its infinite periodic behavior `prefix_ · cycle^ω`. -/
def Lasso.toRun {S : Type _} (l : Lasso S) : InfiniteRun S := fun i =>
  if h : i < l.prefix_.length then
    l.prefix_[i]
  else
    let hpos : 0 < l.cycle.length := list_length_pos l.cycle_ne
    l.cycle[(i - l.prefix_.length) % l.cycle.length]'(Nat.mod_lt _ hpos)

/-- Validity predicate for a lasso over transition system `ts`. -/
structure ValidLasso {S A : Type _} (ts : TS S A) (l : Lasso S) : Prop where
  init_ok : l.toRun 0 ∈ ts.init
  prefix_steps :
    ∀ (i : Nat) (h1 : i < l.prefix_.length) (h2 : i + 1 < l.prefix_.length),
      ∃ a : A, (a, l.prefix_[i + 1]) ∈ ts.next l.prefix_[i]
  join_step :
    ∀ (hne : l.prefix_ ≠ []),
      ∃ a : A,
        (a, l.cycle[0]'(list_length_pos l.cycle_ne)) ∈
          ts.next (l.prefix_[l.prefix_.length - 1]'(Nat.sub_lt (list_length_pos hne) (by omega)))
  cycle_steps :
    ∀ (i : Nat) (h1 : i < l.cycle.length) (h2 : i + 1 < l.cycle.length),
      ∃ a : A, (a, l.cycle[i + 1]) ∈ ts.next l.cycle[i]
  loop_step :
    ∃ a : A,
      (a, l.cycle[0]'(list_length_pos l.cycle_ne)) ∈
        ts.next (l.cycle[l.cycle.length - 1]'(Nat.sub_lt (list_length_pos l.cycle_ne) (by omega)))

/-! ### Helper lemmas for `Lasso.toRun` -/

theorem Lasso.toRun_prefix {S : Type _} (l : Lasso S) {i : Nat} (h : i < l.prefix_.length) :
    l.toRun i = l.prefix_[i] := by
  unfold Lasso.toRun
  simp [h]

theorem Lasso.toRun_cycle {S : Type _} (l : Lasso S) {i : Nat} (h : l.prefix_.length ≤ i) :
    l.toRun i =
      l.cycle[(i - l.prefix_.length) % l.cycle.length]'(Nat.mod_lt _ (list_length_pos l.cycle_ne)) := by
  unfold Lasso.toRun
  have hnot : ¬ (i < l.prefix_.length) := by omega
  simp [hnot]

theorem Lasso.toRun_mem {S : Type _} (l : Lasso S) (i : Nat) :
    l.toRun i ∈ l.prefix_ ∨ l.toRun i ∈ l.cycle := by
  by_cases h : i < l.prefix_.length
  · rw [l.toRun_prefix h]
    exact Or.inl (List.getElem_mem h)
  · rw [l.toRun_cycle (by omega)]
    exact Or.inr (List.getElem_mem _)

theorem Lasso.toRun_mem_cycle {S : Type _} (l : Lasso S) {i : Nat} (h : l.prefix_.length ≤ i) :
    l.toRun i ∈ l.cycle := by
  rw [l.toRun_cycle h]
  exact List.getElem_mem _

/-- Every valid lasso over `ts` unrolls to a mathematically valid infinite run of `ts`. -/
theorem lasso_validRun {S A : Type _} {ts : TS S A} {l : Lasso S}
    (hv : ValidLasso ts l) : ValidRun ts l.toRun := by
  refine ⟨hv.init_ok, fun i => ?_⟩
  have hcycPos : 0 < l.cycle.length := list_length_pos l.cycle_ne
  by_cases h1 : i + 1 < l.prefix_.length
  · have h0 : i < l.prefix_.length := by omega
    rw [l.toRun_prefix h0, l.toRun_prefix h1]
    exact hv.prefix_steps i h0 h1
  · by_cases h0 : i < l.prefix_.length
    · have hiEq : i = l.prefix_.length - 1 := by omega
      have hne : l.prefix_ ≠ [] := by
        intro hemp; rw [hemp] at h0; simp at h0
      rw [l.toRun_prefix h0, l.toRun_cycle (by omega)]
      have hzero : (i + 1 - l.prefix_.length) % l.cycle.length = 0 := by
        have : i + 1 - l.prefix_.length = 0 := by omega
        simp [this]
      simp only [hzero]
      simpa [hiEq] using hv.join_step hne
    · have hge : l.prefix_.length ≤ i := by omega
      rw [l.toRun_cycle hge, l.toRun_cycle (by omega)]
      let k := (i - l.prefix_.length) % l.cycle.length
      have hkLt : k < l.cycle.length := Nat.mod_lt _ hcycPos
      have hsub : i + 1 - l.prefix_.length = (i - l.prefix_.length) + 1 := by omega
      by_cases hk1 : k + 1 < l.cycle.length
      · have hmod : (i + 1 - l.prefix_.length) % l.cycle.length = k + 1 := by
          rw [hsub, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < l.cycle.length)]
          exact Nat.mod_eq_of_lt hk1
        simp only [hmod]
        exact hv.cycle_steps k hkLt hk1
      · have hkLast : k = l.cycle.length - 1 := by omega
        have hmod : (i + 1 - l.prefix_.length) % l.cycle.length = 0 := by
          rw [hsub, Nat.add_mod]
          by_cases hc1 : l.cycle.length = 1
          · rw [hc1]; exact Nat.mod_one _
          · have h1 : 1 % l.cycle.length = 1 := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have hsum : (i - l.prefix_.length) % l.cycle.length + 1 = l.cycle.length := by
              change k + 1 = l.cycle.length; omega
            rw [hsum, Nat.mod_self]
        simp only [hmod]
        have hidx : (i - l.prefix_.length) % l.cycle.length = l.cycle.length - 1 := hkLast
        simpa [hidx] using hv.loop_step

/-! ### Temporal Logic Predicates on Infinite Runs -/

/-- `[]P`: `P` holds at every step of the run. -/
def Always {S : Type _} (P : S → Bool) (run : InfiniteRun S) : Prop :=
  ∀ i : Nat, P (run i) = true

/-- `<>P`: `P` holds at some step of the run. -/
def Eventually {S : Type _} (P : S → Bool) (run : InfiniteRun S) : Prop :=
  ∃ i : Nat, P (run i) = true

/-- `[]<>P`: `P` holds infinitely often along the run. -/
def AlwaysEventually {S : Type _} (P : S → Bool) (run : InfiniteRun S) : Prop :=
  ∀ i : Nat, ∃ j : Nat, i ≤ j ∧ P (run j) = true

/-- `<>[]P`: `P` eventually holds forever along the run. -/
def EventuallyAlways {S : Type _} (P : S → Bool) (run : InfiniteRun S) : Prop :=
  ∃ i : Nat, ∀ j : Nat, i ≤ j → P (run j) = true

/-- `P ~> Q` (`[](P => <>Q)`): whenever `P` holds, `Q` holds at that step or later. -/
def LeadsTo {S : Type _} (P Q : S → Bool) (run : InfiniteRun S) : Prop :=
  ∀ i : Nat, P (run i) = true → ∃ j : Nat, i ≤ j ∧ Q (run j) = true

/-! ### Lasso Counterexample Refutation Theorems -/

/-- If `P` is false on every state of `prefix_` and `cycle`, the lasso refutes `<>P`. -/
theorem lasso_refutes_eventually {S : Type _} (l : Lasso S) (P : S → Bool)
    (hPref : ∀ s ∈ l.prefix_, P s = false)
    (hCyc : ∀ s ∈ l.cycle, P s = false) :
    ¬ Eventually P l.toRun := by
  intro ⟨i, hi⟩
  cases l.toRun_mem i with
  | inl hp => rw [hPref _ hp] at hi; cases hi
  | inr hc => rw [hCyc _ hc] at hi; cases hi

/-- If `P` is false on every state of `cycle`, the lasso refutes `[]<>P`. -/
theorem lasso_refutes_always_eventually {S : Type _} (l : Lasso S) (P : S → Bool)
    (hCyc : ∀ s ∈ l.cycle, P s = false) :
    ¬ AlwaysEventually P l.toRun := by
  intro hAE
  rcases hAE l.prefix_.length with ⟨j, hge, hj⟩
  have hmem := l.toRun_mem_cycle hge
  rw [hCyc _ hmem] at hj
  cases hj

/-- If some state in `cycle` falsifies `P`, the lasso refutes `<>[]P`. -/
theorem lasso_refutes_eventually_always {S : Type _} (l : Lasso S) (P : S → Bool)
    (hCyc : ∃ s ∈ l.cycle, P s = false) :
    ¬ EventuallyAlways P l.toRun := by
  rcases hCyc with ⟨s, hsMem, hsFalse⟩
  rcases List.getElem_of_mem hsMem with ⟨k, hkLt, hkEq⟩
  intro ⟨i, hi⟩
  have hcycPos : 0 < l.cycle.length := list_length_pos l.cycle_ne
  let j : Nat := l.prefix_.length + (i + 1) * l.cycle.length + k
  have hjGe : i ≤ j := by
    have : i + 1 ≤ (i + 1) * l.cycle.length := Nat.le_mul_of_pos_right (i + 1) hcycPos
    omega
  have hjPref : l.prefix_.length ≤ j := by omega
  have hjTrue : P (l.toRun j) = true := hi j hjGe
  rw [l.toRun_cycle hjPref] at hjTrue
  have hmod : (j - l.prefix_.length) % l.cycle.length = k := by
    have hsub : j - l.prefix_.length = k + l.cycle.length * (i + 1) := by
      have hcomm : (i + 1) * l.cycle.length = l.cycle.length * (i + 1) := Nat.mul_comm _ _
      dsimp only [j]; omega
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hkLt]
  simp only [hmod, hkEq, hsFalse] at hjTrue
  cases hjTrue

/-- General `P ~> Q` refutation: if `P` holds at step `idx` of the lasso run and `Q`
    is false at every prefix step from `idx` onward and on every state of `cycle`,
    then the lasso refutes `P ~> Q`. -/
theorem lasso_refutes_leads_to {S : Type _} (l : Lasso S) (P Q : S → Bool)
    (idx : Nat)
    (hP : P (l.toRun idx) = true)
    (hQPref : ∀ j : Nat, idx ≤ j → (hj : j < l.prefix_.length) → Q l.prefix_[j] = false)
    (hQCyc : ∀ s ∈ l.cycle, Q s = false) :
    ¬ LeadsTo P Q l.toRun := by
  intro hLT
  rcases hLT idx hP with ⟨j, hge, hjTrue⟩
  by_cases hjPref : j < l.prefix_.length
  · rw [l.toRun_prefix hjPref, hQPref j hge hjPref] at hjTrue
    cases hjTrue
  · have hgePref : l.prefix_.length ≤ j := by omega
    have hmem := l.toRun_mem_cycle hgePref
    rw [hQCyc _ hmem] at hjTrue
    cases hjTrue

/-- Specialized `P ~> Q` refutation when `P` triggers inside `cycle` and `Q` never holds in `cycle`. -/
theorem lasso_refutes_leads_to_cycle {S : Type _} (l : Lasso S) (P Q : S → Bool)
    (hPCyc : ∃ s ∈ l.cycle, P s = true)
    (hQCyc : ∀ s ∈ l.cycle, Q s = false) :
    ¬ LeadsTo P Q l.toRun := by
  rcases hPCyc with ⟨s, hsMem, hsTrue⟩
  rcases List.getElem_of_mem hsMem with ⟨k, hkLt, hkEq⟩
  let idx : Nat := l.prefix_.length + k
  have hP : P (l.toRun idx) = true := by
    rw [l.toRun_cycle (by omega)]
    have hmod : (idx - l.prefix_.length) % l.cycle.length = k := by
      have : idx - l.prefix_.length = k := by omega
      rw [this, Nat.mod_eq_of_lt hkLt]
    simp only [hmod, hkEq, hsTrue]
  exact lasso_refutes_leads_to l P Q idx hP (fun j hge hj => by omega) hQCyc

/-- Specialized `P ~> Q` refutation when `P` triggers at a prefix index `i` and `Q`
    fails at all subsequent prefix states and on the entire cycle. -/
theorem lasso_refutes_leads_to_prefix {S : Type _} (l : Lasso S) (P Q : S → Bool)
    (i : Nat) (hi : i < l.prefix_.length)
    (hP : P l.prefix_[i] = true)
    (hQPref : ∀ j : Nat, i ≤ j → (hj : j < l.prefix_.length) → Q l.prefix_[j] = false)
    (hQCyc : ∀ s ∈ l.cycle, Q s = false) :
    ¬ LeadsTo P Q l.toRun := by
  have hPi : P (l.toRun i) = true := by rw [l.toRun_prefix hi]; exact hP
  exact lasso_refutes_leads_to l P Q i hPi hQPref hQCyc

end Tla.Proofs
