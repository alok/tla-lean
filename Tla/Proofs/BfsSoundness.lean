/-
  Tla/Proofs/BfsSoundness.lean
  Foundational soundness & completeness proofs for finite-state BFS model checking,
  invariant parent-skip optimization (via `BitSet64`), and Veil's 63-bit unboxed
  tagged-scalar fingerprint bound. Zero `sorry`, zero custom axioms.
-/

import Tla.Proofs.Bitmask

namespace Tla.Proofs

/-- Abstract finite-branching labeled transition system with states `S` and action labels `A`. -/
structure TS (S : Type _) (A : Type _) where
  init : List S
  next : S → List (A × S)

/-- Inductive reachability from initial states of `ts`. -/
inductive Reachable {S A : Type _} (ts : TS S A) : S → Prop where
  | init {s : S} : s ∈ ts.init → Reachable ts s
  | step {s s' : S} {a : A} : Reachable ts s → (a, s') ∈ ts.next s → Reachable ts s'

/-- Inductive valid action-labeled execution trace from `s0` to `sEnd`. -/
inductive ValidTrace {S A : Type _} (ts : TS S A) : S → List (A × S) → S → Prop where
  | nil (s : S) : ValidTrace ts s [] s
  | cons {s0 s1 s2 : S} {a : A} {rest : List (A × S)} :
      (a, s1) ∈ ts.next s0 → ValidTrace ts s1 rest s2 →
      ValidTrace ts s0 ((a, s1) :: rest) s2

theorem ValidTrace.append {S A : Type _} {ts : TS S A}
    {s0 s1 s2 : S} {t1 t2 : List (A × S)}
    (h1 : ValidTrace ts s0 t1 s1) (h2 : ValidTrace ts s1 t2 s2) :
    ValidTrace ts s0 (t1 ++ t2) s2 := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hstep _ ih => exact ValidTrace.cons hstep (ih h2)

theorem ValidTrace.snoc {S A : Type _} {ts : TS S A}
    {s0 s1 s2 : S} {trace : List (A × S)} {a : A}
    (ht : ValidTrace ts s0 trace s1) (hstep : (a, s2) ∈ ts.next s1) :
    ValidTrace ts s0 (trace ++ [(a, s2)]) s2 :=
  ht.append (ValidTrace.cons hstep (ValidTrace.nil s2))

/-- Any state reached by a `ValidTrace` starting from an initial state is `Reachable`. -/
theorem validTrace_reachable {S A : Type _} {ts : TS S A}
    {s0 sEnd : S} {trace : List (A × S)}
    (hInit : s0 ∈ ts.init) (hTrace : ValidTrace ts s0 trace sEnd) :
    Reachable ts sEnd := by
  have go : ∀ {s1 s2 : S} {t : List (A × S)},
      Reachable ts s1 → ValidTrace ts s1 t s2 → Reachable ts s2 := by
    intro s1 s2 t hr ht
    induction ht with
    | nil _ => exact hr
    | cons hstep _ ih => exact ih (Reachable.step hr hstep)
  exact go (Reachable.init hInit) hTrace

/-! ### Computable BFS Model Checker Specification -/

/-- Queue entry carrying the initial state, action-labeled trace, and current state. -/
structure BfsEntry (S A : Type _) where
  s0 : S
  trace : List (A × S)
  state : S

/-- Outcome of running the reference BFS model checker. -/
inductive BfsResult (S A : Type _) where
  | safe (visited : List S)
  | invViolation (s0 : S) (trace : List (A × S)) (bad : S)
  | deadlock (s0 : S) (trace : List (A × S)) (bad : S)
  | fuelExhausted (visited : List S)

/-- Enqueue all unseen successors of `entry`, updating `visited` and `queue`. -/
def enqueueSuccs {S A : Type _} [DecidableEq S]
    (entry : BfsEntry S A) (succs : List (A × S))
    (visited : List S) (queue : List (BfsEntry S A)) :
    List S × List (BfsEntry S A) :=
  match succs with
  | [] => (visited, queue)
  | (a, s') :: rest =>
    if s' ∈ visited then
      enqueueSuccs entry rest visited queue
    else
      enqueueSuccs entry rest (s' :: visited)
        (queue ++ [⟨entry.s0, entry.trace ++ [(a, s')], s'⟩])

/-- Fuel-bounded computable BFS exploration loop. -/
def bfsLoop {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) :
    Nat → List S → List (BfsEntry S A) → BfsResult S A
  | _, visited, [] => .safe visited
  | 0, visited, _ :: _ => .fuelExhausted visited
  | fuel + 1, visited, entry :: rest =>
    if inv entry.state = false then
      .invViolation entry.s0 entry.trace entry.state
    else
      let succs := ts.next entry.state
      if checkDeadlock && succs.isEmpty then
        .deadlock entry.s0 entry.trace entry.state
      else
        let (visited', queue') := enqueueSuccs entry succs visited rest
        bfsLoop ts inv checkDeadlock fuel visited' queue'

/-- Seed the initial BFS queue and visited set from `ts.init`. -/
def initSeed {S A : Type _} [DecidableEq S] :
    List S → List S → List (BfsEntry S A) → List S × List (BfsEntry S A)
  | [], visited, queue => (visited, queue)
  | s :: rest, visited, queue =>
    if s ∈ visited then
      initSeed rest visited queue
    else
      initSeed rest (s :: visited) (queue ++ [⟨s, [], s⟩])

/-- Reference computable BFS model checker. -/
def bfsCheck {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat) :
    BfsResult S A :=
  let (visited0, queue0) := initSeed ts.init [] []
  bfsLoop ts inv checkDeadlock fuel visited0 queue0

/-! ### Tri-Color BFS Invariants & Soundness/Completeness Proofs -/

/-- The core tri-color BFS invariant:
    1. Every visited state is `Reachable`.
    2. Every queued entry carries a valid trace from `ts.init` ending at a visited state.
    3. Every visited state is either still queued (gray) or already expanded (black:
       satisfies `inv` and has all its `ts.next` successors in `visited`). -/
structure BfsInv {S A : Type _} (ts : TS S A) (inv : S → Bool)
    (visited : List S) (queue : List (BfsEntry S A)) : Prop where
  visited_reachable : ∀ s ∈ visited, Reachable ts s
  queue_valid : ∀ e ∈ queue,
    e.s0 ∈ ts.init ∧ ValidTrace ts e.s0 e.trace e.state ∧ e.state ∈ visited
  tricolor : ∀ s ∈ visited,
    (∃ e ∈ queue, e.state = s) ∨
    (inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ visited)

private theorem initSeed_inv {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (xs : List S)
    (hxs : ∀ s ∈ xs, s ∈ ts.init)
    (visited : List S) (queue : List (BfsEntry S A))
    (hInv : BfsInv ts inv visited queue) :
    let res := initSeed xs visited queue
    BfsInv ts inv res.1 res.2 ∧
    (∀ s ∈ visited, s ∈ res.1) ∧
    (∀ s ∈ xs, s ∈ res.1) := by
  induction xs generalizing visited queue with
  | nil =>
    exact ⟨hInv, fun _ h => h, fun _ h => by cases h⟩
  | cons x rest ih =>
    have hxInit : x ∈ ts.init := hxs x (List.mem_cons_self ..)
    have hrestInit : ∀ s ∈ rest, s ∈ ts.init :=
      fun s hs => hxs s (List.mem_cons_of_mem x hs)
    unfold initSeed
    by_cases hmem : x ∈ visited
    · simp only [hmem, ite_true]
      have ⟨hInv', hSub, hRest⟩ := ih hrestInit visited queue hInv
      refine ⟨hInv', hSub, fun s hs => ?_⟩
      cases List.mem_cons.1 hs with
      | inl hEq => subst hEq; exact hSub s hmem
      | inr hIn => exact hRest s hIn
    · simp only [hmem, ite_false]
      have hInv1 : BfsInv ts inv (x :: visited) (queue ++ [⟨x, [], x⟩]) := {
        visited_reachable := fun s hs => by
          cases List.mem_cons.1 hs with
          | inl hEq => subst hEq; exact Reachable.init hxInit
          | inr hIn => exact hInv.visited_reachable s hIn
        queue_valid := fun e he => by
          cases List.mem_append.1 he with
          | inl hq =>
            have ⟨h0, ht, hv⟩ := hInv.queue_valid e hq
            exact ⟨h0, ht, List.mem_cons_of_mem x hv⟩
          | inr h1 =>
            have hEq : e = ⟨x, [], x⟩ := by simpa using h1
            subst hEq
            exact ⟨hxInit, ValidTrace.nil x, List.mem_cons_self ..⟩
        tricolor := fun s hs => by
          cases List.mem_cons.1 hs with
          | inl hEq =>
            subst hEq
            exact Or.inl ⟨⟨s, [], s⟩, by simp, rfl⟩
          | inr hIn =>
            cases hInv.tricolor s hIn with
            | inl hq =>
              rcases hq with ⟨e, he, hes⟩
              exact Or.inl ⟨e, List.mem_append_left _ he, hes⟩
            | inr hblk =>
              exact Or.inr ⟨hblk.1, fun a s' hstep =>
                List.mem_cons_of_mem x (hblk.2 a s' hstep)⟩
      }
      have ⟨hInv', hSub, hRest⟩ := ih hrestInit _ _ hInv1
      refine ⟨hInv', fun s hs => hSub s (List.mem_cons_of_mem x hs), fun s hs => ?_⟩
      cases List.mem_cons.1 hs with
      | inl hEq => subst hEq; exact hSub s (List.mem_cons_self ..)
      | inr hIn => exact hRest s hIn

private theorem enqueueSuccs_inv {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool)
    (entry : BfsEntry S A)
    (hEntryInit : entry.s0 ∈ ts.init)
    (hEntryTrace : ValidTrace ts entry.s0 entry.trace entry.state)
    (succs : List (A × S))
    (hSuccs : ∀ p ∈ succs, p ∈ ts.next entry.state)
    (visited : List S) (queue : List (BfsEntry S A))
    (hVisReach : ∀ s ∈ visited, Reachable ts s)
    (hQValid : ∀ e ∈ queue, e.s0 ∈ ts.init ∧ ValidTrace ts e.s0 e.trace e.state ∧ e.state ∈ visited)
    (hTri : ∀ s ∈ visited,
      s = entry.state ∨
      (∃ e ∈ queue, e.state = s) ∨
      (inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ visited)) :
    let res := enqueueSuccs entry succs visited queue
    (∀ s ∈ res.1, Reachable ts s) ∧
    (∀ e ∈ res.2, e.s0 ∈ ts.init ∧ ValidTrace ts e.s0 e.trace e.state ∧ e.state ∈ res.1) ∧
    (∀ s ∈ res.1,
      s = entry.state ∨
      (∃ e ∈ res.2, e.state = s) ∨
      (inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ res.1)) ∧
    (∀ s ∈ visited, s ∈ res.1) ∧
    (∀ p ∈ succs, p.2 ∈ res.1) := by
  induction succs generalizing visited queue with
  | nil =>
    exact ⟨hVisReach, hQValid, hTri, fun _ h => h, fun _ h => by cases h⟩
  | cons p rest ih =>
    rcases p with ⟨a, s'⟩
    have hpNext : (a, s') ∈ ts.next entry.state := hSuccs (a, s') (List.mem_cons_self ..)
    have hrestNext : ∀ q ∈ rest, q ∈ ts.next entry.state :=
      fun q hq => hSuccs q (List.mem_cons_of_mem (a, s') hq)
    unfold enqueueSuccs
    by_cases hmem : s' ∈ visited
    · simp only [hmem, ite_true]
      have ⟨hR, hQ, hT, hSub, hRest⟩ := ih hrestNext visited queue hVisReach hQValid hTri
      refine ⟨hR, hQ, hT, hSub, fun q hq => ?_⟩
      cases List.mem_cons.1 hq with
      | inl hEq => subst hEq; exact hSub s' hmem
      | inr hIn => exact hRest q hIn
    · simp only [hmem, ite_false]
      have hTrace' : ValidTrace ts entry.s0 (entry.trace ++ [(a, s')]) s' :=
        hEntryTrace.snoc hpNext
      have hReach' : Reachable ts s' := validTrace_reachable hEntryInit hTrace'
      let newEntry : BfsEntry S A := ⟨entry.s0, entry.trace ++ [(a, s')], s'⟩
      have hVisReach1 : ∀ s ∈ (s' :: visited), Reachable ts s := by
        intro s hs
        cases List.mem_cons.1 hs with
        | inl hEq => subst hEq; exact hReach'
        | inr hIn => exact hVisReach s hIn
      have hQValid1 : ∀ e ∈ (queue ++ [newEntry]),
          e.s0 ∈ ts.init ∧ ValidTrace ts e.s0 e.trace e.state ∧ e.state ∈ (s' :: visited) := by
        intro e he
        cases List.mem_append.1 he with
        | inl hq =>
          have ⟨h0, ht, hv⟩ := hQValid e hq
          exact ⟨h0, ht, List.mem_cons_of_mem s' hv⟩
        | inr h1 =>
          have hEq : e = newEntry := by simpa using h1
          subst hEq
          exact ⟨hEntryInit, hTrace', List.mem_cons_self ..⟩
      have hTri1 : ∀ s ∈ (s' :: visited),
          s = entry.state ∨
          (∃ e ∈ (queue ++ [newEntry]), e.state = s) ∨
          (inv s = true ∧ ∀ a' s'', (a', s'') ∈ ts.next s → s'' ∈ (s' :: visited)) := by
        intro s hs
        cases List.mem_cons.1 hs with
        | inl hEq =>
          subst hEq
          exact Or.inr (Or.inl ⟨newEntry, by simp, rfl⟩)
        | inr hIn =>
          rcases hTri s hIn with hEntry | hQ | hBlk
          · exact Or.inl hEntry
          · rcases hQ with ⟨e, he, hes⟩
            exact Or.inr (Or.inl ⟨e, List.mem_append_left _ he, hes⟩)
          · exact Or.inr (Or.inr ⟨hBlk.1, fun a' s'' hst =>
              List.mem_cons_of_mem s' (hBlk.2 a' s'' hst)⟩)
      have ⟨hR, hQ, hT, hSub, hRest⟩ :=
        ih hrestNext (s' :: visited) (queue ++ [newEntry]) hVisReach1 hQValid1 hTri1
      refine ⟨hR, hQ, hT, fun s hs => hSub s (List.mem_cons_of_mem s' hs), fun q hq => ?_⟩
      cases List.mem_cons.1 hq with
      | inl hEq => subst hEq; exact hSub s' (List.mem_cons_self ..)
      | inr hIn => exact hRest q hIn

/-- Master invariant theorem for `bfsLoop`. -/
private theorem bfsLoop_sound {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool)
    (fuel : Nat) (visited : List S) (queue : List (BfsEntry S A))
    (hInv : BfsInv ts inv visited queue)
    (hInitCov : ∀ s ∈ ts.init, s ∈ visited) :
    match bfsLoop ts inv checkDeadlock fuel visited queue with
    | .safe vis =>
        (∀ s ∈ vis, Reachable ts s) ∧
        (∀ s ∈ ts.init, s ∈ vis) ∧
        (∀ s ∈ vis, inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ vis)
    | .invViolation s0 trace bad =>
        s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ inv bad = false
    | .deadlock s0 trace bad =>
        s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ ts.next bad = []
    | .fuelExhausted vis =>
        ∀ s ∈ vis, Reachable ts s := by
  induction fuel generalizing visited queue with
  | zero =>
    cases queue with
    | nil =>
      refine ⟨hInv.visited_reachable, hInitCov, fun s hs => ?_⟩
      cases hInv.tricolor s hs with
      | inl hq => rcases hq with ⟨_, he, _⟩; cases he
      | inr hblk => exact hblk
    | cons _ _ =>
      exact hInv.visited_reachable
  | succ f ih =>
    cases queue with
    | nil =>
      refine ⟨hInv.visited_reachable, hInitCov, fun s hs => ?_⟩
      cases hInv.tricolor s hs with
      | inl hq => rcases hq with ⟨_, he, _⟩; cases he
      | inr hblk => exact hblk
    | cons entry rest =>
      have ⟨hEInit, hETrace, _⟩ := hInv.queue_valid entry (List.mem_cons_self ..)
      unfold bfsLoop
      cases hinv : inv entry.state with
      | false =>
        simp only [ite_true]
        exact ⟨hEInit, hETrace, hinv⟩
      | true =>
        simp only [Bool.true_eq_false, ite_false]
        by_cases hdl : (checkDeadlock && (ts.next entry.state).isEmpty) = true
        · simp only [hdl, ite_true]
          have hempty : (ts.next entry.state).isEmpty = true := (Bool.and_eq_true_iff.mp hdl).2
          exact ⟨hEInit, hETrace, List.isEmpty_iff.1 hempty⟩
        · simp only [hdl]
          have hQRest : ∀ e ∈ rest,
              e.s0 ∈ ts.init ∧ ValidTrace ts e.s0 e.trace e.state ∧ e.state ∈ visited :=
            fun e he => hInv.queue_valid e (List.mem_cons_of_mem entry he)
          have hTriPre : ∀ s ∈ visited,
              s = entry.state ∨
              (∃ e ∈ rest, e.state = s) ∨
              (inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ visited) := by
            intro s hs
            cases hInv.tricolor s hs with
            | inl hq =>
              rcases hq with ⟨e, he, hes⟩
              cases List.mem_cons.1 he with
              | inl hEq => subst hEq; exact Or.inl hes.symm
              | inr hIn => exact Or.inr (Or.inl ⟨e, hIn, hes⟩)
            | inr hblk => exact Or.inr (Or.inr hblk)
          have ⟨hR', hQ', hT', hSub', hSuccCov⟩ :=
            enqueueSuccs_inv ts inv entry hEInit hETrace (ts.next entry.state)
              (fun _ h => h) visited rest hInv.visited_reachable hQRest hTriPre
          have hInv' : BfsInv ts inv
              (enqueueSuccs entry (ts.next entry.state) visited rest).1
              (enqueueSuccs entry (ts.next entry.state) visited rest).2 := {
            visited_reachable := hR'
            queue_valid := hQ'
            tricolor := fun s hs => by
              rcases hT' s hs with hEq | hQ | hBlk
              · subst hEq
                exact Or.inr ⟨hinv, fun a s' hstep => hSuccCov (a, s') hstep⟩
              · exact Or.inl hQ
              · exact Or.inr hBlk
          }
          exact ih _ _ hInv' (fun s hs => hSub' s (hInitCov s hs))

private theorem bfsCheck_master {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat) :
    match bfsCheck ts inv checkDeadlock fuel with
    | .safe vis =>
        (∀ s ∈ vis, Reachable ts s) ∧
        (∀ s ∈ ts.init, s ∈ vis) ∧
        (∀ s ∈ vis, inv s = true ∧ ∀ a s', (a, s') ∈ ts.next s → s' ∈ vis)
    | .invViolation s0 trace bad =>
        s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ inv bad = false
    | .deadlock s0 trace bad =>
        s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ ts.next bad = []
    | .fuelExhausted vis =>
        ∀ s ∈ vis, Reachable ts s := by
  unfold bfsCheck
  have hEmpty : BfsInv ts inv [] [] := {
    visited_reachable := fun _ h => by cases h
    queue_valid := fun _ h => by cases h
    tricolor := fun _ h => by cases h
  }
  have ⟨hInv0, _, hInitCov⟩ := initSeed_inv ts inv ts.init (fun _ h => h) [] [] hEmpty
  exact bfsLoop_sound ts inv checkDeadlock fuel _ _ hInv0 hInitCov

/-- Every state recorded in `visited` when `bfsCheck` returns `.safe` or `.fuelExhausted`
    is mathematically `Reachable`. -/
theorem bfs_visited_reachable {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat)
    (visited : List S)
    (hRes : bfsCheck ts inv checkDeadlock fuel = .safe visited ∨
            bfsCheck ts inv checkDeadlock fuel = .fuelExhausted visited) :
    ∀ s ∈ visited, Reachable ts s := by
  have hm := bfsCheck_master ts inv checkDeadlock fuel
  cases hRes with
  | inl h => rw [h] at hm; exact hm.1
  | inr h => rw [h] at hm; exact hm

/-- Counterexample soundness for invariant violations reported by `bfsCheck`. -/
theorem bfs_counterexample_sound_inv {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat)
    (s0 : S) (trace : List (A × S)) (bad : S)
    (hRes : bfsCheck ts inv checkDeadlock fuel = .invViolation s0 trace bad) :
    s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ Reachable ts bad ∧ inv bad = false := by
  have hm := bfsCheck_master ts inv checkDeadlock fuel
  rw [hRes] at hm
  exact ⟨hm.1, hm.2.1, validTrace_reachable hm.1 hm.2.1, hm.2.2⟩

/-- Counterexample soundness for deadlocks reported by `bfsCheck`. -/
theorem bfs_counterexample_sound_deadlock {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat)
    (s0 : S) (trace : List (A × S)) (bad : S)
    (hRes : bfsCheck ts inv checkDeadlock fuel = .deadlock s0 trace bad) :
    s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ Reachable ts bad ∧ ts.next bad = [] := by
  have hm := bfsCheck_master ts inv checkDeadlock fuel
  rw [hRes] at hm
  exact ⟨hm.1, hm.2.1, validTrace_reachable hm.1 hm.2.1, hm.2.2⟩

/-- Unified counterexample soundness: any violation (invariant or deadlock) returned
    by `bfsCheck` yields a valid execution trace from `ts.init` to a violating state. -/
theorem bfs_counterexample_sound {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat) :
    (∀ s0 trace bad,
      bfsCheck ts inv checkDeadlock fuel = .invViolation s0 trace bad →
      s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ inv bad = false) ∧
    (∀ s0 trace bad,
      bfsCheck ts inv checkDeadlock fuel = .deadlock s0 trace bad →
      s0 ∈ ts.init ∧ ValidTrace ts s0 trace bad ∧ ts.next bad = []) :=
  ⟨fun s0 trace bad h =>
      let ⟨h1, h2, _, h4⟩ := bfs_counterexample_sound_inv ts inv checkDeadlock fuel s0 trace bad h
      ⟨h1, h2, h4⟩,
   fun s0 trace bad h =>
      let ⟨h1, h2, _, h4⟩ := bfs_counterexample_sound_deadlock ts inv checkDeadlock fuel s0 trace bad h
      ⟨h1, h2, h4⟩⟩

/-- Completeness / safety verification: whenever exact `bfsCheck` terminates with
    `.safe visited`, EVERY `Reachable` state of `ts` satisfies `inv`. -/
theorem bfs_complete_safe {S A : Type _} [DecidableEq S]
    (ts : TS S A) (inv : S → Bool) (checkDeadlock : Bool) (fuel : Nat)
    (visited : List S)
    (hSafe : bfsCheck ts inv checkDeadlock fuel = .safe visited) :
    ∀ s : S, Reachable ts s → inv s = true := by
  have hm := bfsCheck_master ts inv checkDeadlock fuel
  rw [hSafe] at hm
  rcases hm with ⟨_, hInitCov, hClosed⟩
  have hReachMem : ∀ s, Reachable ts s → s ∈ visited := by
    intro s hr
    induction hr with
    | init hi => exact hInitCov _ hi
    | step _ hstep ih => exact (hClosed _ ih).2 _ _ hstep
  intro s hr
  exact (hClosed s (hReachMem s hr)).1

/-! ### Typed-Tier Invariant Parent-Skip Optimization Soundness -/

/-- Two 64-slot state vectors agree on every variable index present in bitmask `M`. -/
def AgreesOn {V : Type _} (M : BitSet64) (s₁ s₂ : Fin 64 → V) : Prop :=
  ∀ i : Fin 64, M.mem i = true → s₁ i = s₂ i

/-- State predicate `inv` reads only variable slots contained in bitmask `M`. -/
def DependsOnlyOn {V : Type _} (inv : (Fin 64 → V) → Bool) (M : BitSet64) : Prop :=
  ∀ s₁ s₂ : Fin 64 → V, AgreesOn M s₁ s₂ → inv s₁ = inv s₂

/-- An action modifies only variable slots contained in write bitmask `W`. -/
def ModifiesOnly {V : Type _} (W : BitSet64) (parent child : Fin 64 → V) : Prop :=
  ∀ i : Fin 64, W.mem i = false → parent i = child i

/-- **Parent-Skip Soundness Theorem**:
    If `inv` depends only on variables in `M`, `parent` and `child` agree on `M`,
    and `inv parent = true`, then `inv child = true` without re-evaluating `inv`. -/
theorem parent_skip_sound {V : Type _} {inv : (Fin 64 → V) → Bool} {M : BitSet64}
    {parent child : Fin 64 → V}
    (hDep : DependsOnlyOn inv M)
    (hAgree : AgreesOn M parent child)
    (hParent : inv parent = true) :
    inv child = true := by
  rw [← hDep parent child hAgree, hParent]

/-- Disjointness corollary directly linking `BitSet64.disjoint` to parent-skip soundness:
    when `M` (invariant read mask) and `W` (action write mask) have `(M.inter W).isEmpty = true`,
    `inv parent = true` implies `inv child = true`. -/
theorem parent_skip_disjoint_sound {V : Type _} {inv : (Fin 64 → V) → Bool}
    {M W : BitSet64} {parent child : Fin 64 → V}
    (hDep : DependsOnlyOn inv M)
    (hMod : ModifiesOnly W parent child)
    (hDisj : M.disjoint W = true)
    (hParent : inv parent = true) :
    inv child = true := by
  apply parent_skip_sound hDep _ hParent
  intro i hMi
  have hWi : W.mem i = false := by
    cases hW : W.mem i
    · rfl
    · exact absurd ⟨hMi, hW⟩ ((BitSet64.disjoint_iff M W).1 hDisj i)
  exact hMod i hWi

/-! ### Veil 63-Bit Unboxed Tagged-Scalar Fingerprint Invariant -/

/-- Masking off the sign/MSB bit of any `UInt64` produces a `Nat` strictly less than `2^63`,
    ensuring Lean 4 stores it as an unboxed tagged scalar (`lean_box`) with zero heap
    allocation inside polymorphic `Std.HashMap` / `Std.HashSet` / `Array`. -/
theorem fp63_lt_bound (h : UInt64) :
    (h &&& 0x7fffffffffffffff).toNat < 2 ^ 63 := by
  rw [← UInt64.toNat_toBitVec, UInt64.toBitVec_and, BitVec.toNat_and, UInt64.toNat_toBitVec]
  have hmask : (0x7fffffffffffffff : UInt64).toBitVec.toNat = 2 ^ 63 - 1 := by decide
  rw [hmask]
  exact Nat.and_lt_two_pow h.toNat (by omega : 2 ^ 63 - 1 < 2 ^ 63)

end Tla.Proofs
