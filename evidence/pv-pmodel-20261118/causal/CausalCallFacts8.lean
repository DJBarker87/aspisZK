import CausalCall7

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Fixed capacity includes every retry candidate; slices 7/8 add zero reads. -/
def N_attempt : Nat := N6
def N_call : Nat := 8 * N_attempt

theorem call_capacity_numbers : N_attempt = 3553382 ∧ N_call = 28427056 := by
  have h := N6_value
  constructor
  · exact h
  · change 8*N6 = 28427056
    rw [h]

/-- Reserved slot names versus packed chronological trace indices. -/
def attemptBlock8 (k : Nat) : Nat × Nat := (k*N_attempt,(k+1)*N_attempt)
def callSlotClasses8 (k P : Nat) : List (String × Nat × Nat) :=
  (slotClasses6 P).map fun r => (r.1,k*N_attempt+r.2.1,k*N_attempt+r.2.2)
def traceOffset8 (attempts : List AttemptReceipt7) (k : Nat) : Nat :=
  ((attempts.take k).map (fun a => a.reads.length)).sum

theorem attemptBlocks8_disjoint (i j : Nat) (h : i < j) :
    (attemptBlock8 i).2 ≤ (attemptBlock8 j).1 := by
  exact Nat.mul_le_mul_right N_attempt h

theorem closedAttempt7_slots {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (k : Nat) (store : Store) : (closedAttempt7 H s k store).1.length ≤ N_attempt := by
  rw [← runAttempt7_eval]
  exact attemptCode_slots ..

theorem closedCall7_slots {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel k : Nat) (store : Store) :
    (closedCall7 H s fuel k store).1.length ≤ fuel*N_attempt := by
  induction fuel generalizing k store with
  | zero => simp [closedCall7]
  | succ n ih =>
      have ha := closedAttempt7_slots H s k store
      have ht := ih (k+1) (closedAttempt7 H s k store).2.store
      simp only [closedCall7]
      split
      · simp only [List.length_append]
        calc
          _ ≤ N_attempt + n*N_attempt := Nat.add_le_add ha ht
          _ = (n+1)*N_attempt := by simp [Nat.add_mul,Nat.add_comm]
      · calc
          _ ≤ N_attempt := ha
          _ ≤ (n+1)*N_attempt := by simp [Nat.add_mul]

theorem honestCall_slots {C D : Type} (H : Hash) (s : CallInputs7 C D) (store : Store) :
    (eval H (honestCall s store)).1.length ≤ N_call := by
  rw [honestCall,callCode_eval]
  exact closedCall7_slots H s 8 0 store

theorem honestCallGuarded_slots {C D : Type} (H : Hash) (s : CallInputs7 C D) (store : Store) :
    (eval H (honestCallGuarded s store)).1.length ≤ N_call := by
  unfold honestCallGuarded
  split
  · exact honestCall_slots ..
  · simp [eval]

theorem closedCall7_attempt_count {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel k : Nat) (store : Store) :
    (closedCall7 H s fuel k store).2.attempts.length ≤ fuel := by
  induction fuel generalizing k store with
  | zero => simp [closedCall7]
  | succ n ih =>
      simp only [closedCall7]
      split
      · simpa [prependAttempt7] using Nat.succ_le_succ (ih (k+1) _)
      · simp [terminalCall7]

/-- Repeated addresses are allowed; each occurrence records its actual answer. -/
theorem eval_answers8 {O : Type} (H : Hash) (p : Program Bytes State O) :
    ∀ av ∈ (eval H p).1, av.2 = H av.1 := by
  induction p with
  | done o => simp [eval]
  | ask a k ih =>
      intro av hav
      simp only [eval,List.mem_cons] at hav
      rcases hav with rfl | hav
      · rfl
      · exact ih (H a) av hav

theorem eval_agree8 {O : Type} (H K : Hash) (p : Program Bytes State O)
    (agree : ∀ av ∈ (eval H p).1, K av.1 = H av.1) : eval K p = eval H p := by
  induction p with
  | done o => rfl
  | ask a k ih =>
      have ha : K a = H a := agree (a,H a) (by simp [eval])
      have ht := ih (H a) (fun av hav => agree av (by simp [eval,hav]))
      simp [eval,ha,ht]

theorem received_answer8 {O : Type} (H : Hash) (p : Program Bytes State O)
    (av : Bytes × State) (h : av ∈ (eval H p).1) :
    received (eval H p).1 av.1 = av.2 := by
  rw [eval_answers8 H p av h]
  apply find_answer H
  · intro q hq
    exact eval_answers8 H p q (List.mem_reverse.mp hq)
  · exact ⟨av.2,List.mem_reverse.mpr h⟩

/-- An evaluator on the finite received map introduces no unreceived answer.
This is valid without distinct addresses or collision-freedom assumptions. -/
theorem received_replay8 {O : Type} (H : Hash) (p : Program Bytes State O) :
    eval (received (eval H p).1) p = eval H p := by
  apply eval_agree8
  intro av hav
  rw [received_answer8 H p av hav,eval_answers8 H p av hav]

theorem attemptData7_coins (data : Nat → AttemptData) (k : Nat) (store : Store) :
    (attemptData7 data k store).coins = (data k).coins ∧
    (attemptData7 data k store).store = store := ⟨rfl,rfl⟩

/-- The external result carries k separately; Publication itself has no attempt index. -/
theorem closedCall7_publication {C D : Type} (H : Hash) (s : CallInputs7 C D)
    (fuel k : Nat) (store : Store) (j : Nat) (p : Publication)
    (hp : (closedCall7 H s fuel k store).2.outcome = .published j p) :
    ∃ before rs r, (closedCall7 H s fuel k store).2.attempts =
      before ++ [AttemptReceipt7.mk j rs r] ∧ r.outcome = .published p ∧ k ≤ j ∧ j < k+fuel := by
  induction fuel generalizing k store with
  | zero => simp [closedCall7] at hp
  | succ n ih =>
      simp only [closedCall7] at hp ⊢
      generalize hr : closedAttempt7 H s k store = r at hp ⊢
      cases ho : r.2.outcome <;> simp only [ho] at hp ⊢
      · obtain ⟨before,rs,last,he,hl,hlo,hhi⟩ := ih (k+1) r.2.store hp
        refine ⟨⟨k,r.1,r.2⟩::before,rs,last,?_,hl,by omega,by omega⟩
        simp [prependAttempt7,he]
      · simp [terminalCall7,ho] at hp
      · simp [terminalCall7,ho] at hp
      · simp only [terminalCall7,ho,CallOutcome7.published.injEq] at hp
        obtain ⟨rfl,rfl⟩ := hp
        exact ⟨[],_,_,rfl,ho,Nat.le_refl _,by omega⟩

#print axioms call_capacity_numbers
#print axioms honestCall_slots
#print axioms honestCallGuarded_slots
#print axioms closedCall7_attempt_count
#print axioms received_replay8
#print axioms closedCall7_publication
end PVSim.Causal
end
