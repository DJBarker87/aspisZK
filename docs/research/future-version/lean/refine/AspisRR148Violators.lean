import AspisRR148OffAlias
import AspisRR147Violators

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round148.Violators
open Round147 Round147.Violators
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

theorem publishing_safe (u : Nat → Round140.A) :
    ¬Round146.Alias Round140.shared Round140.H u publishing := by
  simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
    publishing,Round146.fixed,Round140.publishesLabel,Round140.shared,put]
  have h10 : (u 1).val ≠ 10 := by omega
  have h11 : (u 1).val ≠ 11 := by omega
  simp [h10,h11]

theorem publishing_offAlias : ¬AddressOnlyOffAlias (Set.univ : Set Unit) ({1} : Set Nat)
    Round140.shared Round140.H (fun _ : Unit → Round140.A => publishing) := by
  intro h
  have hr : Round141.SameRest (Set.univ : Set Unit) ({1} : Set Nat)
      (fun _ => (0:Round140.A)) (fun _ => (0:Round140.A))
      (Round140.tape 0) (Round140.tape 1) := by
    refine ⟨by simp,?_⟩
    intro j hj
    exact Round140.tapes_same_rest 0 1 j (by simpa using hj)
  have eq := (h.1 _ _ _ _ hr (publishing_safe _) (publishing_safe _)).1
  norm_num [publishing,renew_run,Round140.publishesLabel,Round139.fresh,Round140.shared,Round140.tape] at eq

theorem mode_safe (s : A) (u : Nat → A) :
    ¬Round146.Alias modeShared modeH u (modeProgram (fun _ => s)) := by
  by_cases hs : s = 0 <;>
    simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
      modeProgram,modeShared,hs,put]

theorem mode_offAlias : ¬AddressOnlyOffAlias (Set.univ : Set Unit) (∅ : Set Nat)
    modeShared modeH modeProgram := by
  intro h
  have eq := (h.1 (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    ⟨by simp,by simp⟩ (mode_safe _ _) (mode_safe _ _)).2.2.2.2
  norm_num [trace,modeProgram,modeShared,put] at eq

/-- Publication of a leaf ANSWER, followed by a parent addressed by that
answer. Distinct address tags make EVERY tape non-Alias. -/
abbrev J := Unit ⊕ A
def leafLeak (_ : Unit → A) : Round146.Code J A A :=
  .ask .renew (.inl ()) (fun a => .ask .renew (.inr a) (fun _ => .done a))
def leakShared (_ : J) : Prop := False
def leakH (_ : J) : A := 0
def leakDet (pi : Option A) (j : J) : Option A :=
  match j with | .inl _ => pi | .inr _ => none
def leakPost (pi : Option A) : Program J A A := .ask (.inr (pi.getD 0)) (fun a => .done a)
def leakWindows (j : J) : List A := match j with | .inl _ => [] | .inr a => [a]

theorem leak_run (c : Unit → A) (u : Nat → A) :
    run leakShared leakH u (leafLeak c) =
      ([(.inl (),u 0),(.inr (u 0),u 1)],some (u 0)) := by
  simp [run,Round146.direct_fresh,Round146.run,leafLeak,leakShared]

theorem leak_safe (c : Unit → A) (u : Nat → A) :
    ¬Round146.Alias leakShared leakH u (leafLeak c) := by
  simp [Round146.Alias,Round146.Core.Alias,Round146.Core.event,Round146.lower,
    leafLeak,leakShared,put]

theorem leaf_answer_offAlias : ¬AddressOnlyOffAlias (∅ : Set Unit) ({0} : Set Nat)
    leakShared leakH leafLeak := by
  let u : Nat → A := fun _ => 0
  let v : Nat → A := fun j => if j = 0 then 1 else 0
  have rest : Round141.SameRest (∅ : Set Unit) ({0} : Set Nat)
      (fun _ => (0:A)) (fun _ => 0) u v := by
    constructor
    · intros; rfl
    · intro j hj; simp only [Set.mem_singleton_iff] at hj; simp [u,v,hj]
  intro h
  have eq := (h.1 _ _ _ _ rest (leak_safe _ _) (leak_safe _ _)).1
  norm_num [leak_run,u,v] at eq

theorem leaf_answer_mass :
    mean (fun u : Fin 2 → A => let r := run leakShared leakH (Round141.extend 0 u) (leafLeak (fun _ => 0))
      if Hit leakShared leakDet leakH r (leakPost r.2) then (1:ℚ) else 0) = 1 ∧
    mean (fun u : Fin 2 → A => if Round146.Bad leakShared leakH (Round141.extend 0 u)
      (.done ()) (leafLeak (fun _ => 0)) then (1:ℚ) else 0) = 0 ∧
    (1:ℚ) > 1/7 + 0 := by
  refine ⟨?_,?_,by norm_num⟩
  · simp only [leak_run]
    simp [Hit,leakPost,Round139.touched,Round139.Hidden,leakDet,
      leakShared,Round139.freshCache,Round139.cache,put,mean_const]
  · simp only [Round146.Bad,leak_safe,false_or]
    simp [Round146.PreAny,Round146.Core.PreAny,Round146.Core.event,Round146.lower,
      leafLeak,leakShared,Round139.cache,eval,put,mean_const]

/-- Other structural premises are satisfiable for the leaf-answer leak;
the failed publication premise is essential. -/
theorem leaf_answer_other (c : Unit → A) :
    Round146.Valid (leafLeak c) (fun _ => False) ∧
    Round146.Bounded 2 (leafLeak c) ∧ Coverage leakShared leakDet (leafLeak c) leakH ∧
    (∀ u i, Round139.Hidden leakShared leakDet (run leakShared leakH u (leafLeak c)).2
      (Round139.freshCache leakShared (run leakShared leakH u (leafLeak c)).1) i →
      u 0 ∈ leakWindows i) ∧
    (∀ u, ((eval (Round139.programmed leakDet (run leakShared leakH u (leafLeak c)).2 leakH)
      (leakPost (run leakShared leakH u (leafLeak c)).2)).1.flatMap
      (fun r => leakWindows r.1)).length ≤ 1) := by
  refine ⟨by simp [Round146.Valid,Round146.lower,Round146.Core.Valid,leafLeak],
    by simp [Round146.Bounded,Round146.lower,Round146.Core.Bounded,leafLeak],?_,?_,?_⟩
  · intro u
    constructor
    · intro i a hi
      cases i with
      | inl j => cases j; simpa [leak_run,leakDet,leakShared,eq_comm] using hi
      | inr j => simp [leakDet] at hi
    · intro i; cases i <;> simp [leakDet,leak_run]
  · intro u i hi
    cases i with
    | inl j => simp [Round139.Hidden,leakDet,leak_run] at hi
    | inr a =>
      simpa [Round139.Hidden,leakShared,leakDet,leak_run,Round139.freshCache,
        Round139.cache,put,leakWindows,eq_comm] using hi
  · intro u; simp [leakPost,eval,leakWindows,leak_run]

-- The unchanged failures do not depend on an invariance premise.
#check unread_coverage
#check unread_mass
#check public_map
#check public_mass
#check publishing_mass
#check mode_mass
#print axioms publishing_safe
#print axioms publishing_offAlias
#print axioms mode_safe
#print axioms mode_offAlias
#print axioms leak_run
#print axioms leak_safe
#print axioms leaf_answer_offAlias
#print axioms leaf_answer_mass
#print axioms leaf_answer_other
end AspisRR.Round148.Violators
