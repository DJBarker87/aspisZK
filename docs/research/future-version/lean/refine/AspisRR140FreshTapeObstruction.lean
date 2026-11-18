import AspisRR139FreshTape
import Mathlib.Algebra.BigOperators.Fin

/-! Round 140 STOP: address-only use does not erase last-write cache effects.
All non-shared asks renew. No actual-game probability is asserted. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round140
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.Round139
attribute [local instance] Classical.propDecidable

abbrev A := Fin 4
abbrev Pi := A × A

def shared : Nat → Prop := fun _ => False
def H : Nat → A := fun _ => 0

/-- Four fixed asks. The first answer occurs ONLY as the third ask's address.
The publication is an opening answer and a final root answer. -/
def honest : Program Nat A Pi :=
  .ask 10 (fun label => .ask 0 (fun opened =>
    .ask label.val (fun _ => .ask 11 (fun root => .done (opened,root)))))

def run (u : Nat → A) := fresh shared H u honest 0

/-- Off the designated label position the tapes agree. -/
def SameRest (u v : Nat → A) : Prop := ∀ j, j ≠ 0 → u j = v j

/-- Structural address-only condition: the complete shape, publication,
shared classification and all NONLABEL answers are unchanged. The label's
own logged answer necessarily changes and is excluded explicitly.
No suffix, bad event, cache projection, or probability occurs here. -/
def AddressOnly (p : Program Nat A Pi) : Prop :=
  ∀ u v : Nat → A, SameRest u v →
    let r := fresh shared H u p 0
    let s := fresh shared H v p 0
    r.2 = s.2 ∧ r.1.length = s.1.length ∧
      r.1.map (fun x => decide (shared x.1)) =
        s.1.map (fun x => decide (shared x.1)) ∧
      (r.1.drop 1).map Prod.snd = (s.1.drop 1).map Prod.snd

theorem run_formula (u : Nat → A) :
    run u = ([(10,u 0),(0,u 1),((u 0).val,u 2),(11,u 3)],(u 1,u 3)) := by
  simp [run,honest,fresh,shared]

theorem honest_address_only : AddressOnly honest := by
  intro u v h
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  change (run u).2 = (run v).2 ∧ _
  simp [run,honest,fresh,shared,h1,h2,h3]

/-- A public determined coordinate: the published opening claims address 0.
This is NOT assumed to equal the final cache value. -/
def det (pi : Pi) (i : Nat) : Option A := if i = 0 then some pi.1 else none

def overlay (u : Nat → A) := freshCache shared (run u).1
def erasedOracle (u : Nat → A) := removed det (run u).2 (overlay u) H

/-- A single suffix read at a determined address, hence never Hit. -/
def suffix : Program Nat A A := .ask 0 (fun a => .done a)

theorem cache_zero (u : Nat → A) :
    overlay u 0 = some (if (u 0).val = 0 then u 2 else u 1) := by
  by_cases h : (u 0).val = 0
  · simp [overlay,freshCache,shared,run_formula,cache,put,h]
  · simp [overlay,freshCache,shared,run_formula,cache,put,h,Ne.symm h]

theorem removed_zero (u : Nat → A) :
    erasedOracle u 0 = if (u 0).val = 0 then u 2 else u 1 := by
  simp [erasedOracle,removed,det,complete,cache_zero]

theorem suffix_no_hit (u : Nat → A) :
    ¬touched (Hidden shared det (run u).2 (overlay u))
      (complete (overlay u) H) suffix := by
  simp [suffix,touched,Hidden,det]

theorem suffix_answer (u : Nat → A) :
    (eval (erasedOracle u) suffix).2 =
      if (u 0).val = 0 then u 2 else u 1 := by
  simp [suffix,eval,removed_zero]

/-- Fix the rest: opening=0, overwrite=1, root=0; vary only the label. -/
def tape (label : A) (j : Nat) : A :=
  if j = 0 then label else if j = 2 then 1 else 0

theorem tapes_same_rest (a b : A) : SameRest (tape a) (tape b) := by
  intro j hj
  simp [tape,hj]

/-- Step (2)'s deterministic erasure/factorization is false for the structural
address-only condition: same erased tape and baseline, different pre-Hit view. -/
theorem no_blind_factorization :
    ¬∃ view : (Nat → A) → A,
      (∀ u v, SameRest u v → view u = view v) ∧
      (∀ u, view u = (eval (erasedOracle u) suffix).2) := by
  rintro ⟨view,blind,agrees⟩
  have eq := blind (tape 0) (tape 1) (tapes_same_rest 0 1)
  rw [agrees,agrees,suffix_answer,suffix_answer] at eq
  norm_num [tape] at eq

/-- Positive mass of a non-Hit answer differing from the published opening,
with fixed rest. The first coordinate is sampled ONCE. -/
theorem erased_answer_mass :
    mean (fun l : A => if (eval (erasedOracle (tape l)) suffix).2 ≠
      (run (tape l)).2.1 then (1:ℚ) else 0) = 1/4 := by
  simp [suffix_answer,run_formula,tape,mean,Fin.sum_univ_succ]

/-- Joint masses on the ACTUAL causal fresh law, all four answers uniform:
label=0 and the non-Hit answer differs from the publication: 3/16;
label=1 and that difference: 0. This is statistical, not only pointwise. -/
def leakScore (l : A) (r : View Nat A Pi) : ℚ :=
  if r.1[0]?.map Prod.snd = some l ∧
      removed det r.2 (freshCache shared r.1) H 0 ≠ r.2.1 then 1 else 0

theorem causal_joint_masses :
    freshMean shared H honest (leakScore 0) = 3/16 ∧
    freshMean shared H honest (leakScore 1) = 0 := by
  norm_num [freshMean,honest,shared,leakScore,removed,det,complete,
    freshCache,cache,put,mean,Fin.sum_univ_succ]

/-- Required diagnostic: publishing a label is not address-only. -/
def publishesLabel : Program Nat A Pi := .ask 10 (fun l => .done (l,l))

theorem publishing_violates_structure : ¬AddressOnly publishesLabel := by
  intro h
  have out := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).1
  norm_num [publishesLabel,fresh,shared,tape] at out

/-- Its label-naming mass is 1, exceeding W*B/(|A|-W)=1/3 at B=W=1.
An independent fixed guess instead has mass 1/4. -/
theorem published_label_masses :
    mean (fun v : Fin 1 → A =>
      if AspisGeneric.hits (fun _ => some (v 0)) v 1 = true then (1:ℚ) else 0) = 1 ∧
    mean (fun v : Fin 1 → A =>
      if v 0 = 0 then (1:ℚ) else 0) = 1/4 ∧
    (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
  have all : ∀ v : Fin 1 → A,
      AspisGeneric.hits (fun _ => some (v 0)) v 1 = true := by
    intro v
    simp [AspisGeneric.hits,AspisGeneric.past]
  refine ⟨?_, ?_, ?_⟩
  · simp only [all,ite_true,mean_const]
  · rw [AspisGeneric.mean_vector_succ]
    simp [mean_const,mean,Fin.sum_univ_succ]
  · norm_num

/-- Required control-flow diagnostic: a label decides whether a read occurs. -/
def branchesOnLabel : Program Nat A Pi := .ask 10 (fun l =>
  if l = 0 then .done (0,0) else .ask 11 (fun _ => .done (0,0)))

theorem branching_violates_structure : ¬AddressOnly branchesOnLabel := by
  intro h
  have len := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).2.1
  norm_num [branchesOnLabel,fresh,shared,tape] at len

#print axioms honest_address_only
#print axioms cache_zero
#print axioms removed_zero
#print axioms suffix_no_hit
#print axioms no_blind_factorization
#print axioms erased_answer_mass
#print axioms causal_joint_masses
#print axioms publishing_violates_structure
#print axioms published_label_masses
#print axioms branching_violates_structure
end AspisRR.Round140
