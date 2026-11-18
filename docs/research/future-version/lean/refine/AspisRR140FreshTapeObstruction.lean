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
abbrev Pi := A × A × A

def shared : Nat → Prop := fun _ => False
def H : Nat → A := fun _ => 0

/-- Five fixed asks: two earlier label answers, two salted-leaf reads,
then a parent addressed by the two leaf answers. Publish the root and open
leaf zero. The hidden label (position 1) occurs ONLY as address material. -/
def honest : Program Nat A Pi :=
  .ask 10 (fun label0 => .ask 11 (fun label1 =>
    .ask label0.val (fun opened => .ask label1.val (fun leaf1 =>
      .ask (20 + opened.val * 4 + leaf1.val)
        (fun root => .done (label0,opened,root))))))

def run (u : Nat → A) := fresh shared H u honest 0

/-- Off the designated label position the tapes agree. -/
def SameRest (u v : Nat → A) : Prop := ∀ j, j ≠ 1 → u j = v j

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
      (r.1.map Prod.snd).eraseIdx 1 = (s.1.map Prod.snd).eraseIdx 1

theorem run_formula (u : Nat → A) :
    run u = ([(10,u 0),(11,u 1),((u 0).val,u 2),((u 1).val,u 3),
      (20 + (u 2).val * 4 + (u 3).val,u 4)],(u 0,u 2,u 4)) := by
  simp [run,honest,fresh,shared]

theorem honest_address_only : AddressOnly honest := by
  intro u v h
  have h0 := h 0 (by omega)
  have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  have h4 := h 4 (by omega)
  simp [honest,fresh,shared,h0,h2,h3,h4]
  rfl

/-- A public determined coordinate: the published opening claims label0.val.
This is NOT assumed to equal the final cache value. -/
def det (pi : Pi) (i : Nat) : Option A := if i = pi.1.val then some pi.2.1 else none

def overlay (u : Nat → A) := freshCache shared (run u).1
def erasedOracle (u : Nat → A) := removed det (run u).2 (overlay u) H

/-- A single suffix read at a determined address, hence never Hit. -/
def suffix (pi : Pi) : Program Nat A A := .ask pi.1.val (fun a => .done a)

theorem cache_opened (u : Nat → A) :
    overlay u (u 0).val = some (if (u 1).val = (u 0).val then u 3 else u 2) := by
  have small := (u 0).isLt
  have hp : (u 0).val ≠ 20 + (u 2).val * 4 + (u 3).val := by omega
  by_cases h : (u 1).val = (u 0).val
  · simp [overlay,freshCache,shared,run_formula,cache,put,h,hp]
  · simp [overlay,freshCache,shared,run_formula,cache,put,h,Ne.symm h,hp]

theorem removed_opened (u : Nat → A) :
    erasedOracle u (u 0).val = if (u 1).val = (u 0).val then u 3 else u 2 := by
  simp [erasedOracle,removed,det,complete,run_formula,cache_opened]

theorem suffix_no_hit (u : Nat → A) :
    ¬touched (Hidden shared det (run u).2 (overlay u))
      (complete (overlay u) H) (suffix (run u).2) := by
  simp [suffix,touched,Hidden,det]

theorem suffix_answer (u : Nat → A) :
    (eval (erasedOracle u) (suffix (run u).2)).2 =
      if (u 1).val = (u 0).val then u 3 else u 2 := by
  simp [suffix,eval,run_formula,removed_opened]

/-- Fix the rest: public label=0, opening=0, overwrite=1, root=0; vary only the label. -/
def tape (label : A) (j : Nat) : A :=
  if j = 1 then label else if j = 3 then 1 else 0

theorem tapes_same_rest (a b : A) : SameRest (tape a) (tape b) := by
  intro j hj
  simp [tape,hj]

/-- The opened leaf is determined, and a distinct second salted leaf stays
hidden on tape 1. Thus this is not an empty-hidden-set diagnostic. -/
theorem hidden_leaf_example :
    det (run (tape 1)).2 0 = some 0 ∧
    Hidden shared det (run (tape 1)).2 (overlay (tape 1)) 1 := by
  norm_num [det,run_formula,tape,Hidden,shared,overlay,freshCache,cache,put]

/-- The obstruction is a collision between two renew-labelled salted leaves,
not a cache-mode operation. The distinct-label tape has no Alias. -/
theorem renew_alias_witness :
    Alias shared (run (tape 0)).1 ∧ ¬Alias shared (run (tape 1)).1 := by
  norm_num [Alias,shared,run_formula,tape]

/-- Step (2)'s deterministic erasure/factorization is false for the structural
address-only condition: same erased tape and baseline, different pre-Hit view. -/
theorem no_blind_factorization :
    ¬∃ view : (Nat → A) → A,
      (∀ u v, SameRest u v → view u = view v) ∧
      (∀ u, view u = (eval (erasedOracle u) (suffix (run u).2)).2) := by
  rintro ⟨view,blind,agrees⟩
  have eq := blind (tape 0) (tape 1) (tapes_same_rest 0 1)
  rw [agrees,agrees,suffix_answer,suffix_answer] at eq
  norm_num [tape] at eq

/-- Positive mass of a non-Hit answer differing from the published opening,
with fixed rest. The hidden coordinate is sampled ONCE. -/
theorem erased_answer_mass :
    mean (fun l : A => if (eval (erasedOracle (tape l)) (suffix (run (tape l)).2)).2 ≠
      (run (tape l)).2.2.1 then (1:ℚ) else 0) = 1/4 := by
  simp_rw [suffix_answer]
  simp [run_formula,tape,mean,Fin.sum_univ_succ]

/-- Address-only structure does not force Hit to have zero mass. On the same
real-shaped family, the fixed guess 1 hits the hidden second leaf with mass
1/4. This is NOT a bound theorem or an attachment of all window premises. -/
theorem positive_hit_mass :
    mean (fun l : A => if touched
      (Hidden shared det (run (tape l)).2 (overlay (tape l)))
      (complete (overlay (tape l)) H)
      (.ask 1 (fun a => .done a)) then (1:ℚ) else 0) = 1/4 := by
  norm_num [mean,Fin.sum_univ_succ,touched,Hidden,shared,det,overlay,
    run_formula,tape,cache,put,freshCache,complete]

/-- Joint masses on the ACTUAL causal fresh law, all five answers uniform:
public label0=0, hidden label1=0, and a changed non-Hit answer: 3/64;
public label0=0, hidden label1=1, and that difference: 0. -/
def leakScore (l : A) (r : View Nat A Pi) : ℚ :=
  if r.2.1 = 0 ∧ r.1[1]?.map Prod.snd = some l ∧
      removed det r.2 (freshCache shared r.1) H r.2.1.val ≠ r.2.2.1 then 1 else 0

theorem causal_joint_masses :
    freshMean shared H honest (leakScore 0) = 3/64 ∧
    freshMean shared H honest (leakScore 1) = 0 := by
  norm_num [freshMean,honest,shared,leakScore,removed,det,complete,
    freshCache,cache,put,mean,Fin.sum_univ_succ]

/-- With a uniform hidden label independent of the complete view, these
joint masses would agree. The causal experiment does not have that law. -/
theorem unequal_joint_masses :
    freshMean shared H honest (leakScore 0) ≠
      freshMean shared H honest (leakScore 1) := by
  rw [causal_joint_masses.1,causal_joint_masses.2]
  norm_num

/-- Required diagnostic: publishing a label is not address-only. -/
def publishesLabel : Program Nat A Pi :=
  .ask 10 (fun _ => .ask 11 (fun l =>
    .ask l.val (fun _ => .done (l,l,l))))

theorem publishing_violates_structure : ¬AddressOnly publishesLabel := by
  intro h
  have out := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).1
  norm_num [publishesLabel,fresh,shared,tape] at out

/-- The publication violator's ACTUAL fresh Hit mass is 1: it publishes the
label and the suffix asks the leaf address containing that label. -/
def publishedHitScore (r : View Nat A Pi) : ℚ :=
  if touched (Hidden shared (fun (_ : Pi) (_ : Nat) => none) r.2
      (freshCache shared r.1))
      (complete (freshCache shared r.1) H)
      (.ask r.2.1.val (fun a => .done a)) then 1 else 0

theorem published_hit_mass :
    freshMean shared H publishesLabel publishedHitScore = 1 ∧
    (1:ℚ) > (1:ℚ)*1/(Fintype.card A-(1:ℚ)) := by
  norm_num [freshMean,publishesLabel,publishedHitScore,shared,touched,
    Hidden,freshCache,cache,put,mean,Fin.sum_univ_succ]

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
    simp [AspisGeneric.hits]
  refine ⟨?_, ?_, ?_⟩
  · simp only [all,ite_true,mean_const]
  · rw [AspisGeneric.mean_vector_succ]
    simp [mean]
  · norm_num

/-- Required control-flow diagnostic: a label decides whether a read occurs. -/
def branchesOnLabel : Program Nat A Pi :=
  .ask 10 (fun _ => .ask 11 (fun l =>
    if l = 0 then .done (0,0,0) else .ask 12 (fun _ => .done (0,0,0))))

theorem branching_violates_structure : ¬AddressOnly branchesOnLabel := by
  intro h
  have len := (h (tape 0) (tape 1) (tapes_same_rest 0 1)).2.1
  norm_num [branchesOnLabel,fresh,shared,tape] at len

#print axioms run_formula
#print axioms tapes_same_rest
#print axioms suffix_answer
#print axioms honest_address_only
#print axioms cache_opened
#print axioms removed_opened
#print axioms suffix_no_hit
#print axioms hidden_leaf_example
#print axioms renew_alias_witness
#print axioms no_blind_factorization
#print axioms erased_answer_mass
#print axioms positive_hit_mass
#print axioms causal_joint_masses
#print axioms unequal_joint_masses
#print axioms publishing_violates_structure
#print axioms published_label_masses
#print axioms published_hit_mass
#print axioms branching_violates_structure
end AspisRR.Round140
