import I3LinearsStep
import Mathlib.Algebra.BigOperators.Intervals
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def linearSuffix {F : Type*} [AddCommMonoid F] (v : Nat → F) (k : Nat) : F :=
  ∑ i ∈ Finset.Ico k 10, v i

def linearWeighted {F : Type*} [AddCommMonoid F] (v : Nat → F) (k : Nat) : F :=
  ∑ i ∈ Finset.Ico (max k 1) 10, linearSuffix v i

theorem linearSuffix_step {F : Type*} [AddCommMonoid F] (v : Nat → F) (k : Nat) (hk : k<10) :
    linearSuffix v k=v k+linearSuffix v (k+1) := by
  exact Finset.sum_eq_sum_Ico_succ_bot hk _

theorem linearWeighted_step {F : Type*} [AddCommMonoid F] (v : Nat → F) (k : Nat)
    (hpos : 0<k) (hk : k<10) : linearWeighted v k=linearSuffix v k+linearWeighted v (k+1) := by
  unfold linearWeighted
  rw [max_eq_left (by omega : 1≤k),max_eq_left (by omega : 1≤k+1)]
  exact Finset.sum_eq_sum_Ico_succ_bot hk _

theorem linearWeighted_zero {F : Type*} [AddCommMonoid F] (v : Nat → F) :
    linearWeighted v 0=linearWeighted v 1 := rfl

theorem linears_body_cont (point : Array aspis_core.field.QM31 10#usize)
    (suffix weighted : aspis_core.field.QM31) (k : Usize) (cf) (hk : k>0#usize)
    (success : aspis_core.state_only_hiding.selected_mask_linears_loop.body point suffix weighted k=ok cf) :
    ∃ s, cf=.cont s := by
  unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body at success
  simp only [hk,↓reduceIte,lift,bind_ok] at success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
  split at success
  · obtain ⟨_,_,success⟩ := I1.bind_returns _ _ _ success
    exact ⟨_,(Result.ok_injective success).symm⟩
  · exact ⟨_,(Result.ok_injective success).symm⟩

theorem linears_loop_readback (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize) (suffix weighted : aspis_core.field.QM31)
    (hp : ∀ y ∈ point.val, CanonQM31 y)
    (success : aspis_core.state_only_hiding.selected_mask_linears_loop point
      aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO 10#usize=ok (suffix,weighted)) :
    CanonQM31 suffix ∧ CanonQM31 weighted ∧
    absQM31 suffix=linearSuffix (fun i => absQM31 point[i]!) 0 ∧
    absQM31 weighted=linearWeighted (fun i => absQM31 point[i]!) 0 := by
  let v : Nat → QM31Exact := fun i => absQM31 point[i]!
  apply I1.loop_return_invariant
    (fun s => aspis_core.state_only_hiding.selected_mask_linears_loop.body point s.1 s.2.1 s.2.2)
    (fun s => s.2.2.val≤10 ∧ CanonQM31 s.1 ∧ CanonQM31 s.2.1 ∧
      absQM31 s.1=linearSuffix v s.2.2.val ∧ absQM31 s.2.1=linearWeighted v s.2.2.val)
    (fun r => CanonQM31 r.1 ∧ CanonQM31 r.2 ∧
      absQM31 r.1=linearSuffix v 0 ∧ absQM31 r.2=linearWeighted v 0) ?_
    (aspis_core.field.QM31.ZERO,aspis_core.field.QM31.ZERO,10#usize)
    (by dsimp only; refine ⟨by simp,qm31_zero_canon,qm31_zero_canon,?_,?_⟩
        all_goals simp [linearSuffix,linearWeighted,absQM31_zero])
    (suffix,weighted) success
  rintro ⟨s,w,k⟩ ⟨hk,cs,cw,es,ew⟩ cf hh
  dsimp only at hk cs cw es ew
  by_cases hgt : k>0#usize
  · have hpos : 0<k.val := hgt
    obtain ⟨⟨s',w',next⟩,rfl⟩ := linears_body_cont point s w k cf hgt hh
    dsimp only
    obtain ⟨hnext,cs',cw',es',ew'⟩ := linears_step platform point s w s' w' k next ⟨hpos,hk⟩ hp cs cw hh
    have hsucc : next.val+1=k.val := by omega
    have esnew : absQM31 s'=linearSuffix v next.val := by
      rw [es',es,linearSuffix_step v next.val (by omega),hsucc]
      change linearSuffix v k.val+v next.val=v next.val+linearSuffix v k.val
      exact add_comm _ _
    refine ⟨by omega,cs',cw',esnew,?_⟩
    rw [ew']
    by_cases hz : next.val=0
    · rw [ite_eq_left hz,hz,linearWeighted_zero]
      have hk1 : k.val=1 := by omega
      simpa only [hk1] using ew
    · rw [ite_eq_right hz,esnew,ew,linearWeighted_step v next.val (by omega) (by omega),hsucc]
      exact add_comm _ _
  · unfold aspis_core.state_only_hiding.selected_mask_linears_loop.body at hh
    rw [ite_eq_right hgt] at hh
    cases Result.ok_injective hh
    dsimp only
    have hn : ¬k.val>0 := hgt
    have he : k.val=0 := by omega
    exact ⟨cs,cw,by simpa only [he] using es,by simpa only [he] using ew⟩

#print axioms linearSuffix_step
#print axioms linearWeighted_step
#print axioms linearWeighted_zero
#print axioms linears_body_cont
#print axioms linears_loop_readback
end I3
