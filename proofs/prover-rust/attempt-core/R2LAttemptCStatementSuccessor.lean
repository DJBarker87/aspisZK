import R2LAttemptCEarlyMle
import Mathlib.Algebra.BigOperators.Intervals

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ControlFlow ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

def successorCarry {F : Type*} [CommMonoid F] (point : Nat → F) (c : Nat) : F :=
  ∏ i ∈ Finset.Ico c 10, point i

def successorCoordinate {F : Type*} [CommRing F] (point : Nat → F) (i : Nat) : F :=
  point i + successorCarry point (i+1) -
    (point i * successorCarry point (i+1) + point i * successorCarry point (i+1))

theorem successor_carry_step {F : Type*} [CommMonoid F]
    (point : Nat → F) (i : Nat) (hi : i < 10) :
    successorCarry point i=point i*successorCarry point (i+1) := by
  simpa only [successorCarry,mul_comm] using Finset.prod_eq_prod_Ico_succ_bot hi point

/-- The native descending successor loop returns the explicit carry-polynomial
point, on arbitrary canonical inputs. Boolean coordinates are not assumed. -/
theorem statement_successor_decoded (platform : PlatformWord64)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha) :
    ∃ out, aspis_core.state_only_prefix.state_only_statement_points_loop alpha alpha
        aspis_core.field.QM31.ONE 10#usize=ok out ∧ ValuePointCanonical out ∧
      ∀ i,i < 10 → absQM31 out.val[i]! =
        successorCoordinate (fun j =>  absQM31 alpha.val[j]!) i := by
  let point : Nat → QM31Exact := fun j =>  absQM31 alpha.val[j]!
  let Post := fun out : Array K 10#usize =>  ValuePointCanonical out ∧
    ∀ i,i < 10 → absQM31 out.val[i]! =successorCoordinate point i
  let Inv : (Array K 10#usize) × K × Usize → Prop := fun s => 
    s.2.2.val ≤ 10 ∧ ValuePointCanonical s.1 ∧ ValueCanonical s.2.1 ∧
      absQM31 s.2.1=successorCarry point s.2.2.val ∧
      ∀ i,i < 10 → s.2.2.val ≤ i → absQM31 s.1.val[i]! =successorCoordinate point i
  have step : ∀ s,Inv s → ∃ cf,
      aspis_core.state_only_prefix.state_only_statement_points_loop.body alpha s.1 s.2.1 s.2.2=ok cf ∧
      match cf with
      | .cont t =>  Inv t ∧ t.2.2.val < s.2.2.val
      | .done out =>  Post out := by
    rintro ⟨successor,carry,c⟩ ⟨hc,cs,cc,carryValue,readback⟩
    dsimp only at hc cs cc carryValue readback
    by_cases hit : 0 < c.val
    · have hgt : c > 0#usize := by scalar_tac
      let idx := Usize.wrapping_sub c 1#usize
      have hiv : idx.val=c.val-1 := by
        simpa only [idx,show (1#usize).val=1 from rfl] using
          usize_sub_value platform c 1#usize (by scalar_tac)
      have hi : idx.val < 10 := by omega
      have next : idx.val+1=c.val := by omega
      let bit := alpha.val[idx.val]!
      have hindex : Array.index_usize alpha idx=ok bit := index_bang alpha idx (by simpa using hi)
      obtain ⟨prod,hprod,cp,ep⟩ := concrete_qm31_mul bit carry (ca idx.val hi) cc
      obtain ⟨sum,hsum,csum,es⟩ := concrete_qm31_add bit carry (ca idx.val hi) cc
      obtain ⟨double,hdouble,cd,ed⟩ := concrete_qm31_add prod prod cp cp
      obtain ⟨value,hvalue,cv,ev⟩ := qm31_sub_refines sum double csum cd
      dsimp only [PVSim.SourceGuard.D] at ep es ed
      have hupdate := array_update successor idx value (by simpa using hi)
      have prodValue : absQM31 prod=successorCarry point idx.val := by
        rw [successor_carry_step point idx.val hi,next]
        exact ep.trans (by rw [carryValue])
      have newValue : absQM31 value=successorCoordinate point idx.val := by
        rw [ev,ed,es,ep,carryValue]
        simp only [successorCoordinate,next,point,bit]
      dsimp only [idx] at hindex hupdate
      refine ⟨.cont (successor.set idx value,prod,idx),?_,?_,by dsimp only;omega⟩
      · simp only [aspis_core.state_only_prefix.state_only_statement_points_loop.body,
          hgt,ite_true,lift,bind_ok,hindex,hprod,hsum,hdouble,hvalue,hupdate]
        rfl
      · refine ⟨by dsimp only;omega,value_point_set successor idx value cs hi cv,cp,prodValue,?_⟩
        intro i bound visited
        dsimp only at visited ⊢
        by_cases same : i=idx.val
        · subst i
          rw [set_at successor idx value (by simpa using hi)]
          exact newValue
        · rw [set_ne successor idx i value same]
          exact readback i bound (by omega)
    · have hnot : ¬c > 0#usize := by scalar_tac
      refine ⟨.done successor,?_,cs,?_⟩
      · simp only [aspis_core.state_only_prefix.state_only_statement_points_loop.body,hnot,ite_false]
      · intro i hi
        exact readback i hi (by omega)
  apply loop_total
    (fun s : (Array K 10#usize) × K × Usize => 
      aspis_core.state_only_prefix.state_only_statement_points_loop.body alpha s.1 s.2.1 s.2.2)
    Inv (fun s =>  s.2.2.val) Post (by
      intro s h
      obtain ⟨cf,hc,hv⟩ := step s h
      refine ⟨cf,hc,?_⟩
      cases cf with
      | cont t =>  exact hv
      | done a =>  exact hv) (alpha,aspis_core.field.QM31.ONE,10#usize)
  refine ⟨by change (10#usize).val ≤ 10; scalar_tac,ca,value_one_canonical,?_,?_⟩
  · simp only [show (10#usize).val=10 from rfl,successorCarry,Finset.Ico_self,
      Finset.prod_empty,absQM31_one]
  · intro i hi visited
    have bound : 10 ≤ i := visited
    omega

#print axioms successor_carry_step
#print axioms statement_successor_decoded
end PTOP.R2L.C
end
