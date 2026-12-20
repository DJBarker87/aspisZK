import VerifierFormat
import Draws
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section

theorem round0_start : OFF_ROUND0 = Result.ok 9880#usize := by
  simp only [OFF_ROUND0,OFF_INACTIVE,INACTIVE_BYTES,OOD_ENDPOINTS_BYTES,
    OOD_POINTS,COLS,F_BYTES,ood_start,bind_ok,
    usize_mul_result 3#usize 30#usize 90#usize (by simp),
    usize_mul_result 90#usize 20#usize 1800#usize (by simp),
    usize_add_result 8040#usize 1800#usize 9840#usize (by simp)]
  exact usize_add_result _ _ _ rfl

theorem final_start : OFF_FINAL = Result.ok 10392#usize := by
  simp only [OFF_FINAL,round1_start,round_size,bind_ok]
  exact usize_add_result _ _ _ rfl

theorem cert_start : OFF_CERTIFICATE = Result.ok 64472#usize := by
  simp only [OFF_CERTIFICATE,nodes_start,node_bytes,bind_ok]
  exact usize_add_result _ _ _ rfl

theorem cert_size : CERTIFICATE_BYTES = Result.ok 480#usize := by
  simp only [CERTIFICATE_BYTES,G_BYTES,bind_ok,usize_mul_result 6#usize 2#usize 12#usize (by simp)]
  exact usize_mul_result _ _ _ rfl

theorem geo_start : OFF_GEOMETRY = Result.ok 64952#usize := by
  simp only [OFF_GEOMETRY,cert_start,cert_size,bind_ok]
  exact usize_add_result _ _ _ rfl

theorem quintic_test (x y : Quintic) : Quintic.Insts.CoreCmpPartialEqQuintic.eq x y =
    Result.ok (decide (x.val = y.val)) := by
  unfold Quintic.Insts.CoreCmpPartialEqQuintic.eq core.array.equality.PartialEqArray.eq
  have len : x.val.length = y.val.length := by rw [x.property,y.property]
  rw [ite_eq_left (show x.length = y.length from len)]
  exact all_eq _ _ len

theorem decic_test (x y : Decic) :
    core.cmp.PartialEq.ne.trait_default Decic.Insts.CoreCmpPartialEqDecic x y =
      Result.ok false ↔ x = y := by
  cases x
  cases y
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    Decic.Insts.CoreCmpPartialEqDecic,Decic.Insts.CoreCmpPartialEqDecic.eq,
    quintic_test,Array.eq_iff]
  split <;> simp_all [Array.eq_iff]

#print axioms round0_start
#print axioms final_start
#print axioms cert_start
#print axioms cert_size
#print axioms geo_start
#print axioms quintic_test
#print axioms decic_test
end
end V2.Refine
