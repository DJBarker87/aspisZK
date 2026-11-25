import I3GuardedReadback
import I3PointClaimsNatural
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem host_mask_array_1_polynomial (platform : I1.PlatformWord64)
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (cc : ∀ q ∈ (claims[0]!).val, CanonQM31 q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 29 → (p j).eval x=absQM31 (claims[0]!)[j]!)
    (out : Array aspis_core.field.QM31 16#usize)
    (success : core.array.from_fn 16#usize (host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit) claims=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 16 →
      (p (0+j)).eval x=absQM31 out[j]! := by
  have read : ∀ j, j < 16 → CanonQM31 out[j]! ∧ (p (0+j)).eval x=absQM31 out[j]! := by
    apply I2.from_fn_indexed 16#usize (host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit)
      (fun j q => CanonQM31 q ∧ (p (0+j)).eval x=absQM31 q)
      (fun c => c=claims) claims out rfl ?_ success
    intro c i q c' hc hi hh
    change i.val < 16 at hi
    subst c
    simp only [host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut,lift,bind_ok] at hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨q1,hq,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    have ea := I2.index_read claims 0#usize a ha
    have ca : ∀ q ∈ a.val, CanonQM31 q := by simpa only [ea,show (0#usize).val=0 from rfl] using cc
    have cq := I1.array_index_preserves CanonQM31 a ca _ q hq
    have eq := I2.index_read a _ q hq
    refine ⟨⟨cq,?_⟩,rfl⟩
    rw [eq,ea]
    simp only [zero_add]
    exact ep _ (by omega)
  exact ⟨array_all_from_read out CanonQM31 (fun i => (read i.val i.isLt).1),fun j hj => (read j hj).2⟩

#print axioms host_mask_array_1_polynomial
end I3
