import I3SelectedClaimReadback
import I3EmptyRootMap
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem from_fn_selected_polynomial (platform : I1.PlatformWord64)
    (n : Usize) (hn : n.val ≤ 16) (point start : Usize) (hp : point.val < 3) (hs : start.val+n.val ≤ 28)
    (claims : Array aspis_core.field.QM31 84#usize) (cc : ∀ q ∈ claims.val, CanonQM31 q)
    (inst : core.ops.function.FnMut (Array aspis_core.field.QM31 84#usize) Usize aspis_core.field.QM31)
    (callback : ∀ c i q c', c=claims → i.val < n.val → inst.call_mut c i=ok (q,c') →
      c'=claims ∧ aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims point (Usize.wrapping_add start i)=ok q)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 84 → (p j).eval x=absQM31 claims[j]!)
    (out : Array aspis_core.field.QM31 n) (success : core.array.from_fn n inst claims=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < n.val →
      absQM31 out[j]! =(p (point.val*28+start.val+j)).eval x := by
  have read : ∀ j, j < n.val → CanonQM31 out[j]! ∧
      absQM31 out[j]! =(p (point.val*28+start.val+j)).eval x := by
    apply I2.from_fn_indexed n inst
      (fun j q => CanonQM31 q ∧ absQM31 q=(p (point.val*28+start.val+j)).eval x)
      (fun c => c=claims) claims out rfl ?_ success
    intro c i q c' hc hi hq
    obtain ⟨ec,hsel⟩ := callback c i q c' hc hi hq
    have ei : (Usize.wrapping_add start i).val=start.val+i.val :=
      I2.wrap_add_small platform start i (by omega)
    obtain ⟨cq,eq⟩ := selected_claim_polynomial platform claims cc point (Usize.wrapping_add start i)
      hp (by rw [ei]; omega) p x ep q hsel
    exact ⟨⟨cq,by simpa only [ei,Nat.add_assoc] using eq⟩,ec⟩
  exact ⟨array_all_from_read out CanonQM31 (fun i => (read i.val i.isLt).1),fun j hj => (read j hj).2⟩

#print axioms from_fn_selected_polynomial
end I3
