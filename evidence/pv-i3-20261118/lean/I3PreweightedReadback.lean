import I3PreweightedLoop
import SourceAddress7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def preweightedPolynomial (old values : Nat → Polynomial QM31Exact) (start count : Nat) :=
  preweightedPrefixPolynomial old values start count (start/4) ((start+count-1)/4+1)

theorem add_preweighted_polynomial (platform : I1.PlatformWord64) {N : Usize}
    (before out : Array aspis_core.field.QM31 24#usize) (start : Usize) (values : Array aspis_core.field.QM31 N)
    (hn : 0 < N.val) (hsize : start.val+N.val ≤ 96)
    (cv : ∀ q ∈ values.val, CanonQM31 q) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (p old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < N.val → (p j).eval x=absQM31 values[j]!)
    (eo : ∀ j, j < 24 → (old j).eval x=absQM31 before[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted before start values=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 24 →
      (preweightedPolynomial old p start.val N.val j).eval x=absQM31 out[j]! := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.add_preweighted at success
  simp only [lift,bind_ok] at success
  obtain ⟨first,hfirst,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨last,hlast,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨iter,hiter,success⟩ := I1.bind_returns _ _ _ success
  have efirst : first.val=start.val/4 := by simpa using I2.div_read start 4#usize first (by decide) hfirst
  have esum : (Usize.wrapping_add start N).val=start.val+N.val := I2.wrap_add_small platform start N (by omega)
  have elasts : (Usize.wrapping_sub (Usize.wrapping_add start N) 1#usize).val=start.val+N.val-1 := by
    rw [I2.wrap_sub_small platform _ 1#usize (by rw [esum]; simp; omega),esum]
    rfl
  have elast : last.val=(start.val+N.val-1)/4 := by
    have h := I2.div_read (Usize.wrapping_sub (Usize.wrapping_add start N) 1#usize) 4#usize last (by decide) hlast
    simpa only [elasts,show (4#usize).val=4 from rfl] using h
  simp only [core.ops.range.RangeInclusive.new] at hiter
  cases Result.ok_injective hiter
  obtain ⟨co,er⟩ := preweighted_loop_polynomial platform values start first last (by rw [efirst,elast]; omega)
    (by rw [elast]; omega) hsize before out cv cb p old x ep eo success
  rw [efirst,elast] at er
  exact ⟨co,er⟩

theorem preweightedPolynomial_degree (old values : Nat → Polynomial QM31Exact) (start count j d : Nat)
    (ho : ∀ k, (old k).natDegree ≤ d) (hv : ∀ k, (values k).natDegree ≤ d) :
    (preweightedPolynomial old values start count j).natDegree ≤ d :=
  preweightedPrefixPolynomial_degree old values start count _ _ j d ho hv

#print axioms add_preweighted_polynomial
#print axioms preweightedPolynomial_degree
end I3
