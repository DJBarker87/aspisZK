import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3DigestAppendNative
import I3DigestSelectedBinding
import I3EmptyRootEquality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem digest_append_polynomial_r35 (platform : I1.PlatformWord64) (mapRow : MapRows35)
    (source : DigestSource) (opened : SixteenQ)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (cf : ∀ a ∈ source.frontier.val, ∀ q ∈ a.val, CanonM31 q)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (cz : ∀ q ∈ opened.val, CanonQM31 q)
    (high low z old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (ez : ∀ i, i < 16 → (z i).eval x=absQM31 opened[i]!)
    (before out : Array aspis_core.field.QM31 8#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ i, i < 8 → (old i).eval x=absQM31 before[i]!) (n : Nat)
    (success : nativeDigestAppend source opened selectors (digestLevelWord n) (digestShiftWord n) before=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ i, i < 8 →
      (digestAppendPolynomial source high low z old n i).eval x=absQM31 out[i]! := by
  unfold nativeDigestAppend at success
  by_cases h : digestEmptyChoice source n
  · simp only [h,ite_true] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨ca,ea⟩ := empty_root_readback_r35 mapRow _ a ha
    have ae := empty_root_eq_r35 mapRow _ a ha
    obtain ⟨co,eo⟩ := digest_selected_binding_polynomial platform selectors opened (digestEmptyRow n)
      aspis_statement.poseidon2.RATE a true ch cl cz ca (by simp [aspis_statement.poseidon2.RATE]) high low z old x eh el ez before out cb eb q hq success
    refine ⟨co,?_⟩
    intro i hi
    simpa only [digestAppendPolynomial,if_pos h,ae,aspis_statement.poseidon2.RATE,
      show (8#usize).val=8 from rfl] using eo i hi
  · simp only [h,ite_false] at success
    obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
    have ca := I1.array_index_preserves (fun a => ∀ q ∈ a.val, CanonM31 q) source.frontier cf _ a ha
    have ae := I2.index_read source.frontier _ a ha
    obtain ⟨co,eo⟩ := digest_selected_binding_polynomial platform selectors opened (digestFrontierRow n)
      0#usize a false ch cl cz ca (by decide) high low z old x eh el ez before out cb eb q hq success
    refine ⟨co,?_⟩
    intro i hi
    simpa only [digestAppendPolynomial,if_neg h,ae,show (0#usize).val=0 from rfl] using eo i hi

#print axioms digest_append_polynomial_r35
end I3
