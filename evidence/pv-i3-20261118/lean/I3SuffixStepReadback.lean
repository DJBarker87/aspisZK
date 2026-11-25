import I3SuffixBitReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem suffix_step_polynomial (platform : I1.PlatformWord64) (round remaining offset : U32) (assignment : Usize)
    (hr : round.val+remaining.val < 10) (ho : offset.val < remaining.val)
    (old : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (before : Array aspis_core.field.QM31 10#usize) (cb : ∀ q ∈ before.val, CanonQM31 q)
    (eb : ∀ j, j < 10 → (suffixUpdatePolynomial old round remaining assignment offset.val j).eval x=absQM31 before[j]!)
    (flow : ControlFlow ((Array aspis_core.field.QM31 10#usize) × U32) (Array aspis_core.field.QM31 10#usize))
    (success : host_sumcheck.set_suffix_loop.body round remaining assignment before offset=ok flow) :
    ∃ after, flow=.cont (after,U32.wrapping_add offset 1#u32) ∧
      (∀ q ∈ after.val, CanonQM31 q) ∧ ∀ j, j < 10 →
        (suffixUpdatePolynomial old round remaining assignment (offset.val+1) j).eval x=absQM31 after[j]! := by
  unfold host_sumcheck.set_suffix_loop.body at success
  simp only [show offset < remaining from ho,ite_true,lift,bind_ok] at success
  obtain ⟨q,hq,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨after,ha,success⟩ := I1.bind_returns _ _ _ success
  have eq := suffix_bit_readback remaining offset assignment q hq
  have eo : offset=digestShiftWord offset.val := by
    apply UScalar.eq_of_val_eq
    rw [digest_shift_word offset.val (by omega)]
  have hi : (suffixIndexWord round offset).val < 10 := by
    rw [suffix_index_word platform round offset (by omega) (by omega)]
    omega
  obtain ⟨ca,ea⟩ := array_update_polynomial before after (suffixIndexWord round offset) hi q cb
    (by rw [eq]; exact suffix_bit_canonical remaining offset assignment)
    (suffixUpdatePolynomial old round remaining assignment offset.val)
    (C (absQM31 (suffixBitNative remaining offset assignment))) x eb
    (by rw [eq,Polynomial.eval_C]) ha
  refine ⟨after,(Result.ok_injective success).symm,ca,?_⟩
  intro j hj
  simpa only [suffixUpdatePolynomial,←eo] using ea j hj

#print axioms suffix_step_polynomial
end I3
