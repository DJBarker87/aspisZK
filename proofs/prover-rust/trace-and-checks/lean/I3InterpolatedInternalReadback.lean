import I3InternalDotPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem interpolated_internal_pair_polynomial (platform : I1.PlatformWord64)
    (input localSelectors out : SixteenQ)
    (ci : ∀ q ∈ input.val, CanonQM31 q) (cl : ∀ q ∈ localSelectors.val, CanonQM31 q)
    (p low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ i, i < 16 → (p i).eval x=absQM31 input[i]!)
    (el : ∀ i, i < 16 → (low i).eval x=absQM31 localSelectors[i]!)
    (success : aspis_statement.state_only_poseidon.interpolated_internal_pair input localSelectors=ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j : Fin 16,
      absQM31 out[j.val]! =
        (internalRoundPolynomial (internalRoundPolynomial p (internalConstantPolynomial low 0))
          (internalConstantPolynomial low 1) j.val).eval x := by
  unfold aspis_statement.state_only_poseidon.interpolated_internal_pair at success
  obtain ⟨weights,hw,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨evens,he,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨odds,ho,success⟩ := I1.bind_returns _ _ _ success
  simp only [lift,bind_ok] at success
  obtain ⟨even,hde,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨odd,hdo,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨middle,hm,success⟩ := I1.bind_returns _ _ _ success
  have hrows : ∀ (i : Usize) (hi : i.val < 7) (r : Usize),
      Array.index_usize aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i = ok r →
      r.val = i.val + 2 := by
    intro i hi r hr
    have er := I2.index_read aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS i r hr
    rw [er]
    unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.ROWS
    have hi7 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by omega
    rcases hi7 with h | h | h | h | h | h | h <;> rw [h] <;> simp [Array.getElem!_Nat_eq]
  have hw_idx : ∀ k : Fin 7, weights[k.val]! = localSelectors[k.val + 2]! := by
    have h := I2.from_fn_indexed 7#usize
      aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      (fun j x => x = localSelectors[j + 2]!) (fun c => c = localSelectors)
      localSelectors weights rfl
      (by
        rintro c i x c' rfl hi hcall
        dsimp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31] at hcall
        unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut at hcall
        obtain ⟨r, hr, hcall⟩ := I1.bind_returns _ _ _ hcall
        obtain ⟨q, hq, hcall⟩ := I1.bind_returns _ _ _ hcall
        cases Result.ok_injective hcall
        have er := hrows i hi r hr
        have eq := I2.index_read c r x hq
        rw [er] at eq
        exact ⟨eq, rfl⟩)
      hw
    intro k; exact h k.val k.isLt
  have he_idx : ∀ k : Fin 7, evens[k.val]! = aspis_statement.poseidon2.INTERNAL[2 * k.val + 0]! := by
    have h := I2.from_fn_indexed 7#usize
      aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      (fun j x => x = aspis_statement.poseidon2.INTERNAL[2 * j + 0]!) (fun _ => True)
      () evens trivial
      (by
        rintro c i x c' _ hi hcall
        dsimp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31] at hcall
        unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut at hcall
        simp only [lift, bind_ok] at hcall
        obtain ⟨r, hr, hcall⟩ := I1.bind_returns _ _ _ hcall
        obtain ⟨m, hm, hcall⟩ := I1.bind_returns _ _ _ hcall
        cases Result.ok_injective hcall
        have hi7 : i.val < 7 := hi
        have er := hrows i hi7 r hr
        have hsub : (Usize.wrapping_sub r 2#usize).val = i.val := by
          have := I2.wrap_sub_small platform r 2#usize (by change 2 ≤ r.val; omega)
          change (Usize.wrapping_sub r 2#usize).val = r.val - 2 at this; omega
        have hmul : (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val = 2 * i.val := by
          have := I2.wrap_mul_small platform 2#usize (Usize.wrapping_sub r 2#usize) (by change 2 * (Usize.wrapping_sub r 2#usize).val < 65536; omega)
          change (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val = 2 * (Usize.wrapping_sub r 2#usize).val at this; omega
        have em := I2.index_read aspis_statement.poseidon2.INTERNAL _ x hm
        rw [hmul] at em
        exact ⟨by simpa only [Nat.add_zero] using em, trivial⟩)
      he
    intro k; exact h k.val k.isLt
  have ho_idx : ∀ k : Fin 7, odds[k.val]! = aspis_statement.poseidon2.INTERNAL[2 * k.val + 1]! := by
    have h := I2.from_fn_indexed 7#usize
      aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31
      (fun j x => x = aspis_statement.poseidon2.INTERNAL[2 * j + 1]!) (fun _ => True)
      () odds trivial
      (by
        rintro c i x c' _ hi hcall
        dsimp only [aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31] at hcall
        unfold aspis_statement.state_only_poseidon.interpolated_internal_pair.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeM31.call_mut at hcall
        simp only [lift, bind_ok] at hcall
        obtain ⟨r, hr, hcall⟩ := I1.bind_returns _ _ _ hcall
        obtain ⟨m, hm, hcall⟩ := I1.bind_returns _ _ _ hcall
        cases Result.ok_injective hcall
        have hi7 : i.val < 7 := hi
        have er := hrows i hi7 r hr
        have hsub : (Usize.wrapping_sub r 2#usize).val = i.val := by
          have := I2.wrap_sub_small platform r 2#usize (by change 2 ≤ r.val; omega)
          change (Usize.wrapping_sub r 2#usize).val = r.val - 2 at this; omega
        have hmul : (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val = 2 * i.val := by
          have := I2.wrap_mul_small platform 2#usize (Usize.wrapping_sub r 2#usize) (by change 2 * (Usize.wrapping_sub r 2#usize).val < 65536; omega)
          change (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val = 2 * (Usize.wrapping_sub r 2#usize).val at this; omega
        have hadd : (Usize.wrapping_add (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize).val = 2 * i.val + 1 := by
          have := I2.wrap_add_small platform (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)) 1#usize (by change (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val + 1 < 65536; omega)
          change (Usize.wrapping_add _ 1#usize).val = (Usize.wrapping_mul 2#usize (Usize.wrapping_sub r 2#usize)).val + 1 at this; omega
        have em := I2.index_read aspis_statement.poseidon2.INTERNAL _ x hm
        rw [hadd] at em
        exact ⟨em, trivial⟩)
      ho
    intro k; exact h k.val k.isLt
  obtain ⟨ce,ee⟩ := internal_dot_polynomial platform localSelectors weights evens even cl 0 (by decide)
    hw_idx he_idx low x el hde
  obtain ⟨co,eo⟩ := internal_dot_polynomial platform localSelectors weights odds odd cl 1 (by decide)
    hw_idx ho_idx low x el hdo
  exact internal_round_pair_polynomial platform input middle out even odd ci ce co p
    (internalConstantPolynomial low 0) (internalConstantPolynomial low 1) x ep ee.symm eo.symm hm success

#print axioms interpolated_internal_pair_polynomial
end I3
