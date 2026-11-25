import CompilerRowWire27c
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem field_P_val27 : aspis_core.field.P.val = 2147483647 := by
  unfold aspis_core.field.P
  rfl

/-- The digit-extraction loop leaves a remainder below `P` (the remainder of the last division by `P`; `0` at entry). -/
theorem div_pass_loop27 (rank : Array U32 8#usize) (rem : U64) (j : Usize) (hrem : rem.val < 2147483647)
    (res : (Array U32 8#usize) × U64) (h : sampler.qm31_div_pass_loop rank rem j = ok res) :
    res.2.val < 2147483647 := by
  unfold sampler.qm31_div_pass_loop at h
  have key := I1.loop_return_invariant
    (fun (s : (Array U32 8#usize) × U64 × Usize) => sampler.qm31_div_pass_loop.body s.1 s.2.1 s.2.2)
    (fun s => s.2.1.val < 2147483647) (fun y => y.2.val < 2147483647) ?_ (rank, rem, j) hrem
  · exact key res h
  · rintro ⟨rk, rm, jj⟩ hinv r hr
    dsimp only at hinv hr
    unfold sampler.qm31_div_pass_loop.body at hr
    by_cases hj : jj > 0#usize
    · rw [if_pos hj] at hr
      obtain ⟨j1, hj1, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i, hi, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i1, hi1, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i2, hi2, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨dividend, hdv, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i3, hi3, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i4, hi4, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i5, hi5, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨a, ha, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i6, hi6, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨rem1, hrem1, hr⟩ := I1.bind_returns _ _ _ hr
      have e := Result.ok_injective hr
      subst e
      have hi6' : i6 = core.convert.num.FromU64U32.from aspis_core.field.P := (Result.ok_injective hi6).symm
      have hi6v : i6.val = 2147483647 := by
        rw [hi6']; simp only [core.convert.num.FromU64U32.from_val_eq]; exact field_P_val27
      have hnz : i6.val ≠ 0 := by omega
      obtain ⟨o, ho, hov⟩ := I2.spec_return7 _ _ (UScalar.rem_spec dividend hnz)
      have hoe : o = rem1 := Result.ok_injective (ho.symm.trans hrem1)
      subst hoe
      show o.val < 2147483647
      rw [hov, hi6v]
      exact Nat.mod_lt _ (by omega)
    · rw [if_neg hj] at hr
      have e := Result.ok_injective hr
      subst e
      exact hinv


theorem div_pass_digit27 (rank : Array U32 8#usize) (rank1 : Array U32 8#usize) (i : U32)
    (h : sampler.qm31_div_pass rank = ok (rank1, i)) : i.val < 2147483647 := by
  unfold sampler.qm31_div_pass at h
  obtain ⟨⟨rk, rem⟩, hl, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i', hi', h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  have e2 := (Prod.mk.inj e).2
  subst e2
  have hrem := div_pass_loop27 rank 0#u64 8#usize (by simp) _ hl
  have hc := Result.ok_injective hi'
  have : i'.val = rem.val := by
    rw [← hc, UScalar.cast_val_eq]
    simp only [UScalarTy.numBits]
    exact Nat.mod_eq_of_lt (by dsimp only at hrem; omega)
  rw [this]
  exact hrem

theorem digits_loop1_27 (rank : Array U32 8#usize) (digits : Array U32 4#usize) (i : Usize)
    (hd : ∀ k, k < 4 → (digits[k]!).val < 2147483647)
    (res : Array U32 4#usize) (h : sampler.qm31_digits_loop1 rank digits i = ok res) :
    ∀ k, k < 4 → (res[k]!).val < 2147483647 := by
  unfold sampler.qm31_digits_loop1 at h
  have key := I1.loop_return_invariant
    (fun (s : (Array U32 8#usize) × (Array U32 4#usize) × Usize) => sampler.qm31_digits_loop1.body s.1 s.2.1 s.2.2)
    (fun s => ∀ k, k < 4 → (s.2.1[k]!).val < 2147483647) (fun y => ∀ k, k < 4 → (y[k]!).val < 2147483647) ?_
    (rank, digits, i) hd
  · exact key res h
  · rintro ⟨rk, dg, jj⟩ hinv r hr
    dsimp only at hinv hr
    unfold sampler.qm31_digits_loop1.body at hr
    by_cases hj : jj < 4#usize
    · rw [if_pos hj] at hr
      obtain ⟨⟨quot, digit⟩, hq, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨a, ha, hr⟩ := I1.bind_returns _ _ _ hr
      obtain ⟨i1, hi1, hr⟩ := I1.bind_returns _ _ _ hr
      have e := Result.ok_injective hr
      subst e
      have hdig := div_pass_digit27 rk quot digit hq
      have hjb : jj.val < dg.length := by
        have : jj.val < 4 := by simpa using hj
        simpa [Array.length] using this
      obtain ⟨o, ho, hov⟩ := I2.spec_return7 _ _ (Array.update_spec dg jj digit hjb)
      have hoe : o = a := Result.ok_injective (ho.symm.trans ha)
      subst hoe
      intro k hk
      show (o[k]!).val < 2147483647
      rw [hov]
      by_cases hkj : jj.val = k
      · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨hkj, by simpa [Array.length] using hk⟩]
        exact hdig
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ hkj]
        exact hinv k hk
    · rw [if_neg hj] at hr
      have e := Result.ok_injective hr
      subst e
      exact hinv

theorem qm31_digits_27 (block : Array U8 32#usize) (digits : Array U32 4#usize)
    (h : sampler.qm31_digits block = ok digits) : ∀ k, k < 4 → (digits[k]!).val < 2147483647 := by
  unfold sampler.qm31_digits at h
  obtain ⟨rank1, hr1, h⟩ := I1.bind_returns _ _ _ h
  refine digits_loop1_27 rank1 _ 0#usize ?_ digits h
  intro k hk
  interval_cases k <;> simp [Array.getElem!_Nat_eq, Array.repeat_val]

theorem qm31_sample_canon27 (block : Array U8 32#usize) (q : aspis_core.field.QM31)
    (h : sampler.qm31_sample block = ok q) : CanonQM31 q := by
  unfold sampler.qm31_sample at h
  obtain ⟨digits, hd, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i0, h0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i1, h1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨c, hc, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i2, h2, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i3, h3, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨c1, hc1, h⟩ := I1.bind_returns _ _ _ h
  have e := Result.ok_injective h
  subst e
  have hdg := qm31_digits_27 block digits hd
  have r0 := I2.index_read digits 0#usize i0 h0
  have r1 := I2.index_read digits 1#usize i1 h1
  have r2 := I2.index_read digits 2#usize i2 h2
  have r3 := I2.index_read digits 3#usize i3 h3
  have ec := Result.ok_injective hc
  have ec1 := Result.ok_injective hc1
  subst ec ec1
  have hP : AspisV8R15.ExactTowerBase.P = 2147483647 := rfl
  have k0 : i0.val < 2147483647 := by have := hdg 0 (by omega); rw [r0]; simpa using this
  have k1 : i1.val < 2147483647 := by have := hdg 1 (by omega); rw [r1]; simpa using this
  have k2 : i2.val < 2147483647 := by have := hdg 2 (by omega); rw [r2]; simpa using this
  have k3 : i3.val < 2147483647 := by have := hdg 3 (by omega); rw [r3]; simpa using this
  unfold CanonQM31 CanonCM31 CanonM31
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [hP] <;> assumption

#print axioms field_P_val27
#print axioms div_pass_loop27
#print axioms div_pass_digit27
#print axioms digits_loop1_27
#print axioms qm31_digits_27
#print axioms qm31_sample_canon27
end I3
