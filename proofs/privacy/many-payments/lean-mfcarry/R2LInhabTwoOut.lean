import R2LInhabInner
import CompilerRowInvR27
import CompilerRowPoseidonStmtTotal29b

noncomputable section
namespace PTOP.R2L.Inhab
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
attribute [local instance] Classical.propDecidable

private theorem mul_pow_step (a b : aspis_core.field.M31) (x ka kb : Nat)
    (ha : a.val % I2.pM25 = x ^ ka % I2.pM25)
    (hb : b.val % I2.pM25 = x ^ kb % I2.pM25) :
    ∃ c, aspis_core.field.M31.mul a b = ok c ∧
      c.val < I2.pM25 ∧ c.val % I2.pM25 = x ^ (ka + kb) % I2.pM25 := by
  obtain ⟨c, hc⟩ := I2.mul_ex29 a b
  obtain ⟨hcv, hclt⟩ := I2.stmt_mul_val29 a b c hc
  refine ⟨c, hc, hclt, ?_⟩
  rw [hcv, Nat.mod_mod, Nat.mul_mod, ha, hb, ← Nat.mul_mod, ← pow_add]

private theorem square_n_pow_ok (platform : I1.PlatformWord64)
    (v : aspis_core.field.M31) (count : Usize) (hc : count.val ≤ 16)
    (hv : v.val < I2.pM25) (x k : Nat)
    (hmod : v.val % I2.pM25 = x ^ k % I2.pM25) :
    ∃ y, aspis_core.field.square_n v count = ok y ∧
      y.val < I2.pM25 ∧ y.val % I2.pM25 = x ^ (k * 2 ^ count.val) % I2.pM25 := by
  unfold aspis_core.field.square_n aspis_core.field.square_n_loop
  exact I2.loop_ok_inv30
    (fun st : (core.ops.range.Range Usize) × aspis_core.field.M31 =>
      aspis_core.field.square_n_loop.body st.1 st.2)
    (fun st => count.val - st.1.start.val)
    (fun st => st.1.«end» = count ∧ st.1.start.val ≤ count.val ∧
      st.2.val < I2.pM25 ∧ st.2.val % I2.pM25 = x ^ (k * 2 ^ st.1.start.val) % I2.pM25)
    (fun y => y.val < I2.pM25 ∧ y.val % I2.pM25 = x ^ (k * 2 ^ count.val) % I2.pM25)
    ({ start := 0#usize, «end» := count }, v)
    ⟨rfl, by simp, hv, by simpa using hmod⟩ (by
      rintro ⟨iter, cur⟩ ⟨hend, hle, hcur_lt, hcur_mod⟩
      dsimp only at hend hle hcur_lt hcur_mod
      unfold aspis_core.field.square_n_loop.body
      have hmax : iter.start.val < UScalar.max UScalarTy.Usize := by
        simp only [UScalar.max, UScalarTy.numBits, platform]
        omega
      by_cases hlt_nat : iter.start.val < count.val
      · have hlt_v : iter.start.val < iter.«end».val := by rw [hend]; exact hlt_nat
        have hnext : ∃ iter1 : core.ops.range.Range Usize,
            core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
              ok (some iter.start, iter1) ∧
            iter1.«end» = count ∧ iter1.start.val = iter.start.val + 1 := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
            hlt_v, hmax]
          exact hend
        obtain ⟨iter1, hnext_eq, hend1, hstart1⟩ := hnext
        obtain ⟨v1, hv1, hv1_lt, hv1_mod⟩ := mul_pow_step cur cur x
          (k * 2 ^ iter.start.val) (k * 2 ^ iter.start.val) hcur_mod hcur_mod
        refine ⟨.cont (iter1, v1), ?_, ?_, ?_⟩
        · rw [hnext_eq, bind_ok]
          change (do let value1 ← aspis_core.field.M31.mul cur cur; ok (ControlFlow.cont (iter1, value1))) = _
          rw [hv1]; exact bind_ok _ _
        · refine ⟨hend1, by rw [hstart1]; omega, hv1_lt, ?_⟩
          rw [hstart1]
          have hexp : k * 2 ^ iter.start.val + k * 2 ^ iter.start.val =
              k * 2 ^ (iter.start.val + 1) := by ring
          rw [← hexp]
          exact hv1_mod
        · dsimp only; omega
      · have heq : iter.start.val = count.val := by omega
        have hnlt : ¬ iter.start.val < iter.«end».val := by rw [hend]; omega
        have hnext : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
            ok (none, iter) := by
          simp [core.iter.range.IteratorRange.next, core.iter.range.StepUsize,
            core.iter.range.UScalarStep, core.iter.range.UScalarStep.forward_checked,
            core.cmp.impls.PartialOrdUsize.lt, hnlt]
        refine ⟨.done cur, ?_, ?_⟩
        · rw [hnext, bind_ok]; rfl
        · rw [← heq]; exact ⟨hcur_lt, hcur_mod⟩)

/-- `M31.inv` succeeds on any nonzero canonical `M31` and returns its multiplicative inverse. -/
theorem m31_inv_ok (platform : I1.PlatformWord64) (s : aspis_core.field.M31)
    (hs_lt : s.val < I2.pM25) (hs_ne : s ≠ aspis_core.field.M31.ZERO) :
    ∃ inv, aspis_core.field.M31.inv s = ok inv ∧
      inv.val < I2.pM25 ∧ (s.val * inv.val) % I2.pM25 = 1 := by
  have hs0 : s.val ≠ 0 := by
    intro h0
    apply hs_ne
    apply UScalar.eq_of_val_eq
    unfold aspis_core.field.M31.ZERO
    exact h0
  have hne : (s != 0#u32) = true := by
    simp only [bne_iff_ne, ne_eq]
    exact fun h => hs0 (by rw [h]; rfl)
  have hs1 : s.val % I2.pM25 = s.val ^ 1 % I2.pM25 := by simp
  obtain ⟨m, hm, _, hm_mod⟩ := mul_pow_step s s s.val 1 1 hs1 hs1
  obtain ⟨t2, ht2, ht2_lt, ht2_mod⟩ := mul_pow_step m s s.val 2 1 hm_mod hs1
  obtain ⟨m1, hm1, _, hm1_mod⟩ := square_n_pow_ok platform t2 2#usize (by decide) ht2_lt s.val 3 ht2_mod
  obtain ⟨t4, ht4, ht4_lt, ht4_mod⟩ := mul_pow_step m1 t2 s.val (3 * 2 ^ (2#usize).val) 3 hm1_mod ht2_mod
  obtain ⟨m2, hm2, _, hm2_mod⟩ := square_n_pow_ok platform t4 4#usize (by decide) ht4_lt s.val 15 ht4_mod
  obtain ⟨t8, ht8, ht8_lt, ht8_mod⟩ := mul_pow_step m2 t4 s.val (15 * 2 ^ (4#usize).val) 15 hm2_mod ht4_mod
  obtain ⟨m3, hm3, _, hm3_mod⟩ := square_n_pow_ok platform t8 8#usize (by decide) ht8_lt s.val 255 ht8_mod
  obtain ⟨t16, ht16, ht16_lt, ht16_mod⟩ := mul_pow_step m3 t8 s.val (255 * 2 ^ (8#usize).val) 255 hm3_mod ht8_mod
  obtain ⟨m4, hm4, _, hm4_mod⟩ := square_n_pow_ok platform t16 8#usize (by decide) ht16_lt s.val 65535 ht16_mod
  obtain ⟨t24, ht24, ht24_lt, ht24_mod⟩ := mul_pow_step m4 t8 s.val (65535 * 2 ^ (8#usize).val) 255 hm4_mod ht8_mod
  obtain ⟨m5, hm5, _, hm5_mod⟩ := square_n_pow_ok platform t24 4#usize (by decide) ht24_lt s.val 16777215 ht24_mod
  obtain ⟨t28, ht28, _, ht28_mod⟩ := mul_pow_step m5 t4 s.val (16777215 * 2 ^ (4#usize).val) 15 hm5_mod ht4_mod
  obtain ⟨m6, hm6, _, hm6_mod⟩ := mul_pow_step t28 t28 s.val 268435455 268435455 ht28_mod ht28_mod
  obtain ⟨t29, ht29, _, ht29_mod⟩ := mul_pow_step m6 s s.val 536870910 1 hm6_mod hs1
  obtain ⟨t30, ht30, _, ht30_mod⟩ := mul_pow_step t29 t29 s.val 536870911 536870911 ht29_mod ht29_mod
  obtain ⟨m7, hm7, _, hm7_mod⟩ := mul_pow_step t30 t30 s.val 1073741822 1073741822 ht30_mod ht30_mod
  obtain ⟨res, hres, hres_lt, hres_mod⟩ := mul_pow_step m7 s s.val 2147483644 1 hm7_mod hs1
  refine ⟨res, ?_, hres_lt, ?_⟩
  · unfold aspis_core.field.M31.inv
    simp only [massert, hne, ↓reduceIte, bind_ok,
      hm, ht2, hm1, ht4, hm2, ht8, hm3, ht16, hm4, ht24, hm5, ht28, hm6, ht29, ht30, hm7, hres]
  · have hp : I2.pM25 = 2147483647 := rfl
    rw [hp] at hs_lt hres_lt hres_mod ⊢
    have cop : Nat.Coprime 2147483647 s.val :=
      (Nat.Prime.coprime_iff_not_dvd I2.prime_m31_27).2
        (fun hd => hs0 (Nat.eq_zero_of_dvd_of_lt hd hs_lt))
    have ft := Nat.ModEq.pow_totient cop.symm
    rw [Nat.totient_prime I2.prime_m31_27] at ft
    have hinv_eq : res.val = s.val ^ 2147483645 % 2147483647 := by
      simpa [Nat.mod_eq_of_lt hres_lt] using hres_mod
    rw [hinv_eq]
    have c1 : s.val * (s.val ^ 2147483645 % 2147483647) ≡ s.val * s.val ^ 2147483645 [MOD 2147483647] :=
      (Nat.ModEq.refl s.val).mul (Nat.mod_modEq _ _)
    have e1 : s.val * s.val ^ 2147483645 = s.val ^ (2147483647 - 1) := by
      rw [← pow_succ']
    have := c1.trans (e1 ▸ ft)
    simpa [Nat.ModEq] using this

/-- Step 12 (transfer): `PoolV1PairLeafWitnessV1.two_outputs` succeeds on canonical digests with nonzero second sentinel. -/
theorem two_outputs_ok (platform : I1.PlatformWord64)
    (first second : Digest)
    (h1 : Compile.DigestTail first 0) (h2 : Compile.DigestTail second 0)
    (hsent : second[7]! ≠ aspis_core.field.M31.ZERO) :
    ∃ w, pair_tree_profile.PoolV1PairLeafWitnessV1.two_outputs first second = ok (.Ok w) := by
  have hs_lt : (second[7]!).val < I2.pM25 := by
    have h := h2 7 (by omega) (by omega)
    rw [pM25_eq_P_val]
    exact (UScalar.lt_equiv _ _).mp h
  obtain ⟨m, hm, hm_lt, hm_inv⟩ := m31_inv_ok platform (second[7]!) hs_lt hsent
  let w0 : pair_tree_profile.PoolV1PairLeafWitnessV1 := {
    first_commitment := first,
    second_occupied := aspis_core.field.M31.ONE,
    second_commitment := second,
    second_occupancy_inverse := m }
  have hwf : PairLeafWF w0 :=
    { first_canon := h1,
      second_canon := h2,
      occupied_bool := Or.inr rfl,
      empty_zero := fun h => by
        dsimp only [w0] at h
        unfold aspis_core.field.M31.ZERO aspis_core.field.M31.ONE at h
        exact absurd h (by decide),
      occ_inv := fun _ =>
        ⟨(UScalar.lt_equiv _ _).mpr (by rw [← pM25_eq_P_val]; exact hm_lt),
         hsent, hm_inv⟩ }
  have hneq_false :
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq (second[7]!) aspis_core.field.M31.ZERO =
        ok false := by
    simp only [aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq]
    exact congrArg ok (decide_eq_false hsent)
  refine ⟨w0, ?_⟩
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.two_outputs
  rw [pair_digest_canonical_ok platform first h1, bind_ok]
  simp only [↓reduceIte]
  rw [pair_digest_canonical_ok platform second h2, bind_ok]
  simp only [↓reduceIte]
  unfold pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE
  rw [I2.idx_ok29 second 7#usize (by decide), bind_ok]
  have h7 : (7#usize).val = 7 := rfl
  rw [h7]
  rw [hneq_false, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hm, bind_ok]
  rw [pair_leaf_validate_ok platform w0 hwf, bind_ok]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rfl

#print axioms m31_inv_ok
#print axioms two_outputs_ok
end PTOP.R2L.Inhab
