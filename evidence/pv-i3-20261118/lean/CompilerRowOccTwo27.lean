import CompilerRowOccCompile27
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
open pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem two_outputs_facts27 (platform : I1.PlatformWord64) (first second : Aeneas.Std.Array aspis_core.field.M31 8#usize) v
    (h : pair_tree_profile.PoolV1PairLeafWitnessV1.two_outputs first second = ok (core.result.Result.Ok v)) :
    (∀ k, k < 8 → (second[k]!).val < 2147483647) ∧ (second[7]!).val ≠ 0 := by
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.two_outputs at h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [↓reduceIte] at h
  obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases Result.ok_injective h
  simp only [↓reduceIte] at h
  have can2 := canon_loop27 platform second 0#usize (by simp) (by simp) true
    (by unfold pair_tree_profile.digest_is_canonical at hb1; exact hb1) rfl
  obtain ⟨sentinel, hsen, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2, hb2, h⟩ := I1.bind_returns _ _ _ h
  have es := index_read _ _ _ hsen
  have hl7 : pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE = 7#usize := by
    unfold pair_tree_profile.POOL_V1_PAIR_SECOND_SENTINEL_LANE; rfl
  rw [hl7] at es
  have i2 := eq_m31_27 _ _ _ hb2
  cases b2
  · refine ⟨can2, ?_⟩
    intro hz
    have : sentinel = aspis_core.field.M31.ZERO := by
      apply UScalar.eq_of_val_eq
      rw [m31_zero_val27]
      rw [es]
      exact hz
    exact absurd (i2.2 this) (by simp)
  · simp only [↓reduceIte] at h
    cases Result.ok_injective h

theorem digest_eq27 (mapRow : StdArrayMapIdentityM31) (d cc : Aeneas.Std.Array U32 8#usize)
    (h : digest d = ok cc) : cc = d := by
  have mapped := mapRow d cc h
  apply Aeneas.Std.Array.ext
  exact mapped

/-- A successful transfer compile calls `two_outputs` on the recipient and change commitments. -/
theorem compile_two27 (mapRow : StdArrayMapIdentityM31) (platform : I1.PlatformWord64)
    input out rec chg pub anchor snapshot c ex
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (hpub : pub.recipient_commitment = some ex) :
    ∃ records, CopyRecords.new input out rec chg snapshot pub.asset = ok records ∧
      ∃ ch, change_dr records.w records.p = ok ch ∧
        (∀ k, k < 8 → (ch[k]!).val < 2147483647) ∧ (ch[7]!).val ≠ 0 := by
  unfold compile_forest_from_copies at h
  obtain ⟨records,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨selected,hs,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨leaf,hl,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨bad,hbad,h⟩ := I1.bind_returns _ _ _ h
  cases bad
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a2,ha2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r,hrd,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf,hcf,h⟩ := I1.bind_returns _ _ _ h
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  | Ok v =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
  cases Result.ok_injective hcf
  simp only [] at h
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a3,ha3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  cases b2
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨nul,hnul,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b3,hb3,h⟩ := I1.bind_returns _ _ _ h
  cases b3
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨a4,ha4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b4,hb4,h⟩ := I1.bind_returns _ _ _ h
  cases b4
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨cc,hcc,h⟩ := I1.bind_returns _ _ _ h
  rw [hpub] at h
  simp only [] at h
  obtain ⟨rcp,hrcp,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
  cases b5
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
  cases b6
  swap
  · simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf1,hcf1,h⟩ := I1.bind_returns _ _ _ h
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
    cases Result.ok_injective hcf1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  | Ok v2 =>
  have rv2 := mapq27 _ _ r2 v2 hr3
  subst rv2
  have two := two_outputs_facts27 platform _ _ _ hr2
  unfold CopyRecords.change at hcc
  obtain ⟨ch, hch, hcc⟩ := I1.bind_returns _ _ _ hcc
  have e := digest_eq27 mapRow _ _ hcc
  rw [e] at two
  exact ⟨records, hr, ch, hch, two.1, two.2⟩

#print axioms compile_two27
end I2
