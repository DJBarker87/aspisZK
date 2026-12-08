import CompilerRowOccFacts27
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

theorem spend_facts27 (leaf : pair_tree_profile.PoolV1PairLeafWitnessV1) (sel : Bool)
    (h : pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable leaf sel = ok (core.result.Result.Ok ())) :
    sel = true → leaf.second_occupied.val = 1 := by
  intro hsel
  unfold pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    cases Result.ok_injective hcf
    simp only [hsel, ↓reduceIte] at h
    obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
    have iff := ne_trait27 _ _ _ hb
    cases b
    · have : leaf.second_occupied = aspis_core.field.M31.ONE := by
        by_contra hne
        exact absurd (iff.2 hne) (by simp)
      rw [this, m31_one_val27]
    · simp only [↓reduceIte] at h
      cases Result.ok_injective h

theorem mapq_spend27 {E F O : Type} (fo : core.ops.function.FnOnce O E F) (f : O) (r : core.result.Result Unit E)
    {X : Std.Result (core.result.Result Unit E)} (hv : X = ok r)
    (h : core.result.Result.map_err fo r f = ok (core.result.Result.Ok ())) :
    X = ok (core.result.Result.Ok ()) := by
  rw [hv, mapq27 fo f r () h]

theorem validate_common_spend27 pool domain seq anchor nul asset input ctx
    (h : pair_trace.validate_common pool domain seq anchor nul asset input ctx = ok (core.result.Result.Ok ())) :
    pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable input.pair_leaf input.selected_second =
      ok (core.result.Result.Ok ()) := by
  unfold pair_trace.validate_common at h
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  have hc : ¬ ((ctx.runtime_binding.anchor_sequence != seq) = true) := fun hc => by
    simp only [hc, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hc, ↓reduceIte] at h
  obtain ⟨b2,hb2,h⟩ := I1.bind_returns _ _ _ h
  cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b3,hb3,h⟩ := I1.bind_returns _ _ _ h
  cases b3 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b4,hb4,h⟩ := I1.bind_returns _ _ _ h
  cases b4 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b5,hb5,h⟩ := I1.bind_returns _ _ _ h
  cases b5 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b6,hb6,h⟩ := I1.bind_returns _ _ _ h
  cases b6 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  simp only [lift, bind_ok] at h
  obtain ⟨it,hit,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨⟨b7,it2⟩,hb7,h⟩ := I1.bind_returns _ _ _ h
  cases b7
  · change (if false = true then _ else _) = _ at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hv0 : ¬ (input.value = 0#u32) := fun hv0 => by
      simp only [hv0, ↓reduceIte] at h; cases Result.ok_injective h
    simp only [hv0, ↓reduceIte] at h
    obtain ⟨i1,hi1,h⟩ := I1.bind_returns _ _ _ h
    have hv1 : ¬ (input.value ≥ i1) := fun hv1 => by
      simp only [hv1, ↓reduceIte] at h; cases Result.ok_injective h
    simp only [hv1, ↓reduceIte] at h
    have hv2 : ¬ (input.membership.index ≥ Std.U32.wrapping_shl 1#u32 20#u32) := fun hv2 => by
      simp only [hv2, ↓reduceIte] at h; cases Result.ok_injective h
    simp only [hv2, ↓reduceIte] at h
    obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
    exact mapq_spend27 _ _ _ hr h
  · change (if true = true then _ else _) = _ at h
    simp only [↓reduceIte] at h
    cases Result.ok_injective h

theorem compile_occ27 (platform : I1.PlatformWord64)
    input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (same : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment)
    (hspend : pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable input.pair.pair_leaf
      input.pair.selected_second = ok (core.result.Result.Ok ())) :
    ∃ tr, c.trace.variant = (if tr then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧ I3.OccBank27 c tr := by
  obtain ⟨records, hr, hs, d, hd, selected⟩ := compile_selected12 input out rec chg pub anchor snapshot c h
  have flag := copy_records_flag12 input out rec chg snapshot pub.asset records hr
  have variant := compile_variant12 input out rec chg pub anchor snapshot c h
  have pair := copy_records_pair12 platform input out rec chg snapshot pub.asset records hr
  have occ := copy_records_occ27 input out rec chg snapshot pub.asset records hr
  have hv := compile_leaf27 input out rec chg pub anchor snapshot c h
  refine ⟨records.p.transfer, by rw [flag, same]; exact variant, ?_⟩
  refine I3.occ_bank27 platform c records.w records.p records.p.transfer hs input.pair.pair_leaf hv occ.1 occ.2
    pair.1 ?_ rfl ?_
  · have hb := pair.2.1
    cases hss : input.pair.selected_second
    · left; rw [hb, hss]; rfl
    · right; exact spend_facts27 _ _ hspend hss
  · intro htr
    have hsome : core.option.Option.is_some pub.recipient_commitment = true := by rw [← same, ← flag]; exact htr
    cases hrc : pub.recipient_commitment with
    | none => rw [hrc] at hsome; simp [core.option.Option.is_some] at hsome
    | some ex =>
      obtain ⟨records', hr', ch, hch, hcan, hnz⟩ := compile_two27 platform input out rec chg pub anchor snapshot c ex h hrc
      have e : records' = records := Result.ok_injective (hr'.symm.trans hr)
      subst e
      exact ⟨ch, hch, hcan, hnz⟩

theorem transfer_entry27 p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ pub anchor, compile_forest_from_copies w.input w.recipient.value (some w.recipient) w.change pub anchor s = ok (.Ok c) ∧
      core.option.Option.is_some pub.recipient_commitment = true ∧
      pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable w.input.pair.pair_leaf
        w.input.pair.selected_second = ok (core.result.Result.Ok ()) := by
  unfold compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr,hcfr,h⟩ := I1.bind_returns _ _ _ h
  rcases r with ru | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
    cases Result.ok_injective hcfr
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
  cases Result.ok_injective hcfr
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr1,hcfr1,h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
    cases Result.ok_injective hcfr1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
  cases Result.ok_injective hcfr1
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr3,hcfr3,h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with r3u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
    cases Result.ok_injective hcfr3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
  cases Result.ok_injective hcfr3
  obtain ⟨pv,hpv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr4,hcfr4,h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with r4u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
    cases Result.ok_injective hcfr4
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
  cases Result.ok_injective hcfr4
  cases r4u
  have hspend := validate_common_spend27 _ _ _ _ _ _ _ _ hr4
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨o,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨fee_sum,_,h⟩ := I1.bind_returns _ _ _ h
  have hw0 : ¬ (w.recipient.value = 0#u32) := fun hw0 => by
    simp only [hw0, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw0, ↓reduceIte] at h
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  have hw1 : ¬ (w.recipient.value ≥ i) := fun hw1 => by
    simp only [hw1, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw1, ↓reduceIte] at h
  have hw2 : ¬ (w.change.value ≥ i) := fun hw2 => by
    simp only [hw2, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw2, ↓reduceIte] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · cases Result.ok_injective h
    · exact ⟨_, _, h, rfl, hspend⟩


theorem withdrawal_entry27 p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ pub anchor, compile_forest_from_copies w.input p.amount none w.change pub anchor s = ok (.Ok c) ∧
      pub.recipient_commitment = none ∧
      pair_tree_profile.PoolV1PairLeafWitnessV1.require_selected_spendable w.input.pair.pair_leaf
        w.input.pair.selected_second = ok (core.result.Result.Ok ()) := by
  unfold compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 at h
  obtain ⟨r,hr,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr,hcfr,h⟩ := I1.bind_returns _ _ _ h
  rcases r with ru | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
    cases Result.ok_injective hcfr
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr
  cases Result.ok_injective hcfr
  obtain ⟨r1,hr1,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr1,hcfr1,h⟩ := I1.bind_returns _ _ _ h
  rcases r1 with val | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
    cases Result.ok_injective hcfr1
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr1
  cases Result.ok_injective hcfr1
  obtain ⟨r2,hr2,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r3,hr3,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr3,hcfr3,h⟩ := I1.bind_returns _ _ _ h
  rcases r3 with r3u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
    cases Result.ok_injective hcfr3
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr3
  cases Result.ok_injective hcfr3
  obtain ⟨pv,hpv,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨r4,hr4,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cfr4,hcfr4,h⟩ := I1.bind_returns _ _ _ h
  rcases r4 with r4u | e
  swap
  · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
    cases Result.ok_injective hcfr4
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h
  simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcfr4
  cases Result.ok_injective hcfr4
  cases r4u
  have hspend := validate_common_spend27 _ _ _ _ _ _ _ _ hr4
  obtain ⟨b,hb,h⟩ := I1.bind_returns _ _ _ h
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨b1,hb1,h⟩ := I1.bind_returns _ _ _ h
  cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try (cases Result.ok_injective h)
  obtain ⟨o,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨fee_sum,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  have hw2 : ¬ (w.change.value ≥ i) := fun hw2 => by
    simp only [hw2, ↓reduceIte] at h; cases Result.ok_injective h
  simp only [hw2, ↓reduceIte] at h
  cases fee_sum with
  | none =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry, ↓reduceIte, Result.ok.injEq, reduceCtorEq] at h
  | some total =>
    simp only [bind_tc_eq, bind_ok, Aeneas.Std.uncurry] at h
    split at h
    · cases Result.ok_injective h
    · exact ⟨_, _, h, rfl, hspend⟩

theorem transfer_occ27 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_private_transfer_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ tr, c.trace.variant = (if tr then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧ I3.OccBank27 c tr := by
  obtain ⟨pub, anchor, hf, hs, hspend⟩ := transfer_entry27 p w ctx s c h
  exact compile_occ27 platform _ _ _ _ _ _ _ c hf (by rw [hs]; rfl) hspend

theorem withdrawal_occ27 (platform : I1.PlatformWord64) p w ctx s c
    (h : compile_pool_v1_pair_forest_withdrawal_merged_c1_v1 p w ctx s = ok (.Ok c)) :
    ∃ tr, c.trace.variant = (if tr then pair_trace.PoolV1PairTraceVariantV1.PrivateTransfer
      else pair_trace.PoolV1PairTraceVariantV1.Withdrawal) ∧ I3.OccBank27 c tr := by
  obtain ⟨pub, anchor, hf, hs, hspend⟩ := withdrawal_entry27 p w ctx s c h
  exact compile_occ27 platform _ _ _ _ _ _ _ c hf (by rw [hs]; rfl) hspend

#print axioms transfer_entry27
#print axioms withdrawal_entry27
#print axioms transfer_occ27
#print axioms withdrawal_occ27
end I2
