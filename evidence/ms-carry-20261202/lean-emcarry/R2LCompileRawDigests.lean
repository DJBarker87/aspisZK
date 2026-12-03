import CompilerRowDigestFinal27

noncomputable section
namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit true

/-- Raw-word strengthening of I3.digest_cells_five27. All reads use the same
emitted CopyRecords and bank suppliers; no absM31 injectivity is assumed. -/
theorem raw_digest_cells_five (mapRow : I2.StdArrayMapIdentityM31) (std : I2.StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (hrec : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment)
    : (∀ k, k < 8 → I2.bankWord9 c k 907 = pub.anchor[k]!) ∧
      (∀ k, k < 8 → I2.bankWord9 c k 427 = pub.nullifier[k]!) ∧
      (∀ a, pub.recipient_commitment = some a →
        ∀ k, k < 8 → I2.bankWord9 c k 475 = a[k]!) ∧
      (∀ k, k < 8 → I2.bankWord9 c k 523 = pub.change_commitment[k]!) ∧
      (∀ k, k < 8 → I2.bankWord9 c k 859 =
        c.public_statement.candidate_afterstate.next_root[k]!) := by
  obtain ⟨records, hr, ⟨nul, hn, hne⟩, ⟨cc, hc, hce⟩, hrc, ⟨an, han, hae⟩, ⟨ar, har, hre⟩, _⟩ :=
    I2.compile_digests27 input out rec chg pub anchor snapshot c h
  obtain ⟨stored, hstored, hs⟩ := I2.compile_storage input out rec chg pub anchor snapshot c h
  have same : stored = records := Result.ok_injective (hstored.symm.trans hr)
  subst same
  have hs' := hs
  obtain ⟨_, _, _, ⟨pt, _, _, _, _, hpt, _⟩, _⟩ := hs'
  have flag := I2.copy_records_flag12 input out rec chg snapshot pub.asset stored hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- anchor
    unfold CopyRecords.path_digest at han
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ han
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.anchor_cell27 std platform c stored.w stored.p pt hs hpt a ha
    intro k hk
    rw [← hae, e]
    exact cell k hk
  · -- nullifier
    unfold CopyRecords.nullifier at hn
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hn
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 26#usize (Or.inl rfl)
      (fun h29 => by change 26 = 29 at h29; omega) a ha
    intro k hk
    rw [← hne, e]
    exact cell k hk
  · -- recipient
    intro a' ha'
    obtain ⟨rcp, hrcpd, hrce⟩ := hrc a' ha'
    have hsome : core.option.Option.is_some pub.recipient_commitment = true := by
      rw [ha']; rfl
    have hT : stored.p.transfer = true := by rw [flag, hrec]; exact hsome
    unfold CopyRecords.recipient at hrcpd
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hrcpd
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 29#usize (Or.inr (Or.inl rfl))
      (fun _ => hT) a ha
    intro k hk
    rw [← hrce, e]
    exact cell k hk
  · -- change
    unfold CopyRecords.change at hc
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hc
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 32#usize (Or.inr (Or.inr rfl))
      (fun h29 => by change 32 = 29 at h29; omega) a ha
    intro k hk
    rw [← hce, e]
    exact cell k hk
  · -- next root
    unfold CopyRecords.append_root at har
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ har
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.root_cell27 std platform c stored.w stored.p pt hs hpt a ha
    intro k hk
    rw [hre, e]
    exact cell k hk


#print axioms raw_digest_cells_five
end PTOP.R2L.Compile
end
