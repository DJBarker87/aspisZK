import CompilerRowDigestCells27
import CompilerRowDigestPoly27
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem bankDigest_of_words27 (c : I1.Compilation) (row : Nat) (expected : Array aspis_core.field.M31 8#usize)
    (hw : ∀ k, k < 8 → I2.bankWord9 c k row = expected[k]!) : BankDigest27 c row 0 expected false := by
  intro k hk
  have := hw k hk
  simp only [Nat.zero_add]
  rw [this]
  unfold digestExpectedField
  simp

/-- The five digest cell families that follow from a successful compile: nullifier, recipient commitment, change
commitment, global anchor and next root.  The walk rows and the carry binding are NOT covered here. -/
theorem digest_cells_five27 (mapRow : I2.StdArrayMapIdentityM31) (std : I2.StdRangeInclusiveContains)
    (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (hrec : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment)
    (sp : DigestPublic)
    (hanc : sp.anchor = pub.anchor) (hnul : sp.nullifier = pub.nullifier) (hrcp : sp.recipient = pub.recipient_commitment)
    (hchg : sp.change = pub.change_commitment) (htr : sp.transition = c.public_statement) :
    BankDigest27 c 907 0 sp.anchor false ∧ BankDigest27 c 427 0 sp.nullifier false ∧
    (∀ a, sp.recipient = some a → BankDigest27 c 475 0 a false) ∧ BankDigest27 c 523 0 sp.change false ∧
    BankDigest27 c 859 0 sp.transition.candidate_afterstate.next_root false := by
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
    refine bankDigest_of_words27 c 907 _ (fun k hk => ?_)
    rw [hanc, ← hae, e]
    exact cell k hk
  · -- nullifier
    unfold CopyRecords.nullifier at hn
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hn
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 26#usize (Or.inl rfl)
      (fun h29 => by change 26 = 29 at h29; omega) a ha
    refine bankDigest_of_words27 c 427 _ (fun k hk => ?_)
    rw [hnul, ← hne, e]
    exact cell k hk
  · -- recipient
    intro a' ha'
    obtain ⟨rcp, hrcpd, hrce⟩ := hrc a' (by rw [← hrcp]; exact ha')
    have hsome : core.option.Option.is_some pub.recipient_commitment = true := by
      rw [← hrcp, ha']; rfl
    have hT : stored.p.transfer = true := by rw [flag, hrec]; exact hsome
    unfold CopyRecords.recipient at hrcpd
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hrcpd
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 29#usize (Or.inr (Or.inl rfl))
      (fun _ => hT) a ha
    refine bankDigest_of_words27 c 475 _ (fun k hk => ?_)
    rw [← hrce, e]
    exact cell k hk
  · -- change
    unfold CopyRecords.change at hc
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ hc
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.sponge_cell27 std platform c stored.w stored.p pt hs hpt 32#usize (Or.inr (Or.inr rfl))
      (fun h29 => by change 32 = 29 at h29; omega) a ha
    refine bankDigest_of_words27 c 523 _ (fun k hk => ?_)
    rw [hchg, ← hce, e]
    exact cell k hk
  · -- next root
    unfold CopyRecords.append_root at har
    obtain ⟨a, ha, hd⟩ := I1.bind_returns _ _ _ har
    have e := I2.digest_eq27 mapRow _ _ hd
    have cell := I2.root_cell27 std platform c stored.w stored.p pt hs hpt a ha
    refine bankDigest_of_words27 c 859 _ (fun k hk => ?_)
    rw [htr, hre, e]
    exact cell k hk

#print axioms digest_cells_five27
end I3
