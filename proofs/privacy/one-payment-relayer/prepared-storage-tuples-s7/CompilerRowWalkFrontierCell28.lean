import CompilerRowWalkFrontier28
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

theorem records_new_walk28 input out rec chg snapshot asset records
    (h : CopyRecords.new input out rec chg snapshot asset = ok records) :
    records.p.next_pair_index = snapshot.next_pair_index ∧
    (∀ j, j < 20 → records.p.frontier[j]! = snapshot.frontier[j]!) ∧
    ∃ empty, pair_trace.pair_empty_roots = ok empty ∧ ∀ j, j < 20 → records.p.empty[j]! = empty[j]! := by
  unfold CopyRecords.new at h
  obtain ⟨⟨w, p⟩, hp, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact records_walk28 input out rec chg snapshot asset w p hp

/-- The frontier-side walk cell at one level: with the append bit set, the compile's bank cells at row 16(34+m)+12,
lanes 0..7, are the snapshot's frontier word for level `m`. -/
theorem walk_frontier_cell28 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1) (hpt : parts w p = ok pt)
    (snapshot : pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (hN : p.next_pair_index = snapshot.next_pair_index)
    (hf : ∀ j, j < 20 → p.frontier[j]! = snapshot.frontier[j]!) (m : Nat) (hm : m < 20)
    (hset : ¬ (U64.wrapping_shr snapshot.next_pair_index (I3.digestShiftWord m) &&& 1#u64 = 0#u64)) :
    I3.BankDigest27 c ((34 + m) * 16 + 12) 0 (snapshot.frontier[m]!) false := by
  obtain ⟨cur, sib, bit, left, right, hcur, hsib, hbit, hord, hl, _, _⟩ :=
    append_node_read28 std platform c w p pt hs hpt m hm
  have hleft := append_left_frontier28 platform p m hm cur sib bit left right hsib hbit hord (by rw [hN]; exact hset)
  refine I3.bankDigest_of_words27 c _ _ (fun k hk => ?_)
  rw [hl k hk, hleft, hf m hm]

/-- `walkFrontier` of the digest cells, from a successful compile. -/
theorem walk_frontier28 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (sp : I3.DigestPublic) (htr : sp.transition = c.public_statement) :
    ∀ m, m < 20 → ¬ I3.digestEmptyChoice sp.transition.live_snapshot m →
      I3.BankDigest27 c ((34 + m) * 16 + 12) 0 (sp.transition.live_snapshot.frontier[m]!) false := by
  obtain ⟨records, hr, _, _, _, _, _, hsnap⟩ := compile_digests27 input out rec chg pub anchor snapshot c h
  obtain ⟨stored, hstored, hs⟩ := compile_storage input out rec chg pub anchor snapshot c h
  have same : stored = records := Result.ok_injective (hstored.symm.trans (by simpa using hr))
  subst same
  obtain ⟨hN, hf, _⟩ := records_new_walk28 _ _ _ _ _ _ _ hr
  have hs' := hs
  obtain ⟨sb0,mb0,base,hraw,hbase,hws,hwm⟩ := hs'
  obtain ⟨pt, _, _, _, _, hpt, _⟩ := hraw
  intro m hm he
  rw [htr, hsnap] at he ⊢
  exact walk_frontier_cell28 std platform c stored.w stored.p pt hs hpt snapshot hN hf m hm he

#print axioms walk_frontier28
end I2
