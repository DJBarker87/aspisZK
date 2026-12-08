import SimConsBound
import RplB2cRun
import MultiRplLaw

/-! # AspisRRPfMassCoin — Deterministic & probabilistic lemmas for the 117 coin-derived patches

For a publishing RPL call (`callDraw ... = .inr (some (j, pub, replay))`), the 120 patches are:
`transcriptLogX x pub' tc ++ headReadsX x v.variant dig nonce tr' ++ topPatches tr'`.

This module proves:
1. `transcriptLogX_replacePublication`: `transcriptLogX x (replacePublication tr' pub) tc = transcriptLogX x pub tc` (`rfl`).
2. `headReadsX_execute_treeTasks`: `headReadsX` is invariant under `execute K (treeTasks pub) before`, because
   `treeTasks` writes only to `.prefixTranscript` and `.opening` slots, never `.precommit` or `.sourceBinding`.
3. `coinPatches_subset_replayLogX`: the 117 coin-derived patches are a subset of `replayLogX` (`= outputReads62`).
4. `coinPatches_disjoint_leaf_and_node`: every coin-derived patch address is disjoint from every
   `nodeAddress l r` and from every opened leaf `saltedLeafAddress` of `pub` (via `SimCons.kind_unique` and `pre_head`).
5. `coinPatches_not_nodup_implies_attemptBad`: a duplicate address inside the 117 coin-derived patches implies
   `AttemptBad` (either `Incons` when answers differ, or a collision among 117 distinct seed coordinates when answers agree).
6. `lawInd_coin_hit_le` and `lawInd_coin_dup_le`: under `MultiRpl.lawInd` with causal `(rowOf, viewOf, digOf, R_of)`,
   the coin-hit mass is at most `M * epsPProved` and the coin-duplicate mass is at most `epsCProved`, with zero `m`-dependence. -/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRR.PfMass.Coin

open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate62 PTOP.ComposeWidths35P
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Repaired AspisRR.Fixed
open HonestCall HonestCall.Rev2
open ManySpend ManySpend.FiniteLaw ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.SimFresh ManySpend.SimCons ManySpend.Rpl ManySpend.Rpl.B2c

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-! ### 1. Invariance of the 117 coin-derived patches under tree replacement -/

theorem transcriptLogX_replacePublication (x : AspisRR.Public) (tr' : TreeReader)
    (pub : PVSim.Causal.Publication) (tc : Reader40) :
    transcriptLogX x (replacePublication tr' pub) tc = transcriptLogX x pub tc := rfl

theorem treeSlot_block_ne_precommit (t : Fin 3) (l pos : Nat) :
    (treeSlot t l pos).1 ≠ .precommit := by
  fin_cases t <;> simp [treeSlot, rootValueSlots]

theorem treeSlot_block_ne_sourceBinding (t : Fin 3) (l pos : Nat) :
    (treeSlot t l pos).1 ≠ .sourceBinding := by
  fin_cases t <;> simp [treeSlot, rootValueSlots]

theorem treeTasks_target_ne_head (pub : PVSim.Causal.Publication) :
    ∀ task ∈ treeTasks pub,
      task.target ≠ (.precommit, 0) ∧ task.target ≠ (.sourceBinding, 1) := by
  intro task ht
  unfold treeTasks at ht
  rcases List.mem_append.mp ht with hl | hn
  · obtain ⟨q, _, hl⟩ := List.mem_flatMap.mp hl
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨fun h => treeSlot_block_ne_precommit t 0 _ (congrArg Prod.fst h),
           fun h => treeSlot_block_ne_sourceBinding t 0 _ (congrArg Prod.fst h)⟩
  · obtain ⟨l, _, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨q, _, hn⟩ := List.mem_flatMap.mp hn
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
    exact ⟨fun h => treeSlot_block_ne_precommit t (l + 1) _ (congrArg Prod.fst h),
           fun h => treeSlot_block_ne_sourceBinding t (l + 1) _ (congrArg Prod.fst h)⟩

theorem headReadsX_execute_treeTasks (x : AspisRR.Public) (variant : PVSim.Prelude.Byte)
    (dig nonce : State) (K : Bytes → State) (pub : PVSim.Causal.Publication) (before : TreeReader) :
    headReadsX x variant dig nonce (execute K (treeTasks pub) before).1 =
      headReadsX x variant dig nonce before := by
  have hpre : (execute K (treeTasks pub) before).1 .precommit 0 = before .precommit 0 :=
    execute_untouched K (treeTasks pub) before (.precommit, 0)
      (fun task ht => (treeTasks_target_ne_head pub task ht).1)
  have hsb : (execute K (treeTasks pub) before).1 .sourceBinding 1 = before .sourceBinding 1 :=
    execute_untouched K (treeTasks pub) before (.sourceBinding, 1)
      (fun task ht => (treeTasks_target_ne_head pub task ht).2)
  simp only [headReadsX, hpre, hsb]

theorem coinPatches_subset_replayLogX (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (variant : PVSim.Prelude.Byte) (dig nonce : State) (tc : Reader40) (before : TreeReader) :
    ∀ z ∈ transcriptLogX x pub tc ++ headReadsX x variant dig nonce before,
      z ∈ replayLogX x pub variant dig nonce tc before := by
  intro z hz
  unfold replayLogX
  rcases List.mem_append.mp hz with ht | hh
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ht))
  · exact List.mem_append_right _ hh

/-! ### 2. Domain separation of the 117 coin-derived patches from leaf and node addresses -/

private theorem nonTree_kind_ne_tree (k : Kind35)
    (hk : k = .semanticStart ∨ k = .openingStart ∨ k = .squeeze ∨ k = .advance ∨
      k = .binding ∨ (∃ r, k = semanticKind35 r) ∨ (∃ r, k = openingKind35 r)) :
    k ≠ .c1 ∧ k ≠ .c2 ∧ k ≠ .folded ∧ k ≠ .parent := by
  rcases hk with rfl | rfl | rfl | rfl | rfl | ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide⟩
  · unfold semanticKind35; split_ifs <;> exact ⟨by decide, by decide, by decide, by decide⟩
  · unfold openingKind35; split_ifs <;> exact ⟨by decide, by decide, by decide, by decide⟩

private theorem transcript_kind_nonTree (x : AspisRR.Public) (gp : GamePublication)
    (swidth : ∀ r < 27, (semanticPayload10 gp r).2.length = semanticPayloadWidth35 r)
    (owidth : ∀ r, 27 ≤ r → r ≤ 31 → (gp.payload10 r).length = openingPayloadWidth35 r)
    (hacc : ∃ ps s, (scanner10 gp).outcome = .accepted ps s) :
    ∀ z ∈ transcriptReads10 x gp,
      ∃ k : Kind35, Good k ∧ Shape35 x.pubBytes.length k z.1 ∧
        (k ≠ .c1 ∧ k ≠ .c2 ∧ k ≠ .folded ∧ k ≠ .parent) := by
  intro z hz
  unfold transcriptReads10 at hz
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range,
    List.mem_range'_1] at hz
  rcases hz with ((((hz | ⟨r, hr, hz⟩) | hz) | ⟨r, hr, hz⟩) | hz) | hz
  · subst hz
    exact ⟨.semanticStart, ⟨by decide, by decide⟩, semantic_start_shape35 x _,
      nonTree_kind_ne_tree _ (Or.inl rfl)⟩
  · simp only [semanticRow10, Row4.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ⟨semanticKind35 r, good_sem r, semantic_shape35 _ _ r _ _ hr (swidth r hr),
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))))⟩
    · exact ⟨.squeeze, ⟨by decide, by decide⟩, squeeze_shape35 _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.advance, ⟨by decide, by decide⟩, advance_shape35 _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · subst hz
    exact ⟨.openingStart, ⟨by decide, by decide⟩, opening_start_shape35 _ _ _,
      nonTree_kind_ne_tree _ (Or.inr (Or.inl rfl))⟩
  · simp only [openingRow10, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ⟨openingKind35 r, good_open r,
        source_opening_shape35 _ _ r _ hr.1 (by omega) (owidth r hr.1 (by omega)),
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, rfl⟩))))))⟩
    · exact ⟨.squeeze, ⟨by decide, by decide⟩, osq_shape _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.advance, ⟨by decide, by decide⟩, oadv_shape _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · simp only [scanner10, QueryReceipt5.reads, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_range] at hz
    rcases hz with hz | ⟨pr, ⟨b, _, rfl⟩, hz⟩
    · subst hz
      exact ⟨openingKind35 31, good_open 31,
        source_opening_shape35 _ _ 31 _ (by norm_num) (by norm_num) (owidth 31 (by norm_num) (by norm_num)),
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨31, rfl⟩))))))⟩
    · simp only [scannerPair10, Pair5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with hz | hz <;> subst hz
      · exact ⟨.squeeze, ⟨by decide, by decide⟩, osq_shape _ _,
          nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨.advance, ⟨by decide, by decide⟩, oadv_shape _ _,
          nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
  · obtain ⟨ps, s, hs⟩ := hacc
    simp only [rhoRow10, hs, Block5.reads, List.mem_cons, List.mem_nil_iff, or_false] at hz
    rcases hz with hz | hz | hz <;> subst hz
    · exact ⟨openingKind35 32, good_open 32,
        source_opening_shape35 _ _ 32 _ (by norm_num) (by norm_num) (by simp [openingPayloadWidth35]),
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨32, rfl⟩))))))⟩
    · exact ⟨.squeeze, ⟨by decide, by decide⟩, osq_shape _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact ⟨.advance, ⟨by decide, by decide⟩, oadv_shape _ _,
        nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

private theorem precommit_ne_node (p : Bytes) (v : Fin 256) (d n l r : State) :
    (ExtraFrame.precommit p v d n).address ≠ nodeAddress l r := by
  intro heq
  have h1 := pre_head p v d n
  rw [heq] at h1
  have h2 : (nodeAddress l r)[0]? = some 0x12 := rfl
  rw [h2] at h1
  cases h1

private theorem precommit_ne_leaf (p : Bytes) (v : Fin 256) (d n : State)
    (tag : Fin 256) (payload : Bytes) (salt : State) :
    (ExtraFrame.precommit p v d n).address ≠ saltedLeafAddress tag payload salt := by
  intro heq
  have h1 := pre_head p v d n
  rw [heq] at h1
  have h2 : (saltedLeafAddress tag payload salt)[0]? = some 0x10 := rfl
  rw [h2] at h1
  cases h1

/-! ### 3. Distinctness of the 117 answer coordinates in `transcriptLogX ++ headReadsX` -/

private theorem range_flatMap_triple {α : Type} (f : Nat → α) :
    ∀ n : Nat,
      ((List.range n).flatMap fun r => [f (1 + 3 * r), f (2 + 3 * r), f (3 + 3 * r)]) =
        (List.range' 1 (3 * n)).map f := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    have hmul : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [hmul, ← List.range'_append, List.map_append]
    congr 1
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, one_mul]
    have e2 : 1 + 3 * n + 1 = 2 + 3 * n := by omega
    have e3 : 2 + 3 * n + 1 = 3 + 3 * n := by omega
    rw [e2, e3]

private theorem range_flatMap_pair {α : Type} (f : Nat → α) :
    ∀ n : Nat,
      ((List.range n).flatMap fun i => [f (96 + 2 * i), f (97 + 2 * i)]) =
        (List.range' 96 (2 * n)).map f := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    have hmul : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [hmul, ← List.range'_append, List.map_append]
    congr 1
    simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, one_mul]
    have e2 : 96 + 2 * n + 1 = 97 + 2 * n := by omega
    rw [e2]

theorem transcriptReads10_map_snd (x : AspisRR.Public) (gp : GamePublication) :
    (transcriptReads10 x gp).map Prod.snd = (List.range 115).map gp.answer10 := by
  have hsem :
      ((List.range 27).flatMap (fun r => (semanticRow10 gp r).reads x)).map Prod.snd =
        (List.range' 1 81).map gp.answer10 := by
    rw [List.map_flatMap]
    simpa only [semanticRow10, Row4.reads, List.map_cons, List.map_nil] using
      range_flatMap_triple gp.answer10 27
  have hopen :
      ((List.range' 27 4).flatMap (fun r => (openingRow10 gp r).reads)).map Prod.snd =
        (List.range' 83 12).map gp.answer10 := by
    simp only [List.range'_succ, List.range'_zero, List.flatMap_cons, List.flatMap_nil,
      openingRow10, Block5.reads, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  have hscan :
      (scanner10 gp).reads.map Prod.snd = (List.range' 95 17).map gp.answer10 := by
    simp only [scanner10, QueryReceipt5.reads, List.map_cons, List.map_flatMap, List.flatMap_map,
      scannerPair10, Pair5.reads, List.map_nil]
    have hp := range_flatMap_pair gp.answer10 8
    rw [show (17 : Nat) = 1 + 16 by rfl, List.range'_succ, List.map_cons]
    exact congrArg (List.cons (gp.answer10 95)) hp
  have hrho : (rhoRow10 gp).reads.map Prod.snd = (List.range' 112 3).map gp.answer10 := by
    simp only [rhoRow10, Block5.reads, List.map_cons, List.map_nil, List.range'_succ, List.range'_zero]
  have hr115 : List.range 115 =
      [0] ++ List.range' 1 81 ++ [82] ++ List.range' 83 12 ++ List.range' 95 17 ++ List.range' 112 3 := by
    rw [List.range_eq_range']
    have h1 : List.range' 0 115 = List.range' 0 1 ++ List.range' 1 114 := by
      simpa using (List.range'_append (s := 0) (m := 1) (n := 114)).symm
    have h2 : List.range' 1 114 = List.range' 1 81 ++ List.range' 82 33 := by
      simpa using (List.range'_append (s := 1) (m := 81) (n := 33)).symm
    have h3 : List.range' 82 33 = List.range' 82 1 ++ List.range' 83 32 := by
      simpa using (List.range'_append (s := 82) (m := 1) (n := 32)).symm
    have h4 : List.range' 83 32 = List.range' 83 12 ++ List.range' 95 20 := by
      simpa using (List.range'_append (s := 83) (m := 12) (n := 20)).symm
    have h5 : List.range' 95 20 = List.range' 95 17 ++ List.range' 112 3 := by
      simpa using (List.range'_append (s := 95) (m := 17) (n := 3)).symm
    rw [h1, h2, h3, h4, h5]
    simp [List.append_assoc]
  unfold transcriptReads10
  simp only [List.map_append, List.map_singleton, hsem, hopen, hscan, hrho, hr115,
    List.append_assoc]

private def coinKeyAt (idx : Fin 117) : Key :=
  if idx.val < 115 then .inl idx.val
  else if idx.val = 115 then .inr (.precommit, 0)
  else .inr (.sourceBinding, 1)

private theorem coinKeyAt_inj : Function.Injective coinKeyAt := by
  intro i j hij
  unfold coinKeyAt at hij
  split_ifs at hij <;> (try cases hij) <;>
    exact Fin.ext (by
      have := i.isLt; have := j.isLt
      first | omega | (have := Sum.inl.inj hij; omega))

private theorem coinKeyAt_ok (qs : List Nat) (idx : Fin 117) : KeyOK qs (coinKeyAt idx) := by
  unfold coinKeyAt
  split_ifs with h1 h2
  · exact h1
  · show (Block33.precommit, 0) ∈ fullPublicationSlots qs
    unfold fullPublicationSlots publicReplaySlots
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [headSlots]))
  · show (Block33.sourceBinding, 1) ∈ fullPublicationSlots qs
    unfold fullPublicationSlots publicReplaySlots
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [headSlots]))

private theorem coinPatches_map_snd_eq (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (variant : PVSim.Prelude.Byte) (dig nonce : State) (tc : Reader40) (before : TreeReader) :
    ((transcriptLogX x pub tc ++ headReadsX x variant dig nonce before).map Prod.snd) =
      (List.finRange 117).map (fun idx => valOf tc before (coinKeyAt idx)) := by
  have h1 : (transcriptLogX x pub tc).map Prod.snd =
      (List.range 115).map (fun i => valOf tc before (.inl i)) := by
    unfold transcriptLogX
    rw [transcriptReads10_map_snd]
    apply List.map_congr_left
    intro i hi
    exact answer_eq pub tc i (List.mem_range.mp hi)
  have h2 : (headReadsX x variant dig nonce before).map Prod.snd =
      [valOf tc before (.inr (.precommit, 0)), valOf tc before (.inr (.sourceBinding, 1))] := rfl
  rw [List.map_append, h1, h2]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi117 : i < 117 := by simpa using hi2
    rw [List.getElem_map, List.getElem_finRange]
    simp only [Fin.cast_mk]
    by_cases hlt : i < 115
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_range]
      simp [coinKeyAt, hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      have hlen : ((List.range 115).map (fun i => valOf tc before (.inl i))).length = 115 := by simp
      simp only [hlen]
      by_cases h115 : i = 115
      · subst h115; simp [coinKeyAt]
      · have h116 : i = 116 := by omega
        subst h116; simp [coinKeyAt]

private theorem not_nodup_fst_split {α β : Type} (l : List (α × β))
    (h : ¬ (l.map Prod.fst).Nodup) :
    (∃ e ∈ l, ∃ f ∈ l, e.1 = f.1 ∧ e.2 ≠ f.2) ∨
      ∃ (i j : Fin l.length), i ≠ j ∧ (l[i.val]).2 = (l[j.val]).2 := by
  by_contra hnone
  apply h
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hi : i.val < l.length := by simpa using i.isLt
  have hj : j.val < l.length := by simpa using j.isLt
  have hfst : (l[i.val]'hi).1 = (l[j.val]'hj).1 := by simpa only [List.getElem_map] using hij
  by_cases hsnd : (l[i.val]'hi).2 = (l[j.val]'hj).2
  · exact hnone (Or.inr ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, fun e => hne (Fin.ext (by simpa using congrArg Fin.val e)), hsnd⟩)
  · exact hnone (Or.inl ⟨l[i.val]'hi, List.getElem_mem hi, l[j.val]'hj, List.getElem_mem hj, hfst, hsnd⟩)

/-! ### 4. Combined per-attempt / per-call coin-patch theorem -/

private theorem public_coinPatches_facts {F E : Type} [Field F] [Field E]
    (gq : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (rep : _root_.Equiv Q4 F) (ext : _root_.Equiv E5 E)
    (v : PublicView) (dig nonce : State)
    (t : ReplayTC → State)
    (trv : PublicTR (decodePublic40 (publicTCReader t)).queries → State)
    (Dd : Full F E 10 64 22) (hacc : accepted40 (publicTCReader t) = true) :
    let tc := publicTCReader t
    let qs := (decodePublic40 tc).queries
    let before := finiteReader (publicTRPositions qs) trv
    let pub := pubOf50 gq rep ext qs before Dd
    let replay := replayLogX v.publicInput pub v.variant dig nonce tc before
    let C := transcriptLogX v.publicInput pub tc ++ headReadsX v.publicInput v.variant dig nonce before
    (∀ z ∈ C, z ∈ replay) ∧
    (∀ z ∈ C, (∀ l r : State, z.1 ≠ nodeAddress l r) ∧
      (∀ q ∈ pub.openings, ∀ t' : Fin 3,
        z.1 ≠ saltedLeafAddress (opening q t').leaf.tag (opening q t').leaf.payload (opening q t').leaf.salt)) ∧
    (¬ (C.map Prod.fst).Nodup →
      SeedBad qs t trv (stateAt56 (ExtraFrame.precommit v.publicInput.pubBytes v.variant dig nonce).address 0)) := by
  intro tc qs before pub replay C
  have hsub : ∀ z ∈ C, z ∈ replay :=
    coinPatches_subset_replayLogX v.publicInput pub v.variant dig nonce tc before
  refine ⟨hsub, ?_, ?_⟩
  · intro z hz
    have hshape_z :
        z.1 = (ExtraFrame.precommit v.publicInput.pubBytes v.variant dig nonce).address ∨
        ∃ k0 : Kind35, Good k0 ∧ Shape35 v.publicInput.pubBytes.length k0 z.1 ∧
          (k0 ≠ .c1 ∧ k0 ≠ .c2 ∧ k0 ≠ .folded ∧ k0 ≠ .parent) := by
      rcases List.mem_append.mp hz with ht | hh
      · right
        exact transcript_kind_nonTree v.publicInput
          ⟨pub, transcriptAnswersX tc⟩
          (sem_widths gq rep ext qs before Dd _)
          (open_widths gq rep ext qs before Dd _)
          (by rw [scanner_outcome]; exact accepted_some tc hacc) z ht
      · simp only [headReadsX, List.mem_cons, List.mem_nil_iff, or_false] at hh
        rcases hh with rfl | rfl
        · exact Or.inl rfl
        · right
          exact ⟨.binding, ⟨by decide, by decide⟩, binding_shape _ _ _ _,
            nonTree_kind_ne_tree _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩
    constructor
    · intro l r heq
      rcases hshape_z with hpre | ⟨k0, gk0, sk0, _, _, _, hne_par⟩
      · exact precommit_ne_node _ _ _ _ l r (hpre.symm.trans heq)
      · have hpar := parent_shape35 v.publicInput.pubBytes.length l r
        rw [← heq] at hpar
        exact hne_par (kind_unique _ k0 .parent z.1 gk0 ⟨by decide, by decide⟩ sk0 hpar)
    · intro q hq t' heq
      rcases hshape_z with hpre | ⟨k0, gk0, sk0, hne_c1, hne_c2, hne_f, _⟩
      · exact precommit_ne_leaf _ _ _ _ _ _ _ (hpre.symm.trans heq)
      · simp only [pub, pubOf50, openingsOf50] at hq
        obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp hq
        have hop0 : ∀ q : QueryOpening8, opening q 0 = q.c1 := fun _ => if_pos rfl
        have hop1 : ∀ q : QueryOpening8, opening q 1 = q.c2 := fun _ => by unfold opening; rw [if_neg (by decide), if_pos rfl]
        have hop2 : ∀ q : QueryOpening8, opening q 2 = q.folded := fun _ => by unfold opening; rw [if_neg (by decide), if_neg (by decide)]
        have ht_cases : t' = 0 ∨ t' = 1 ∨ t' = 2 := by
          have := t'.isLt; rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
          · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
            · exact Or.inl (Fin.ext (by omega))
            · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases ht_cases with rfl | rfl | rfl
        · have hs : Shape35 v.publicInput.pubBytes.length .c1 z.1 := by
            rw [heq, hop0]
            exact leaf_shape35 _ .c1 _ _ (Or.inl rfl) (by rw [c1_width]; rfl)
          exact hne_c1 (kind_unique _ k0 .c1 z.1 gk0 ⟨by decide, by decide⟩ sk0 hs)
        · have hs : Shape35 v.publicInput.pubBytes.length .c2 z.1 := by
            rw [heq, hop1]
            exact leaf_shape35 _ .c2 _ _ (Or.inr (Or.inl rfl)) (by rw [c2_width]; rfl)
          exact hne_c2 (kind_unique _ k0 .c2 z.1 gk0 ⟨by decide, by decide⟩ sk0 hs)
        · have hs : Shape35 v.publicInput.pubBytes.length .folded z.1 := by
            rw [heq, hop2]
            exact leaf_shape35 _ .folded _ _ (Or.inr (Or.inr rfl)) (by rw [opening_encoder_width35]; rfl)
          exact hne_f (kind_unique _ k0 .folded z.1 gk0 ⟨by decide, by decide⟩ sk0 hs)
  · intro hnd
    rcases not_nodup_fst_split C hnd with ⟨e, he, f, hf, haddr, hans⟩ | ⟨i1, i2, hne, hsnd⟩
    · exact public_incons gq rep ext v dig nonce t trv Dd hacc
        ⟨e, hsub e he, f, hsub f hf, haddr, hans⟩
    · have hlenC : C.length = 117 := by
        simp only [C, List.length_append, transcriptLogX_length, headReadsX, List.length_cons, List.length_nil]
      let j1 : Fin 117 := ⟨i1.val, hlenC ▸ i1.isLt⟩
      let j2 : Fin 117 := ⟨i2.val, hlenC ▸ i2.isLt⟩
      have hjne : j1 ≠ j2 := fun e => hne (Fin.ext (congrArg Fin.val e))
      have hmap := coinPatches_map_snd_eq v.publicInput pub v.variant dig nonce tc before
      have hj1_lt : i1.val < (List.finRange 117).length := by rw [List.length_finRange]; exact j1.isLt
      have hj2_lt : i2.val < (List.finRange 117).length := by rw [List.length_finRange]; exact j2.isLt
      have hval1 : (C[i1.val]).2 = valOf tc before (coinKeyAt j1) := by
        have hget := congrArg (fun l => l[i1.val]?) hmap
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i1.isLt,
          List.getElem?_eq_getElem hj1_lt] at hget
        simp only [List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.some.injEq] at hget
        exact hget
      have hval2 : (C[i2.val]).2 = valOf tc before (coinKeyAt j2) := by
        have hget := congrArg (fun l => l[i2.val]?) hmap
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i2.isLt,
          List.getElem?_eq_getElem hj2_lt] at hget
        simp only [List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.some.injEq] at hget
        exact hget
      have hveq : valOf tc before (coinKeyAt j1) = valOf tc before (coinKeyAt j2) :=
        hval1.symm.trans (hsnd.trans hval2)
      left
      refine ⟨coordOf qs (coinKeyAt j1) (coinKeyAt_ok qs j1),
        coordOf qs (coinKeyAt j2) (coinKeyAt_ok qs j2), ?_, ?_⟩
      · intro heq
        exact hjne (coinKeyAt_inj (coord_inj qs _ _ _ _ heq))
      · rw [← coord_val t qs trv _ (coinKeyAt_ok qs j1),
            ← coord_val t qs trv _ (coinKeyAt_ok qs j2)]
        exact hveq

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

theorem attemptDraw_coinPatches_facts (v : PublicView) (pc : PC50) (dig : State) (k : Nat)
    (seed : AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (o : PVSim.Causal.Publication × List (Bytes × State))
    (h : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id k seed = .inr (some o)) :
    let tc := publicTCReader seed.tc
    let qs := (decodePublic40 tc).queries
    let before := finiteReader (publicTRPositions qs) seed.tr
    let nonce := (publicCoins pc k).1
    let C := transcriptLogX v.publicInput o.1 tc ++ headReadsX v.publicInput v.variant dig nonce before
    (∀ z ∈ C, z ∈ o.2) ∧
    (∀ z ∈ C, (∀ l r : State, z.1 ≠ nodeAddress l r) ∧
      (∀ q ∈ o.1.openings, ∀ t : Fin 3,
        z.1 ≠ saltedLeafAddress (opening q t).leaf.tag (opening q t).leaf.payload (opening q t).leaf.salt)) ∧
    (¬ (C.map Prod.fst).Nodup →
      AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint seed
        (preWord v dig nonce)) := by
  unfold attemptDraw at h
  obtain ⟨hacc, y, hy⟩ := render_published _ _ _ _ _ _ _ o h
  have hacc' : accepted40 (publicTCReader seed.tc) = true := hacc
  subst hy
  exact public_coinPatches_facts g (canonicalRep22 base words tower) ext v dig (publicCoins pc k).1
    seed.tc seed.tr _ hacc'

theorem callDraw_coinPatches_facts (v : PublicView) (pc : PC50) (dig : State)
    (tape : Fin PTOP.CallLawPivot.K → AttemptSeed pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay))) :
    let tc := publicTCReader (tape j).tc
    let qs := (decodePublic40 tc).queries
    let before := finiteReader (publicTRPositions qs) (tape j).tr
    let nonce := (publicCoins pc j.val).1
    let C := transcriptLogX v.publicInput pub tc ++ headReadsX v.publicInput v.variant dig nonce before
    (∀ z ∈ C, z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape)) ∧
    (∀ z ∈ C, (∀ l r : State, z.1 ≠ nodeAddress l r) ∧
      (∀ q ∈ pub.openings, ∀ t : Fin 3,
        z.1 ≠ saltedLeafAddress (opening q t).leaf.tag (opening q t).leaf.payload (opening q t).leaf.salt)) ∧
    (¬ (C.map Prod.fst).Nodup →
      ∃ k : Fin PTOP.CallLawPivot.K,
        AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint (tape k)
          (preWord v dig (publicCoins pc k.val).1)) := by
  have hout : outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape) = replay := by
    rw [h]; rfl
  have hstep : attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id j.val (tape j) = .inr (some (pub, replay)) := by
    unfold callDraw callOutcome at h
    cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
    | none => rw [ho] at h; simp [modelOutput31] at h
    | some r =>
      rcases r with ⟨i, out⟩
      rw [ho] at h
      have hs := runRetry_at _ _ _ _ _ i out ho
      rw [Nat.zero_add] at hs
      cases out with
      | inl _ => simp [modelOutput31] at h
      | inr op =>
        cases op with
        | none => simp [modelOutput31] at h
        | some o =>
          simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact hs
  obtain ⟨h1, h2, h3⟩ := attemptDraw_coinPatches_facts pivot g base words layout tower ext terminal
    queryPoint foldPoint earlyGuard traceGuard guard4 v pc dig j.val (tape j) (pub, replay) hstep
  refine ⟨fun z hz => hout ▸ h1 z hz, h2, fun hnd => ⟨j, h3 hnd⟩⟩

/-- Expectation of `∃ k : Fin 8, AttemptBad (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k).1)`
under `seedLaw` is at most `epsCProved`, for ANY wallet law. -/
theorem seedLaw_attemptBad_exists_le (wallet : HonestCall.Law PC50) (v : PublicView) (dig : State) :
    expectation (ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal
      queryPoint foldPoint wallet)
      (fun seed => indicator (∃ k : Fin PTOP.CallLawPivot.K,
        AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) ≤
      epsCProved := by
  let SL := ManySpend.PublicCampaign.seedLaw pivot g base words layout tower ext terminal
    queryPoint foldPoint wallet
  have hk : ∀ k : Fin PTOP.CallLawPivot.K,
      expectation SL (fun seed => indicator (AttemptBad pivot g base words layout tower ext terminal
        queryPoint foldPoint (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) ≤
        attemptNumer / (Fintype.card State : ℚ) := by
    intro k
    rw [ManySpend.PublicCampaign.seedLaw_expectation]
    calc _ ≤ expectation wallet (fun _ => expectation wallet (fun _ =>
          attemptNumer / (Fintype.card State : ℚ))) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro real
          apply ManySpend.FiniteLaw.expectation_mono; intro sim
          simp only [tapeExpect_coord _ (seedExpect_const pivot g base words layout tower ext terminal
            queryPoint foldPoint) _ k (fun s => indicator (AttemptBad pivot g base words layout tower ext
              terminal queryPoint foldPoint s (preWord v dig (publicCoins sim k.val).1)))]
          exact attempt_bad_bound pivot g base words layout tower ext terminal queryPoint foldPoint _
      _ = attemptNumer / (Fintype.card State : ℚ) := by simp only [expectation_const]
  calc _ ≤ expectation SL (fun seed => ∑ k : Fin PTOP.CallLawPivot.K,
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        ManySpend.FiniteLaw.expectation_mono SL _ _ (fun seed => ind_exists_sum _)
    _ = ∑ k : Fin PTOP.CallLawPivot.K, expectation SL (fun seed =>
        indicator (AttemptBad pivot g base words layout tower ext terminal queryPoint foldPoint
          (seed.publicTape k) (preWord v dig (publicCoins seed.simCoins k.val).1))) :=
        expectation_fin_sum SL _ _
    _ ≤ ∑ _k : Fin PTOP.CallLawPivot.K, attemptNumer / (Fintype.card State : ℚ) :=
        Finset.sum_le_sum (fun k _ => hk k)
    _ = epsCProved := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold epsCProved
        have hK : (PTOP.CallLawPivot.K : ℚ) = 8 := by norm_num [PTOP.CallLawPivot.K]
        rw [hK]

end Simulator

/-! ### 5. Lifted `MultiRpl.lawInd` bounds for coin-hit and coin-duplicate events -/

section LawIndBounds
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (P : Fin m → PublicProtocol pivot F E)

private theorem ind_mono_local {p q : Prop} (h : p → q) :
    PTOP.T1AssemblyPivot.indicator p ≤ PTOP.T1AssemblyPivot.indicator q := by
  unfold PTOP.T1AssemblyPivot.indicator
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

theorem lawInd_coin_hit_le
    (D : Finset Bytes) (calls M : Nat)
    (rest : MultiCampaign.Rest P) (wallet : HonestCall.Law PC50) (hN : NonceAtom wallet)
    (owner : Fin calls)
    (rowOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → Fin m)
    (viewOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → PublicView)
    (digOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → State)
    (Rof : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → List Bytes)
    (hLen : ∀ table real simRest, (Rof table real simRest).length ≤ M)
    (E : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → Prop)
    (hE : ∀ table real simRest seed,
      let j := rowOf table real simRest
      let Pj := P j
      E table real (replaceSeed simRest owner seed) →
      ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
        Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
        (viewOf table real simRest) seed.simCoins (digOf table real simRest) id (seed.tapes j)),
        z.1 ∈ Rof table real simRest) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun real =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun sim =>
          indicator (E table real sim)))) ≤
      (M : ℚ) * epsPProved := by
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL calls
  have heps_nn : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
  have hinner : ∀ table real simRest,
      expectation SL (fun seed => indicator (E table real (replaceSeed simRest owner seed))) ≤
        (M : ℚ) * epsPProved := by
    intro table real simRest
    let j := rowOf table real simRest
    let Pj := P j
    let SLj := PublicCampaign.seedLaw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
      Pj.terminal Pj.queryPoint Pj.foldPoint wallet
    rw [MultiRpl.tableSeedLaw_embed_expectation P wallet j]
    calc expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
          expectation SLj (fun sj =>
            indicator (E table real (replaceSeed simRest owner (MultiRpl.embedSeed P j other sj)))))
        ≤ expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun _ =>
            ((Rof table real simRest).length : ℚ) * epsPProved) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro other
          calc expectation SLj (fun sj =>
                indicator (E table real (replaceSeed simRest owner (MultiRpl.embedSeed P j other sj))))
              ≤ expectation SLj (fun sj =>
                  indicator (∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj)
                    Pj.tower Pj.ext Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
                    (viewOf table real simRest) sj.simCoins (digOf table real simRest) id sj.publicTape),
                    z.1 ∈ Rof table real simRest)) := by
                apply ManySpend.FiniteLaw.expectation_mono; intro sj
                apply ind_mono_local
                intro he
                have hhit := hE table real simRest (MultiRpl.embedSeed P j other sj) he
                dsimp only [MultiRpl.embedSeed] at hhit
                rw [dif_pos rfl] at hhit
                exact hhit
            _ ≤ ((Rof table real simRest).length : ℚ) * epsPProved :=
                simFresh_raw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
                  Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4 wallet hN
                  (viewOf table real simRest) (digOf table real simRest) (Rof table real simRest)
      _ = ((Rof table real simRest).length : ℚ) * epsPProved := ManySpend.FiniteLaw.expectation_const _ _
      _ ≤ (M : ℚ) * epsPProved := by
          have hM : ((Rof table real simRest).length : ℚ) ≤ (M : ℚ) := by exact_mod_cast hLen table real simRest
          exact mul_le_mul_of_nonneg_right hM heps_nn
  calc expectation (uniformLaw (↥D → State)) (fun table =>
        expectation TL (fun real => expectation TL (fun sim => indicator (E table real sim))))
      = expectation (uniformLaw (↥D → State)) (fun table =>
          expectation TL (fun real => expectation TL (fun simRest =>
            expectation SL (fun seed => indicator (E table real (replaceSeed simRest owner seed)))))) := by
        apply congrArg (expectation (uniformLaw (↥D → State))); funext table
        apply congrArg (expectation TL); funext real
        exact tapeLaw_selected SL calls owner (fun sim => indicator (E table real sim))
    _ ≤ expectation (uniformLaw (↥D → State)) (fun _ =>
          expectation TL (fun _ => expectation TL (fun _ => (M : ℚ) * epsPProved))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro simRest
        exact hinner table real simRest
    _ = (M : ℚ) * epsPProved := by simp [ManySpend.FiniteLaw.expectation_const]

theorem lawInd_coin_dup_le
    (D : Finset Bytes) (calls : Nat)
    (rest : MultiCampaign.Rest P) (wallet : HonestCall.Law PC50)
    (owner : Fin calls)
    (rowOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → Fin m)
    (viewOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → PublicView)
    (digOf : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → State)
    (E : (↥D → State) → (Fin calls → MultiRpl.Seed P) → (Fin calls → MultiRpl.Seed P) → Prop)
    (hE : ∀ table real simRest seed,
      let j := rowOf table real simRest
      let Pj := P j
      E table real (replaceSeed simRest owner seed) →
      ∃ k : Fin PTOP.CallLawPivot.K,
        AttemptBad pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
          Pj.queryPoint Pj.foldPoint (seed.tapes j k)
          (preWord (viewOf table real simRest) (digOf table real simRest) (publicCoins seed.simCoins k.val).1)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun real =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun sim =>
          indicator (E table real sim)))) ≤
      epsCProved := by
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL calls
  have hinner : ∀ table real simRest,
      expectation SL (fun seed => indicator (E table real (replaceSeed simRest owner seed))) ≤
        epsCProved := by
    intro table real simRest
    let j := rowOf table real simRest
    let Pj := P j
    let SLj := PublicCampaign.seedLaw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
      Pj.terminal Pj.queryPoint Pj.foldPoint wallet
    rw [MultiRpl.tableSeedLaw_embed_expectation P wallet j]
    calc expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
          expectation SLj (fun sj =>
            indicator (E table real (replaceSeed simRest owner (MultiRpl.embedSeed P j other sj)))))
        ≤ expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun _ => epsCProved) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro other
          calc expectation SLj (fun sj =>
                indicator (E table real (replaceSeed simRest owner (MultiRpl.embedSeed P j other sj))))
              ≤ expectation SLj (fun sj =>
                  indicator (∃ k : Fin PTOP.CallLawPivot.K,
                    AttemptBad pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext Pj.terminal
                      Pj.queryPoint Pj.foldPoint (sj.publicTape k)
                      (preWord (viewOf table real simRest) (digOf table real simRest)
                        (publicCoins sj.simCoins k.val).1))) := by
                apply ManySpend.FiniteLaw.expectation_mono; intro sj
                apply ind_mono_local
                intro he
                have hbad := hE table real simRest (MultiRpl.embedSeed P j other sj) he
                dsimp only [MultiRpl.embedSeed] at hbad
                rw [dif_pos rfl] at hbad
                exact hbad
            _ ≤ epsCProved :=
                seedLaw_attemptBad_exists_le pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
                  Pj.terminal Pj.queryPoint Pj.foldPoint wallet
                  (viewOf table real simRest) (digOf table real simRest)
      _ = epsCProved := ManySpend.FiniteLaw.expectation_const _ _
  calc expectation (uniformLaw (↥D → State)) (fun table =>
        expectation TL (fun real => expectation TL (fun sim => indicator (E table real sim))))
      = expectation (uniformLaw (↥D → State)) (fun table =>
          expectation TL (fun real => expectation TL (fun simRest =>
            expectation SL (fun seed => indicator (E table real (replaceSeed simRest owner seed)))))) := by
        apply congrArg (expectation (uniformLaw (↥D → State))); funext table
        apply congrArg (expectation TL); funext real
        exact tapeLaw_selected SL calls owner (fun sim => indicator (E table real sim))
    _ ≤ expectation (uniformLaw (↥D → State)) (fun _ =>
          expectation TL (fun _ => expectation TL (fun _ => epsCProved))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro simRest
        exact hinner table real simRest
    _ = epsCProved := by simp [ManySpend.FiniteLaw.expectation_const]

end LawIndBounds

end AspisRR.PfMass.Coin

#check @AspisRR.PfMass.Coin.callDraw_coinPatches_facts
#check @AspisRR.PfMass.Coin.lawInd_coin_hit_le
#check @AspisRR.PfMass.Coin.lawInd_coin_dup_le
#print axioms AspisRR.PfMass.Coin.callDraw_coinPatches_facts
#print axioms AspisRR.PfMass.Coin.lawInd_coin_hit_le
#print axioms AspisRR.PfMass.Coin.lawInd_coin_dup_le
