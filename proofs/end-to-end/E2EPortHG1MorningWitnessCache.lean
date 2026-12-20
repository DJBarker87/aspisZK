import E2EPortHG1MorningSharedRecovery

/-! Recover the exact event-local witness from the original replay cache. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.WitnessCache

open Aeneas Aeneas.Std
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2 AspisRefine.Payment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.CausalFirstHitUnionBound
open AspisV8R19.OracleProgramOps (eval_bind)
open AspisBlitzRustCampW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.Close AspisE2E.NativeJoin AspisE2E.CostK AspisE2E.CampaignConservation AspisE2E.OracleRow
open AspisE2E.UtxoConservation AspisE2E.PortH.Night.Cost
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.GhostReplay
open AspisE2E.PortH.G1.NoteOwnerCollision AspisE2E.PortH.G1.SharedRecovery

attribute [local instance] Classical.propDecidable

/-- Use the whole record, including its cumulative log. The cache holds
one slot per original position and keeps a missing witness as none. -/
def lookup (r : CampaignSubmission) : List CampaignSubmission → RecoveryCache → Option SpendWitness
  | head :: tail, entry :: rest =>
      if r = head then entry.1.bind Prod.snd else lookup r tail rest
  | _, _ => none

theorem lookup_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) {runs : List CampaignSubmission}
    {cache : RecoveryCache} (aligned : List.Forall₂ (CacheMatches D d coins) runs cache)
    (r : CampaignSubmission) (member : r ∈ runs) :
    lookup r runs cache = if r.reply then (extractOut D d r coins).map toSW else none := by
  induction aligned with
  | nil => cases member
  | @cons head entry tail rest one more ih =>
      by_cases equal : r = head
      · subst r
        simp only [lookup, ite_true]
        exact one
      · have remaining : r ∈ tail := (List.mem_cons.mp member).resolve_left equal
        simp only [lookup, ite_eq_right equal]
        exact ih remaining

/-- Given the recorded occurrence index, the reader uses only list
lookup and the cached result. It also handles an absent position. -/
def readAt (cache : RecoveryCache) (i : Nat) : Option SpendWitness :=
  cache[i]?.bind fun entry => entry.1.bind Prod.snd

private theorem readAt_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (coins : GSConcreteByteDecoderBank.RawCoins) {runs : List CampaignSubmission}
    {cache : RecoveryCache} (aligned : List.Forall₂ (CacheMatches D d coins) runs cache)
    (i : Nat) (r : CampaignSubmission) (found : runs[i]? = some r) :
    readAt cache i = if r.reply then (extractOut D d r coins).map toSW else none := by
  induction aligned generalizing i with
  | nil => cases found
  | @cons head entry tail rest one more ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at found
          subst r
          exact one
      | succ i => exact ih i found

/-- Use the exact same serving-record selection as the adopted event.
Reading its cached answer issues no SHA or Poseidon2 calls. -/
def pointFromCache (H : Bytes → State) (runs : List CampaignSubmission)
    (cache : RecoveryCache) : Option LedgerEvent → Option SpendWitness
  | some (.terminal _ pub) =>
      if h : ∃ r ∈ runs, Serves H pub r then lookup (Classical.choose h) runs cache else none
  | _ => none

/-- Every serving choice has an exact positional lookup in the retained
tape. An equal duplicate record gives the same cached result at any of
its positions. No comparison or query is part of reading that slot. -/
theorem pointFromCache_has_position (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample)
    (cache : RecoveryCache)
    (aligned : List.Forall₂ (CacheMatches D d sample.2) (campaignRunsV D d adv k sample.1) cache)
    (lane : Fin 8) (pub : R0P.Public M31)
    (present : ∃ r ∈ campaignRunsV D d adv k sample.1, Serves sample.1 pub r) :
    ∃ i, (campaignRunsV D d adv k sample.1)[i]? = some (Classical.choose present) ∧
      readAt cache i =
        pointFromCache sample.1 (campaignRunsV D d adv k sample.1) cache (some (.terminal lane pub)) := by
  let r := Classical.choose present
  have member := (Classical.choose_spec present).1
  obtain ⟨i, within, atIndex⟩ := List.mem_iff_getElem.mp member
  have found : (campaignRunsV D d adv k sample.1)[i]? = some r :=
    (List.getElem?_eq_getElem within).trans (congrArg some atIndex)
  refine ⟨i, found, ?_⟩
  simp only [pointFromCache, dite_eq_left present]
  change readAt cache i = lookup r (campaignRunsV D d adv k sample.1) cache
  exact (readAt_exact D d sample.2 aligned i r found).trans (lookup_exact D d sample.2 aligned r member).symm

private theorem serving_accepts (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (H : Bytes → State)
    (r : CampaignSubmission) (member : r ∈ campaignRunsV D d adv k H)
    {pub : R0P.Public M31} (serves : Serves H pub r) : r.reply = true := by
  obtain ⟨_, _, request⟩ := serves
  obtain ⟨_, bytes, _, _, stage⟩ := request
  exact (campaignRunsV_reply D d adv k H r member).trans
    (stage2_entry_ok_rustVerdict_true D d contract H r.context bytes stage).1

/-- Exact equality with the original singleton-ledger selector, including
no serving record and an accepted occurrence whose extraction is absent. -/
theorem pointFromCache_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample)
    (cache : RecoveryCache)
    (aligned : List.Forall₂ (CacheMatches D d sample.2) (campaignRunsV D d adv k sample.1) cache)
    (e : Option LedgerEvent) :
    pointFromCache sample.1 (campaignRunsV D d adv k sample.1) cache e =
      extWOf D d adv k (fun _ => e.toList) sample.1 sample.2 0 := by
  cases e with
  | none => rfl
  | some event =>
      cases event with
      | deposit => rfl
      | checkpoint => rfl
      | terminal lane pub =>
          unfold pointFromCache extWOf
          dsimp only [Option.toList_some, List.getElem?_cons_zero]
          by_cases present : ∃ r ∈ campaignRunsV D d adv k sample.1, Serves sample.1 pub r
          · rw [dite_eq_left present, dite_eq_left present]
            let r := Classical.choose present
            have chosen : r ∈ campaignRunsV D d adv k sample.1 ∧ Serves sample.1 pub r :=
              Classical.choose_spec present
            have reply := serving_accepts D d contract adv k sample.1 r chosen.1 chosen.2
            change lookup r (campaignRunsV D d adv k sample.1) cache =
              (extractOut D d r sample.2).map toSW
            exact (lookup_exact D d sample.2 aligned r chosen.1).trans (ite_eq_left reply)
          · simp only [dite_eq_right present]

theorem pointFromCache_by_event (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample)
    (cache : RecoveryCache)
    (aligned : List.Forall₂ (CacheMatches D d sample.2) (campaignRunsV D d adv k sample.1) cache)
    (events : (Bytes → State) → List LedgerEvent) :
    (fun i => pointFromCache sample.1 (campaignRunsV D d adv k sample.1) cache (events sample.1)[i]?) =
      extWOf D d adv k events sample.1 sample.2 := by
  funext i
  rw [pointFromCache_exact D d contract adv k sample cache aligned]
  unfold extWOf
  dsimp only
  cases (events sample.1)[i]? <;> rfl

open AspisX2 AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix12
open AspisE2E.PoolLedgerRefinement AspisE2E.Verifier AspisBlitzRustEmb

/-- A projected terminal with its existing submitted-root evidence and
no original extraction failure gets a valid witness from the exact cache. -/
theorem pointFromCache_projected_terminal (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample)
    (cache : RecoveryCache)
    (aligned : List.Forall₂ (CacheMatches D d sample.2) (campaignRunsV D d adv k sample.1) cache)
    (succeeds : ¬ BadExtractV D d adv k sample.1 sample.2)
    {pool master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {ckAt : Nat → Nat → List (Fin 8 → List Digest12)} {ts : List ObservedTransaction13}
    (submitted : TerminalRootsSubmitted sample.1 pool masterBytes ts (campaignRunsV D d adv k sample.1))
    {lane : Fin 8} {pub : R0P.Public M31}
    (projected : LedgerEvent.terminal lane pub ∈ projectTxSeq pool master masterBytes ckAt ts) :
    ∃ w, pointFromCache sample.1 (campaignRunsV D d adv k sample.1) cache (some (.terminal lane pub)) =
      some w ∧ SpendRelationCore pub w := by
  obtain ⟨tx, txMem, committed, ix, infos, sg, before, after, ok, body, rootMem,
    isPool, inputs, loaded, masterMatch, publicMatch⟩ := terminal_mem_projectTxSeq projected
  obtain ⟨submittedRow, inRuns, request⟩ :=
    submitted tx txMem committed ix infos sg before after ok body rootMem isPool inputs loaded masterMatch
  have present : ∃ r ∈ campaignRunsV D d adv k sample.1, Serves sample.1 pub r :=
    ⟨submittedRow, inRuns, inputs, publicMatch.symm, request⟩
  let r := Classical.choose present
  have served : r ∈ campaignRunsV D d adv k sample.1 ∧ Serves sample.1 pub r :=
    Classical.choose_spec present
  obtain ⟨member, actualInputs, publicEq, carries⟩ := served
  have accepted := serving_accepts D d contract adv k sample.1 r member
    ⟨actualInputs, publicEq, carries⟩
  obtain ⟨_, answer, _, _, stage⟩ := id carries
  have image := (stage2_entry_ok_rustVerdict_true D d contract sample.1 r.context answer stage).2.2
  obtain ⟨w, decoded, out, parsed, valid⟩ :=
    extractOut_valid_of_not_rustFails D d (campaignRunsV D d adv k sample.1) sample.2 succeeds r member accepted
  have same := decoded_coreAgree sample.1 actualInputs r.context carries
    (callerImage d r.context) decoded image parsed
  refine ⟨toSW w, ?_, ?_⟩
  · simp only [pointFromCache, dite_eq_left present]
    change lookup r (campaignRunsV D d adv k sample.1) cache = some (toSW w)
    rw [lookup_exact D d sample.2 aligned r member, ite_eq_left accepted, out, Option.map_some]
  · rw [← publicEq]
    exact spendRelationCore_congr same (rspend_spendRelationCore decoded w valid)

structure RetainedRecovery where
  result : RecoveryHits × Nat
  runs : List CampaignSubmission
  cache : RecoveryCache

/-- The shared finder and the event-local readers consume the same
once-evaluated extractor rows. No read is added to the SHA replay. -/
def replayAndFindRetaining (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Program Bytes State (Result RetainedRecovery) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  AspisV8R19.OracleProgramOps.bind (replay model adv k [] [] []) fun runs =>
    .done (do
      let cache ← recoveryCache extractSharedPoseidon2 D coins runs
      .ok ⟨findFromCache events cache steps own, runs, cache⟩)

theorem replayAndFindRetaining_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (k : Nat) (sample : CampaignSample)
    (events : List LedgerEvent) {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    let run := eval sample.1 (replayAndFindRetaining D d adv k events sample.2 steps own)
    let original := eval sample.1 (SharedRecovery.replayAndFind D d adv k events sample.2 steps own)
    run.1 = original.1 ∧
      ∃ out, run.2 = .ok out ∧ original.2 = .ok out.result ∧
        out.runs = campaignRunsV D d adv k sample.1 ∧
        List.Forall₂ (CacheMatches D d sample.2) out.runs out.cache ∧
        (out.cache.map Prod.snd).sum ≤ 7600 * k ∧
        ∀ e, pointFromCache sample.1 out.runs out.cache e =
          extWOf D d adv k (fun _ => e.toList) sample.1 sample.2 0 := by
  obtain ⟨cache, retained, aligned, charged⟩ := recoveryCache_exact D d adv k sample
  let runs := campaignRunsV D d adv k sample.1
  let out : RetainedRecovery := ⟨findFromCache events cache steps own, runs, cache⟩
  simp only [replayAndFindRetaining, SharedRecovery.replayAndFind, eval_bind, eval, List.append_nil]
  rw [replay_campaign D d contract adv sample.1 k]
  refine ⟨trivial, out, ?_, ?_, rfl, aligned, charged, ?_⟩
  · simp only [retained, bind_ok, out, runs]
  · simp only [find, retained, bind_ok, out]
  · exact pointFromCache_exact D d contract adv k sample cache aligned

#print axioms pointFromCache_has_position
#print axioms pointFromCache_projected_terminal
#print axioms pointFromCache_exact
#print axioms replayAndFindRetaining_exact

end AspisE2E.PortH.G1.WitnessCache
