import AspisRRKSC4Reads
import AspisRRKSW3Syntax

/-! Erased decoding at the actual pre-first-read table for ordinary nodeC rows. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 FS2.Duplex R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.TranscriptView
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local irreducible] HitMass.original AspisRR.RoundKS14.decision

 theorem erased_ordinary_decodes (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (accepted : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (collision : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (n : Nat) (hlo : 0 < n) (hhi : n < 26) (raw : Bytes)
    (first : firstCell (chainR33 (pr D) (input (canon P) H).stored H
      (input (canon P) H).statement (input (canon P) H).proof n) = some raw) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let i := input (canon P) H
    let T := tableBefore emptyTable run.1 raw
    RawFullPublicSelection.select raw T = some i.statement ∧
    ∃ own pend g, RawUnifiedDecoder.decode SelectedTranscriptParams.params
      (by norm_num [SelectedTranscriptParams.params, SelectedTranscriptParams.D])
      i.statement raw T = some (own, pend, g) ∧
      bfollow g (traceFrom run.1 raw) own pend T =
        some (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H i.statement i.proof n),
          LiteralTranscript.erase (i.proof n), (LiteralByteProtocol.protocol D).chal H i.statement i.proof n) := by
  dsimp only
  let C := canon P
  let i := input C H
  let run := eval H (HitMass.original D (decision separatedNode) C)
  let Hb : Addr SelectedTranscriptParams.L → State := fun a => H a.toBytes
  let p := SelectedTranscriptParams.params
  have hD : 5 ≤ p.D := by norm_num [p, SelectedTranscriptParams.params, SelectedTranscriptParams.D]
  have valid : ∀ j < 33, LiteralTranscript.valid j (i.proof j) :=
    AspisRR.RoundKS20.canonical_valid separatedNode D P H accepted
  let m0 : LiteralTranscript.BytesMessage := ⟨PublicInitFrame.emptyRecord,
    by norm_num [PublicInitFrame.emptyRecord, SelectedTranscriptParams.D]⟩
  let pi := UnifiedPayloadZero.proof m0 (LiteralLegacyRun.proof i.proof)
  let a := UnifiedSteps.address p hD Hb i.statement pi.1 pi.2 n
  have base : chainR33 (pr D) i.stored H i.statement i.proof n =
      (LiteralByteProtocol.protocol D).chain H i.statement i.proof n := by
    simpa only [pr, AspisRows40.Protocol.protocol] using
      (chain_first33 D (AspisRows40.Protocol.protocol D).extract i.stored H i.statement i.proof n (by omega))
  have first' : firstCell ((LiteralByteProtocol.protocol D).chain H i.statement i.proof n) = some raw := by
    rw [← base]; exact first
  rw [RWireRawLiteralDecoderCompletion.chain_firstCell_eq D H i.statement i.proof valid n (by omega)] at first'
  have ce := UnifiedPayloadZero.protocol_chain_eq p hD (fun _ _ => (none : Option Unit)) Hb i.statement
    (LiteralLegacyRun.proof i.proof) m0 n
  change LiteralLegacyRun.legacyProtocol.chain Hb i.statement pi n =
    LiteralLegacyRun.legacyProtocol.chain Hb i.statement (LiteralLegacyRun.proof i.proof) n at ce
  rw [← ce, UnifiedOrdinaryFirstCell.firstCell_eq p hD (fun _ _ => (none : Option Unit))
    Hb i.statement pi.1 pi.2 n (by omega) (by omega) (by omega)] at first'
  have rawEq : raw = a.toBytes := (Option.some.inj first').symm
  subst raw
  have length : i.statement.pubBytes.length < 2^32 := by
    have h := i.statement.initFits
    change 75 + i.statement.pubBytes.length ≤ 131072 at h
    omega
  have tag := AspisRR.RoundKSW3.accepted_tag D P H accepted
  have rd := actual_ordinary_reads D P H accepted
  dsimp only at rd
  obtain ⟨sel, own, pend, g, hd, hf⟩ := ordinary_raw_completion p hD iv i.statement length tag
    pi.1 pi.2 rfl (by rfl) H run.1 Q (FS.eval_consistent H _) budget collision n hlo hhi rfl
    rd.1 (fun j hj => rd.2 j (by omega))
  refine ⟨sel, own, pend, g, hd, ?_⟩
  dsimp only [pi, UnifiedPayloadZero.proof] at hf
  rw [UnifiedPayloadZero.transcript_eq, UnifiedPayloadZero.message_eq, UnifiedPayloadZero.challenge_eq] at hf
  have trans := UnifiedProtocol.transcript_eq p hD (fun _ _ => (none : Option Unit)) Hb i.statement
    (LiteralLegacyRun.proof i.proof) n
  rw [← trans] at hf
  have chal : UnifiedRun.challenge p hD Hb i.statement (LiteralLegacyRun.proof i.proof).1
      (LiteralLegacyRun.proof i.proof).2 n =
      LiteralLegacyRun.legacyProtocol.chal Hb i.statement (LiteralLegacyRun.proof i.proof) n := by
    symm
    exact UnifiedProtocol.chal_eq p hD (fun _ _ => (none : Option Unit)) Hb i.statement _ n
  rw [chal, ← LiteralLegacyRun.erased_transcript_eq D H i.statement i.proof valid n (by omega),
    ← LiteralLegacyRun.message_eq i.proof valid n (by omega)] at hf
  have hc : (LiteralByteProtocol.protocol D).chal H i.statement i.proof n =
      LiteralLegacyRun.legacyProtocol.chal Hb i.statement (LiteralLegacyRun.proof i.proof) n :=
    congrArg Prod.snd (LiteralLegacyRun.chain_eval_eq D H i.statement i.proof valid n (by omega))
  rw [← hc] at hf
  exact hf

#print axioms erased_ordinary_decodes
end AspisRR.RoundKSC4
end
