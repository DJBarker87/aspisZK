import E2EPortHNightCampaignProjection
import E2EPortHG1MorningZeroCampaign

/-! Execute the original ghost campaign with translated Stage2 feedback. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.GhostReplay

open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha

private abbrev VerifierModel := EntryContext → Program Bytes State Bool
private abbrev Rows := List (Submission Bytes State EntryContext Bool)

/-- Ask Stage2 for feedback, while retaining precisely the model segments
used by the extractor. Stage2 queries contribute to total work but do not
enter the cumulative extractor log or the adversary's own log. -/
def replay (model : VerifierModel) (adv : Adversary Bytes State EntryContext) :
    Nat → Log Bytes State → Log Bytes State → List (EntryContext × Bool) → Program Bytes State Rows
  | 0, _, _, _ => .done []
  | n + 1, own, full, hist =>
    bind (OracleProgramRecording.record (adv own hist)) fun a =>
      bind (stage2Reads a.2) fun observed =>
        bind (OracleProgramRecording.record (model a.2)) fun v =>
          let reply := stage2Bit observed
          let full' := full ++ a.1 ++ v.1
          bind (replay model adv n (own ++ a.1) full' (hist ++ [(a.2, reply)])) fun tail =>
            .done (⟨a.2, reply, full'⟩ :: tail)

private theorem replay_shadow (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (model : VerifierModel)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (n : Nat)
    (own full : Log Bytes State) (hist : List (EntryContext × Bool)) :
    (eval H (replay model adv n own full hist)).2 = shadow model (rustVerdict H) adv H n own full hist := by
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih =>
      simp only [replay, shadow, eval_bind, OracleProgramRecording.eval_record,
        List.append_nil, stage2Reads_bit D d contract, ih, eval]

theorem replay_campaign (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (n : Nat) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    (eval H (replay model adv n [] [] [])).2 = campaignRunsV D d adv n H :=
  replay_shadow D d contract _ adv H n [] [] []

private theorem replay_query_bound (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State)
    (n : Nat) (own full : Log Bytes State) (hist : List (EntryContext × Bool)) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let feedback := withFeedback model (rustVerdict H)
    (eval H (replay model adv n own full hist)).1.length ≤
      ownReads feedback id adv H n own hist + 2696 * n := by
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  let feedback := withFeedback model (rustVerdict H)
  have reply (c : EntryContext) : (eval H (feedback c)).2 = rustVerdict H c := by
    simp only [feedback, withFeedback, eval_bind, eval]
  change (eval H (replay model adv n own full hist)).1.length ≤
    ownReads feedback id adv H n own hist + 2696 * n
  induction n generalizing own full hist with
  | zero => rfl
  | succ n ih =>
      let a := eval H (adv own hist)
      let c := a.2
      let nextOwn := own ++ a.1
      let nextFull := full ++ a.1 ++ (eval H (model c)).1
      let nextHist := hist ++ [(c, rustVerdict H c)]
      have stage := (stage2Reads_spec H c).2
      have modelBound : (eval H (model c)).1.length ≤ 1111 :=
        paddedModelF_reads AspisBlitzRustConvW15.callerFilter2 D d H c
      have tail := ih nextOwn nextFull nextHist
      simp only [replay, eval_bind, OracleProgramRecording.eval_record, List.append_nil, eval,
        List.length_append, stage2Reads_bit D d contract, ownReads, id_eq, reply]
      change a.1.length + ((eval H (stage2Reads c)).1.length +
        ((eval H (model c)).1.length + (eval H (replay model adv n nextOwn nextFull nextHist)).1.length)) ≤
        a.1.length + ownReads feedback id adv H n nextOwn nextHist + 2696 * (n + 1)
      omega

/-- The ghost reconstruction charges both issued verifier segments, plus the
adversary's calls. The original universal budget applies to this feedback. -/
theorem replay_campaign_query_bound (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (H : Bytes → State) (n Q : Nat)
    (budget : ∀ V : EntryContext → Program Bytes State Bool, ownReads V id adv H n [] [] ≤ Q) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    (eval H (replay model adv n [] [] [])).1.length ≤ Q + 2696 * n :=
  (replay_query_bound D d contract adv H n [] [] []).trans
    (Nat.add_le_add_right (budget _) _)

open Aeneas.Std AspisE2E.OracleRow AspisE2E.UtxoConservation
open AspisE2E.PortH.Night.Cost AspisE2E.PortH.G1.CountedExtraction

/-- Feed the emitted ghost tape directly to the counted Poseidon2 finder. -/
def replayAndFind (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (n : Nat)
    (events : List LedgerEvent) (coins : GSConcreteByteDecoderBank.RawCoins)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat) :
    Program Bytes State (Result (Option NotePreimage × Nat)) :=
  let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
  bind (replay model adv n [] [] []) fun rows =>
    .done (findZeroFromRows extractSharedPoseidon2 D events coins rows steps own)

theorem replayAndFind_spec (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (adv : Adversary Bytes State EntryContext) (n Q : Nat)
    (events : (Bytes → State) → List LedgerEvent)
    (sample : AspisE2E.CampaignConservation.CampaignSample)
    {sp : TerminalSpec} {V : Type} (steps : PoolSteps sp V) (own : Nat)
    (budget : ∀ W : EntryContext → Program Bytes State Bool, ownReads W id adv sample.1 n [] [] ≤ Q) :
    let run := eval sample.1 (replayAndFind D d adv n (events sample.1) sample.2 steps own)
    run.1.length ≤ Q + 2696 * n ∧
    run.2 = findZeroWithCharge extractSharedPoseidon2 D adv d n events sample steps own := by
  simp only [replayAndFind, eval_bind, eval, List.append_nil]
  refine ⟨replay_campaign_query_bound D d contract adv sample.1 n Q budget, ?_⟩
  rw [replay_campaign D d contract adv sample.1 n]
  rfl

#print axioms replayAndFind_spec
#print axioms replay_campaign
#print axioms replay_campaign_query_bound

end AspisE2E.PortH.G1.GhostReplay
