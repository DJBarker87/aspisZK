import E2EHarvestRichExtract
import E2EHarvestRichExact
import E2EHarvestRichCampaign
set_option autoImplicit false
noncomputable section

namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha AspisE2E.PortH.G1.GhostReplay


open AspisRefine.Pool.VaultConfig.Sequence13 AspisE2E.PortH.G3
open AspisE2E.PortH.G1.CountedExtraction AspisE2E.PortH.G1.NoteOwnerCollision
open Aeneas.Std Aeneas.Std.Result AspisX2


open AspisE2E.DriverReplay (Tape quotaFinish)
open AspisE2E.HarvestCache (pick offered openedZero)
open AspisE2E.CampaignConservation AspisV8R19.OracleFiniteSupport
open AspisV8R19.OracleResampling AspisV8R19.CausalFirstHitUnionBound


namespace Rich
open AspisE2E.PortH.G1 AspisBlitzRustAlloc AspisBlitzRustClean AspisBlitzRustConv
open AspisBlitzRustConvW15 (callerFilter2)
open AspisE2E.AsmGlue.Custody (shadow_reply_eq')
attribute [local instance] Classical.propDecidable

open AspisE2E.PortH.G1.ReplyCut
open AspisE2E.DriverReplay (Model)

theorem materialize_reads (pad : EntryContext) (V : Model) (H : Bytes → State)
    (B : Nat) (xs : List Tick) (full : ShaHistory) :
    let run := eval H (materialize pad V B xs full)
    ∀ r ∈ run.2, ∀ address ∈ (eval H (stage2Reads r.context)).1.map Prod.fst,
      address ∈ run.1.map Prod.fst := by
  induction B generalizing xs full with
  | zero => simp [materialize,eval]
  | succ B ih =>
    simp only [materialize, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil,
      List.map_append]
    intro r mem address read
    rcases List.mem_cons.mp mem with first | later
    · subst r
      exact List.mem_append_left _ read
    · exact List.mem_append_right _ (List.mem_append_right _ (ih _ _ r later address read))

theorem receipt_reads {R : Type} (pad : EntryContext) (D : LiteralByteProtocol.Decoder)
    (d : Input) (B : Nat) (driver : Program Bytes State R) (ticks : R → List Tick)
    (H : Bytes → State) :
    let run := eval H (receipt pad D d B driver ticks)
    ∀ r ∈ run.2.2, ∀ address ∈ (eval H (sourceFeedbackProgram r.context)).1.map Prod.fst,
      address ∈ run.1.map Prod.fst := by
  simp only [receipt,eval_bind,eval,List.append_nil,List.map_append]
  intro r mem address read
  rw [(sourceFeedbackProgram_exact H r.context).1] at read
  exact List.mem_append_right _ (materialize_reads pad _ H B (ticks (eval H driver).2)
    [] r mem address read)

theorem negative_local (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (H J : Bytes → State) (r : Labelled.Record Bytes State EntryContext FeedbackSymbol)
    (agree : ∀ address ∈ (eval H (sourceFeedbackProgram r.context)).1.map Prod.fst,
      J address = H address) :
    Labelled.negativeObservationGap J [r] ↔ Labelled.negativeObservationGap H [r] := by
  have symb := sourceFeedback_agrees H J r.context agree
  have same := OracleProgramReplay.eval_eq_of_agrees H J (sourceFeedbackProgram r.context) agree
  have replay : eval J (replayFeedbackProgram r.context) = eval H (replayFeedbackProgram r.context) := by
    unfold replayFeedbackProgram
    cases earlyFeedback r.context with
    | some _ => rfl
    | none => exact same
  have bitEq := sourceFeedbackProgram_verdict D d contract J r.context
  rw [same,sourceFeedbackProgram_verdict D d contract] at bitEq
  simp only [Labelled.negativeObservationGap,List.mem_singleton,exists_eq_left, replay,symb,bitEq]

#print axioms receipt_reads
#print axioms negative_local
end Rich
end AspisE2E.Interactive
