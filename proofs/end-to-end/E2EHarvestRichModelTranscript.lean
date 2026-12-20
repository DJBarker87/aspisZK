import E2EHarvestRichSemanticGap
import AspisBlitzRustFinalCoupling
set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.G1.Labelled

open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2 AspisRefine.Parser AspisRefine.Merkle
open FS FS2 AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5
open AspisE2E.PortH.G1.ReplyBit AspisE2E.PortH.G1.ReplyCut
open AspisBlitzRustFinal AspisBlitzRustConv AspisBlitzRustConvW15
open AspisRefine.Messages
attribute [local irreducible] AspisR33.transcriptR33 LiteralByteSampler.samp

theorem row_reads (V : EntryContext → Program Bytes State Bool)
    (adv : Driver Bytes State EntryContext FeedbackSymbol)
    (H : Oracle) (n : Nat) (h : History Bytes State EntryContext FeedbackSymbol)
    (r : Record Bytes State EntryContext FeedbackSymbol)
    (member : r ∈ (eval H (simulate V sourceLabel adv n h)).2) :
    ∀ a ∈ (eval H (V r.context)).1.map Prod.fst, a ∈ r.log.map Prod.fst := by
  induction n generalizing h with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [simulate, eval_bind, eval_modelStep, eval] at member
    rcases List.mem_cons.mp member with first | later
    · subst r
      intro a ha
      rw [List.map_append]
      exact List.mem_append_right _ ha
    · exact ih _ later

def recordedPrefix (D : LiteralByteProtocol.Decoder) (i : Input) (H : Oracle) :=
  AspisR33.transcriptR33 (AspisR33.pr D) i.stored H i.statement i.proof 40

theorem prefix_replay (D : LiteralByteProtocol.Decoder) (d : Input)
    (c : EntryContext) (H : Oracle) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst) :
    recordedPrefix D (callerImage d c) (OracleProgramReplay.oracleOf log) =
      recordedPrefix D (callerImage d c) H := by
  rw [paddedModelF_log] at covered
  let i := callerImage d c
  let rows := AspisR33.rowsR33 (AspisR33.pr D) i.stored i.proof 40 0 ⟨i.statement,[]⟩
  have body (K : Oracle) : (eval K rows).2 = recordedPrefix D i K := by
    have h := AspisR33.rows_eval (AspisR33.pr D) i.stored K i.statement i.proof 40 0
    rw [show AspisR33.transcriptR33 (AspisR33.pr D) i.stored K i.statement i.proof 0 = ⟨i.statement,[]⟩ by rw [AspisR33.transcriptR33],Nat.zero_add] at h
    exact congrArg Prod.snd h
  rw [← body,← body]
  apply congrArg Prod.snd
  apply OracleProgramReplay.eval_oracleOf H rows log consistent
  intro a ha
  apply covered
  rw [AspisR33.HitMass.verifier,AspisR33.Decision.verifier,eval_bind,List.map_append]
  exact List.mem_append_left _ ha

#print axioms row_reads
#print axioms prefix_replay

end AspisE2E.PortH.G1.Labelled
