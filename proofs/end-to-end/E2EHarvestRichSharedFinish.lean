import E2EHarvestRichSharedRounds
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

open AspisRefine.SemanticTranscript AspisRefine.SamplerValues
attribute [local irreducible] recordState causalState

open AspisBlitzRustConvW4 AspisBlitzRustConvW6

theorem shared_circle (H K : Oracle) (p : r1_wire.Prefix) (init : State)
    (same : recordAgreement H K p init) (t : T) (i : U8) (atRow : alignedAt H p init i.val t)
    (circle : i = 25#u8 ∨ i = 26#u8) :
    ∃ z out,
      r1_wire.SemanticTranscript.circle_validated (dig H) t ⟨i,recordAt p i⟩ = .ok (.Ok z,out) ∧
      r1_wire.SemanticTranscript.circle_validated (dig K) t ⟨i,recordAt p i⟩ = .ok (.Ok z,out) ∧
      alignedAt H p init (i.val+1) out := by
  have order : i = t.next_row := by apply UScalar.val_eq_imp; exact atRow.1.symm
  have small : i.val < 27 := by rcases circle with rfl | rfl <;> decide
  obtain ⟨z,out,run,_⟩ := semantic_circle_converse H t ⟨i,recordAt p i⟩ circle order
  have step := (circle_success H t out _ z run).2
  refine ⟨z,out,run,?_,?_⟩
  · rw [← run]
    unfold r1_wire.SemanticTranscript.circle_validated
    simp only [r1_wire.ValidatedRecord.impl.row,r1_wire.ValidatedRecord.impl.framed,bind_tc_eq,bind_ok,
      shared_block H K p init same i small t atRow]
  rw [step]
  constructor
  · change (U8.wrapping_add t.next_row 1#u8).val = i.val+1
    rw [← order,Parser.u8_successor_val i (by omega)]
  · change FinalRows.stateOfBytes (prefixStep H p t i).state = _
    rw [prefixStep_state,atRow.2,recordState]

theorem shared_finish (H K : Oracle) (p : r1_wire.Prefix) (init : State)
    (same : recordAgreement H K p init) (valid : StrictFrames p)
    (pub : Join.Public) (t : T) (at15 : alignedAt H p init 15 t)
    (ch : aspis_core.state_only_prefix.r0.Challenges) :
    r1_semantic.verify_finish_unobserved (dig K) pub p t ch =
      r1_semantic.verify_finish_unobserved (dig H) pub p t ch := by
  unfold r1_semantic.verify_finish_unobserved
  rcases shared_rounds H K p valid init same t at15 with
    ⟨err,reject,twin⟩ | ⟨value,alpha,out,ok,twin,at25⟩
  · simp only [reject,twin,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  obtain ⟨z0,t2,h25,k25,at26⟩ := shared_circle H K p init same out 25#u8 at25 (.inl rfl)
  obtain ⟨z1,t3,h26,k26,_⟩ := shared_circle H K p init same t2 26#u8 at26 (.inr rfl)
  simp only [ok,twin,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,
    validated_record_in_bounds p 25#u8 (by decide),validated_record_in_bounds p 26#u8 (by decide),
    h25,k25,h26,k26,r1_wire.SemanticTranscript.impl.state]
  rfl

#print axioms shared_circle
#print axioms shared_finish

end AspisE2E.PortH.G1.Labelled
