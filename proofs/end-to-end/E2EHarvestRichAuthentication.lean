import E2EHarvestRichMergedReplay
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

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft OraclePortFrozenOrder
attribute [local instance] Classical.propDecidable

theorem short_tail (H K : Oracle) (prog : Program Bytes State Bool)
    (rest : List (Program Bytes State Bool))
    (agree : readsAgree H K (OraclePortShortCircuit.short (prog::rest)))
    (pass : (eval H prog).2 = true) : readsAgree H K (OraclePortShortCircuit.short rest) := by
  intro a ha
  apply agree
  simp only [OraclePortShortCircuit.short,eval_bind,pass,ite_true,List.map_append]
  exact List.mem_append_right _ ha

theorem authentication_replay (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (agree : readsAgree H K (AspisOneTx.verifyMergedAll parsed q)) :
    joinMerkle (dig H) pub proof () .NONE p = joinMerkle (dig K) pub proof () .NONE p := by
  obtain ⟨wire,len⟩ := Merkle.context_wire_length D X pub proof H mpub parsed p g q i ctx
  obtain ⟨q',dec,query⟩ := Merkle.context_native_queries D X pub proof H mpub parsed p g q i ctx
  have eq := Option.some.inj (dec.symm.trans (Messages.DigFact_queryIdentity D X pub proof H mpub parsed p g q i ctx))
  subst q'
  obtain ⟨r0,r1⟩ := Merkle.context_model_roots D X pub proof H mpub parsed p g q i ctx
  rw [joinMerkle_folded_root pub proof H parsed p wire (by omega),
      joinMerkle_folded_root pub proof K parsed p wire (by omega)]
  apply congrArg (fun r => Aeneas.Std.bind r _)
  apply merged_replay H K proof p q _ _ _ query r0 r1
  · apply tree_replay contract H K proof parsed q wire 0#usize (by decide) (by omega)
    exact reads_first _ _ agree
  · intro h
    have ok := (keyTreeCall_verifyMerged contract H proof parsed q wire 0#usize (by decide)).mp h
    have tail := short_tail H K _ _ agree ok
    apply tree_replay contract H K proof parsed q wire 1#usize (by decide) (by omega)
    exact reads_first _ _ tail
  · intro h k
    have ok := (keyTreeCall_verifyMerged contract H proof parsed q wire 0#usize (by decide)).mp h
    have ok' := (keyTreeCall_verifyMerged contract H proof parsed q wire 1#usize (by decide)).mp k
    have tail := short_tail H K _ _ (short_tail H K _ _ agree ok) ok'
    apply tree_replay contract H K proof parsed q wire 2#usize (by decide) (by omega)
    exact reads_first _ _ tail

#print axioms authentication_replay

end AspisE2E.PortH.G1.Labelled
