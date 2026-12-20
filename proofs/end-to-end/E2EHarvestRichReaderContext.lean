import E2EHarvestRichFinalReached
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

open OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
theorem reader_context (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (H : Oracle) (c : EntryContext) (s : Statement) (pub : Join.Public) (proof : Slice U8)
    (p : verifier.Prepared) (g : PrepareWeights)
    (ci : callerInputs c = .ok (.Ok (s,pub,proof))) (late : earlyFeedback c = none)
    (hprep : verifier.candidate.one_tx.prepare_packed (dig H) pub proof () .NONE zeroWeights =
      .ok (.Ok p,g)) :
    ∃ mpub parsed q i, Join.Context D X pub proof H mpub parsed p g q i ∧
      OraclePortAdmission.Guard (AspisOneTx.take33
        (Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)) ∧
      Join.RelationInputs proof p i.data := by
  obtain ⟨mpub,hpub,_⟩ := Join.public_endpoint pub (caller_pre c s pub proof ci)
  obtain ⟨scratch,parsed,source,_,hparsed,hsource,habs,hcrypto⟩ :=
    (Parser.prepare_packed_ok_iff (dig H) pub proof () .NONE _ g p
      (late_admitted H c s pub proof ci late)).mp hprep
  have hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed := hparsed
  obtain ⟨sem,hs,hnew⟩ := Parser.prepare_prefix_success (dig H) pub () .NONE _ g source p hcrypto
  have hprefix : r1_wire.Prefix.parse source.1.semantic = .ok (.Ok source.2) := by
    obtain ⟨_,_,so,yo,back,enc,cy,sm,y,sf,yf,_,_,_,_,_,_,_,_,hpf⟩ := hsource
    exact hpf
  have hverify := Parser.prefix_semantic_call (dig H) pub () source sem hprefix hs
  obtain ⟨guard,q,i,hq,hi,_,_,_,hrel,_⟩ :=
    Messages.hsem_with_library_digest D X pub proof H
      (fun sp _ => Semantic.SemBFact_evaluate_with_selectors sp)
      mpub parsed hpub hp source sem p g
      (Parser.allocated_cut_buffered proof scratch source hsource) habs hverify hnew
  exact ⟨mpub,parsed,q,i,⟨hpub,hp,hprep,hq,hi⟩,guard,hrel⟩

#print axioms reader_context

end AspisE2E.PortH.G1.Labelled
