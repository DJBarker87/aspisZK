import E2EHarvestRichSumcheckAgreement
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
open AspisFuture.StageD verifier.candidate.one_tx

def parentAgreement (parsed : Parsed) (q : Fin 22 → Fin 262144) : Prop :=
  ∀ a b : Fin 22, (q a).val / 4 = (q b).val / 4 →
    slice (opening parsed a.val) 672 128 = slice (opening parsed b.val) 672 128

theorem consistent_merkle (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H K : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared)
    (g : Join.G) (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i)
    (other : Join.Context D X pub proof K mpub parsed p g q i)
    (eq : Messages.transcript D X mpub (codecModelBytes proof) parsed K 40 =
          Messages.transcript D X mpub (codecModelBytes proof) parsed H 40)

    (rel : Join.RelationInputs proof p i.data)
    (geo : verifier.QueryGeometry)
    (hg : verifier.QueryGeometry.for_range p.queries 0#usize compact.QUERIES = .ok (.Ok geo))
    (fork : finalFork H K pub proof p g geo)
    (agree : parentAgreement parsed q) :
    joinMerkle (dig H) pub proof () .NONE p ≠ joinMerkle (dig K) pub proof () .NONE p := by
  obtain ⟨op,sums,v,a0,c0,a1,c1,cert,hop,hsums,_,hv,ha0,h0,ha1,h1,hcert,diff⟩ := fork
  obtain ⟨cr,er⟩ := Join.hsecond_payload_consistent D X Messages.DigFact_preparedAlignment
    pub proof H mpub parsed p g q i ctx geo op ⟨hg,hop⟩ agree sums hsums
  obtain ⟨_,cc,ec⟩ := Join.relation_join proof p i.data rel v a0 a1 c0 c1 hv ha0 ha1 h0 h1
  have same := sumcheck_agreement D X pub proof H K mpub parsed p g q i ctx other
    cert hcert eq c1 sums.rhs2 cc cr ec er v.final_message geo
  exact (diff.resolve_left (fun ne => ne same)).2.2

#print axioms consistent_merkle

end AspisE2E.PortH.G1.Labelled
