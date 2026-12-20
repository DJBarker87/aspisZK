import E2EHarvestRichRawReplay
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

open OraclePortCompactDraft

def rawAgreement (H K : Oracle) (pub : LiteralTranscript.Public) (b : Bytes) (p : Parsed) : Prop :=
  K (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)) =
    H (RawTranscriptFrameBytes.publicInit pub.pubBytes (rootState b)) ∧
  (∀ j < 31, blockAgreement H K (absorbedAt H pub b p j)) ∧
  K (RawTranscriptFrameBytes.reseed pub.tag (step H (H (absorbedAt H pub b p 26))).2) =
    H (RawTranscriptFrameBytes.reseed pub.tag (step H (H (absorbedAt H pub b p 26))).2)

def matchedRaw (H : Oracle) (c : EntryContext) (log : Log Bytes State) : Prop :=
  ∀ (s : Statement) (pub : Join.Public) (proof : Slice U8) (v : verifier.View) (p : r1_wire.Prefix),
    callerInputs c = .ok (.Ok (s,pub,proof)) → packedParsePath proof (v,p) →
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      rawAgreement H (OracleProgramReplay.oracleOf log) mpub (codecModelBytes proof)
        (abstractPackedParsed proof (v,p))

theorem raw_of_record (D : LiteralByteProtocol.Decoder) (d : Input)
    (H : Oracle) (c : EntryContext) (log : Log Bytes State)
    (consistent : ∀ query ∈ log, query.2 = H query.1)
    (covered : ∀ a ∈ (eval H (paddedModelF callerFilter2 D d c)).1.map Prod.fst,
      a ∈ log.map Prod.fst) : matchedRaw H c log := by
  intro s pub proof v p ci path
  have img := input_from_path d c s pub proof v p ci path
  obtain ⟨mpub,parsed,hpub,hp,stored,statement,same⟩ := img
  have hp' := (packed_parse_path_iff proof (abstractPackedParsed proof (v,p))).mp ⟨(v,p),path,rfl⟩
  have ep : parsed = abstractPackedParsed proof (v,p) := Option.some.inj (hp.symm.trans hp')
  subst parsed
  refine ⟨mpub,hpub,?_⟩
  have agree (j : Nat) (hj : j < 31) :=
    block_agreement D H (OracleProgramReplay.oracleOf log) mpub _ _ _
      (parsed_row_bounds _ _ hp) same j hj (by
        rw [← stored,← statement]
        exact row_covered D d c H log consistent covered j (by omega))
  exact ⟨(agree 0 (by decide)).2.1 rfl,fun j hj => (agree j hj).1,
    (agree 26 (by decide)).2.2 rfl⟩

#print axioms raw_of_record

end AspisE2E.PortH.G1.Labelled
