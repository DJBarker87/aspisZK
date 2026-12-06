import AspisDigRelationModelValues
import AspisDigPreparedClaimValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Relation

 theorem source_rho
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (source : verifier.View × r1_wire.Prefix) (sem : r1_semantic.Verified Unit)
    (hpub : Semantic.absPublic pub = .ok (some mpub))
    (hp : AspisOneTx.parseSummed (codecModelBytes proof) = some parsed)
    (hsource : Parser.packedBufferedParsePath proof source)
    (ha : Parser.abstractPackedParsed proof source = parsed)
    (hverify : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem))
    (hn : verifier.Prepared.new (dig H) sem source.1 ()
      (Array.repeat 29#usize aspis_core.field.wide_exact.WideExact.ZERO) = .ok (.Ok p,g))
    (hq : queries (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some q)
    (hi : input parsed q (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)) = some i) :
    CanonQM31 p.rho ∧ absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho := by
  have tail := prepared_model_tail ContractNe ContractMap D X H pub mpub proof source sem _ g p hpub hsource hverify hn
  dsimp only at tail
  rw [ha] at tail
  have fields := (input_fields _ _ _ _ hi).1
  have fi32 := fields.2.2.1
  change (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)).rounds[32]? = _ at fi32
  have hr := rho_entry D X mpub (codecModelBytes proof) parsed H (parsed_row_bounds _ _ hp) 33 (by omega)
  rw [take33_transcript40,hr] at fi32
  have eq32 := (Prod.mk.inj (Option.some.inj fi32)).2
  have rho : i.rho = (rhoTail H mpub (codecModelBytes proof) parsed).1 :=
    (TranscriptView.Value.ordinary.inj (Prod.mk.inj eq32).1).symm
  exact ⟨tail.2.1,by rw [rho]; exact tail.2.2.1⟩

#print axioms source_rho
end AspisRefine.Messages
end
