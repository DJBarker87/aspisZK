import AspisDigCircleClaims
import AspisDigPreparedClaimValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 OraclePortCompactDraft OraclePortStoredDecisionDraftC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRefine.Relation

 theorem low_decode_wide (b : Bytes) (x : SemanticCoefficientCodec.LowWide)
    (h : SemanticCoefficientCodec.decodeLow b = some x) :
    FoldedLeafCodec.decodeWide b = some x.val := by
  unfold SemanticCoefficientCodec.decodeLow at h
  obtain ⟨w,hw,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact hw
  · cases h

 theorem low_sequence_wide (b : Bytes) (n : Nat)
    (xs : Fin n → SemanticCoefficientCodec.LowWide)
    (h : SelectedFieldSequenceCodec.decodeLow n b = some xs) :
    SelectedFieldSequenceCodec.decodeWide n b = some (fun j => (xs j).val) := by
  obtain ⟨hl,hc⟩ := (SelectedFieldSequenceCodec.decodeLow_eq_some_iff _ xs).mp h
  apply (SelectedFieldSequenceCodec.decodeWide_eq_some_iff _ _).mpr
  exact ⟨hl,fun j => low_decode_wide _ _ (hc j)⟩

 theorem low_embed (x : SemanticCoefficientCodec.LowWide) :
    algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact x.val.re = x.val := by
  ext <;> simp [x.property]

 theorem claimY_selected (sem : r1_semantic.Verified Unit)
    (r25 : CircleRecordCodec.Payload 0) (r26 : CircleRecordCodec.Payload 1)
    (r27 : OpeningRecordCodec.Payload .gamma)
    (hc : ∀ j l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
      (absQM31 (arrayAt (arrayAt sem.claims j) l)) = (CircleRecordCodec.pointClaims r25 j l).val)
    (he : ∀ l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
      (absQM31 (arrayAt sem.extra l)) = (CircleRecordCodec.extra r25 l).val)
    (hb : ∀ l, algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
      (absQM31 (arrayAt sem.before_z1 l)) = (CircleRecordCodec.beforeZ1 r26 l).val) :
    (fun j l => claimY sem (fun l => (r27 l).val) (Usize.ofNat j.val (by scalar_tac)) l) =
      SelectedOpeningClaims.Y r25 r26 r27 := by
  funext j l
  fin_cases j <;> simp [claimY,SelectedOpeningClaims.Y,hc,he,hb,low_embed]
  congr 3

 theorem context_rho
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : Join.Public) (proof : Slice U8) (H : Oracle)
    (mpub : Semantic.ModelPublic) (parsed : Parsed) (p : verifier.Prepared) (g : Join.G)
    (q : Fin 22 → Fin 262144) (i : RecordedBinaryExperimentBin.SourceInputs)
    (ctx : Join.Context D X pub proof H mpub parsed p g q i) :
    CanonQM31 p.rho ∧ absQM31 p.rho = SelectedChallengeMap.rhoOf i.rho := by
  obtain ⟨source,sem,hsource,ha,hsem,hn⟩ := context_prepared_source ContractNe D X pub proof H mpub parsed p g q i ctx
  have tail := prepared_model_tail ContractNe ContractMap D X H pub mpub proof source sem _ g p ctx.1 hsource hsem hn
  dsimp only at tail
  rw [ha] at tail
  have fields := (input_fields _ _ _ _ ctx.2.2.2.2).1
  have fi32 := fields.2.2.1
  change (AspisOneTx.take33 (transcript D X mpub (codecModelBytes proof) parsed H 40)).rounds[32]? = _ at fi32
  have hr := rho_entry D X mpub (codecModelBytes proof) parsed H (parsed_row_bounds _ _ ctx.2.1) 33 (by omega)
  rw [take33_transcript40,hr] at fi32
  have eq32 := (Prod.mk.inj (Option.some.inj fi32)).2
  have rho : i.rho = (rhoTail H mpub (codecModelBytes proof) parsed).1 :=
    (TranscriptView.Value.ordinary.inj (Prod.mk.inj eq32).1).symm
  exact ⟨tail.2.1,by rw [rho]; exact tail.2.2.1⟩

#print axioms low_decode_wide
#print axioms low_sequence_wide
#print axioms low_embed
#print axioms claimY_selected
#print axioms context_rho
end AspisRefine.Messages
end
