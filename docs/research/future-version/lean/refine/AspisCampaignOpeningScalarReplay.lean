import AspisCampaignOpeningBlockReplay

/-! Full native scalar results on the opening rows, using the same model log.
The payload/framing antecedent is a local byte-interface condition; no
Prepared success or oracle-result equality is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine
open aspis_r1_cost_probe AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

theorem opening_scalar_model_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) :
    ∃ mpub, Semantic.absPublic pub = .ok (some mpub) ∧
      ∀ (H : Oracle) (row : U8), 27 ≤ row.val → row.val ≤ 30 →
        ∀ (payload : Slice U8) (nonzero : Bool),
          FinalRows.framed payload = Messages.viewSupplier source.1 row.val →
          let state := fun (K : Oracle) => (⟨bytesOf (Messages.causalState K mpub (codecModelBytes proof)
            (Parser.abstractPackedParsed proof source) row.val),()⟩ : Transcript.T)
          let J := replayOracle (SourceObservations.modelRun D input H).1
          transcript.Transcript.scalar (dig J) (state J) row payload nonzero =
            transcript.Transcript.scalar (dig H) (state H) row payload nonzero := by
  obtain ⟨mpub,hpub,hr⟩ := opening_block_model_replay ContractNe D pub proof input scratch source image cut
  refine ⟨mpub,hpub,?_⟩
  intro H row lo hi payload nonzero frame
  have hb := congrArg Prod.snd (hr H row lo hi payload frame)
  simp only [DigCode.eval_value] at hb
  dsimp only
  rw [← Transcript.scalar_source,← Transcript.scalar_source]
  simp only [Transcript.scalar,DigCode.run_bind,DigCode.run_ofResult,hb]

set_option pp.fullNames true
set_option pp.universes true
#check @opening_scalar_model_replay
#print axioms opening_scalar_model_replay
end AspisCampaign.SemanticCode
end
