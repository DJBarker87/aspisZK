import AspisRR236Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round237
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round215 AspisRR.Round216 AspisRR.Round223
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round230
attribute [local instance] Classical.propDecidable

/-- A decodable address on an inert prefix cannot have been read by the sampler. -/
theorem sampler_not_decodable {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (i : Nat) (a : Bytes) (u : State)
    (hl : (run H (genNK tape C D)).1[i]? = some (a,u))
    (hs : (run H (genNK tape C D)).2.2.1[i]? = some VisitTrace.Origin.sampler)
    (prelog : List (Bytes × State)) (T : Table Bytes State)
    (hT : ∀ b z, T b = some z → (b,z) ∈ prelog)
    (hdec : AspisRows40.FinalStarts.decFinal a T ≠ none) (inert : NodeInert prelog) : False := by
  obtain ⟨_, _, _, _, cls⟩ := genNK_entry_class_vis tape C D H i a u hl
  obtain ⟨live, _, _, _⟩ := decodable_class prelog inert a T hT hdec
  rcases cls with ha | ⟨hv, _⟩ | ⟨_, hn⟩ | ⟨hi, _⟩
  · rw [hs] at ha; cases ha
  · rw [hs] at hv; cases hv
  · exact hn live
  · rw [hs] at hi; cases hi

#print axioms sampler_not_decodable
end AspisRR.Round237
end
