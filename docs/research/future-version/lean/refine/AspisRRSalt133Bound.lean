import AspisRRSalt133Event

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt133
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.VisitTrace PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 AspisRR.Round196
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt17 AspisRR.RoundSalt131
attribute [local instance] Classical.propDecidable

/-- The augmented lazy END law charges the collision of derivation answers
by the birthday bound, with no restriction on campaign behaviour. -/
theorem extended_collision_bound {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8*n) → NZ)
    (ht : Function.Injective t) :
    lazyMean (extendedEnd D C dec t) emptyTable
      (fun r => if Function.Injective r.2.2 then (0:ℚ) else 1) ≤
      ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256 := by
  rw [Round102.presample_distinct (derivAddress D t) (derivation_inputs_distinct D t ht)
    _ emptyTable (fun _ => rfl)]
  apply le_trans _ (RoundSalt10.vf_not_inj _)
  apply mean_mono
  intro values
  apply Round102.lazyMean_bound
  intro H
  have atVal : (complete (Round102.install (derivAddress D t) values emptyTable) H) ∘
      derivAddress D t = values := by
    funext i
    exact complete_cached _ H _ _ (Round102.install_at _
      (derivation_inputs_distinct D t ht) values emptyTable i)
  simp only [extendedEnd, eval_bind, eval, readVector_eval, atVal]
  exact le_rfl


#print axioms extended_collision_bound
end AspisRR.RoundSalt133
end
