import AspisRRSalt17Lazy
import AspisRRSalt21Census

/-! Exact derivation pre-sampling and the attempt-sensitive call census. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt22
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round191 AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3
open AspisRR.RoundSalt11 AspisRR.RoundSalt16 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable

/-- The actual END event law pre-samples all derivation coordinates, and each
installed coordinate is available to the completed oracle. -/
theorem presampled_coordinates {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    Round154.mass (genR3 D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) ∧
    ∀ (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) i,
      complete (Round102.install (derivAddress D t) values emptyTable) H
        (derivAddress D t i) = values i := by
  refine ⟨genR3_event_presampling D C dec t ht E, ?_⟩
  intro values H i
  exact complete_cached _ H _ _ (Round102.install_at (derivAddress D t)
    ((inj_derivAll D t ht).comp (Fintype.equivFin (DerivIndex n)).symm.injective)
    values emptyTable i)

/-- The pre-sampling law and call census apply simultaneously to the same
campaign parameters without a restriction on adversarial inputs. -/
theorem presampling_with_census {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    (Round154.mass (genR3 D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0))) ∧
    ∀ (x : Public) (h : History) (K : Bytes → State),
      (eval K (callCodeR3 D (tapeOf t) 0 x h)).1.length ≤
        (3 * nAttempts D (tapeOf t) h) * 524287 + nAttempts D (tapeOf t) h := by
  exact ⟨genR3_event_presampling D C dec t ht E,
    fun x h K => RoundSalt21.call_code_attempt_census D (tapeOf t) x h K⟩

#print axioms presampled_coordinates
#print axioms presampling_with_census
end AspisRR.RoundSalt22
end
