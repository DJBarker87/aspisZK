import AspisRR171End

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Round168.campaign Round168.Fixed.campaign Round104.materialize

/-- Exact complement identity on the original lazy-oracle experiment. -/
theorem complement_mass (T : Trace SRun (Outcome × Bool))
    (E : Round56.Observation → Prop) :
    mass T (fun z => ¬ E z) + mass T E = 1 := by
  unfold mass
  rw [← lazyMean_add]
  calc
    _ = lazyMean (Round104.materialize T) emptyTable (fun _ => (1:ℚ)) := by
      apply lazyMean_congr
      intro r
      by_cases hit : E r.2 <;> simp [hit]
    _ = 1 := lazyMean_const _ _ _

/-- The full existing Collision complement has positive mass on round168,
for every private tape and submission parameter. The publication exclusion
proved above is therefore not merely a statement on an empty experiment. -/
theorem round168_clean_mass_positive (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    0 < mass (Round168.campaign coins f D)
      (fun z => ¬ Round56.Collision iv Round168.Fixed.Q z) := by
  have collision := Round159.collision_target (Round168.campaign coins f D) iv
    Round168.Fixed.Q (Round168.budget coins f D)
  have small : Round159.collisionEps Round168.Fixed.Q < 1 := by
    rw [Round159.collisionEps_formula,Round168.Fixed.numerical_Q]
    norm_num
  have total := complement_mass (Round168.campaign coins f D)
    (Round56.Collision iv Round168.Fixed.Q)
  change mass (Round168.campaign coins f D) (Round56.Collision iv Round168.Fixed.Q) ≤
    Round159.collisionEps Round168.Fixed.Q at collision
  linarith

/-- A concrete full-campaign collision-free oracle exists. No oracle or
submission is assumed to have this property. -/
theorem round168_clean_oracle_exists (coins : Fin Round168.coinCount)
    (f : Input) (D : LiteralByteProtocol.Decoder) (iv : State) :
    ∃ H : Bytes → State, ¬ Round56.Collision iv Round168.Fixed.Q
      (run H (Round168.campaign coins f D)) := by
  by_contra absent
  have all (H : Bytes → State) : Round56.Collision iv Round168.Fixed.Q
      (run H (Round168.campaign coins f D)) := by
    by_contra clean
    exact absent ⟨H,clean⟩
  have zero : mass (Round168.campaign coins f D)
      (fun z => ¬ Round56.Collision iv Round168.Fixed.Q z) = 0 := by
    unfold mass
    calc
      _ = lazyMean (Round104.materialize (Round168.campaign coins f D)) emptyTable
          (fun _ => (0:ℚ)) := by
        apply OracleProgramLawExt.lazyMean_eq_of_eval
        intro H
        rw [Round104.materialize_eval]
        simp only [all H,not_true_eq_false,ite_false]
      _ = 0 := lazyMean_const _ _ _
  have positive := round168_clean_mass_positive coins f D iv
  linarith

#print axioms complement_mass
#print axioms round168_clean_mass_positive
#print axioms round168_clean_oracle_exists
end AspisRR.Round171
end
