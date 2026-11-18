import AspisRR154Average

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round159
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

open Round154

/-- The five parsed targets and previous-output/initial-state charge. -/
def collisionEps (Q : Nat) : ℚ := 6 * (Q : ℚ)^2 / (Fintype.card State : ℚ)

theorem collisionEps_eq_kappa (Q : Nat) :
    collisionEps Q = BinCombinedMerkleCollision.kappa Q := by
  simp only [collisionEps, BinCombinedMerkleCollision.kappa,
    AspisV8R19.UniformStateFirstHit.state_card, Nat.cast_pow, Nat.cast_ofNat]

theorem collisionEps_formula (Q : Nat) :
    collisionEps Q = 6 * (Q : ℚ)^2 / (256^32 : ℚ) :=
  collisionEps_eq_kappa Q

/-- Exact event mass equality on the original lazy byte-string experiment. -/
theorem collision_log_law (T : Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat) :
    mass T (Round56.Collision iv Q) =
      lazyMean (erase T) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then (1:ℚ) else 0) := by
  unfold mass
  rw [← materialized_score]
  rfl

/-- Only the END theorem's universal first-read budget is needed. -/
theorem collision_target (T : Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) :
    CollisionTarget T iv Q (collisionEps Q) := by
  change mass T (Round56.Collision iv Q) ≤ collisionEps Q
  rw [collision_log_law, collisionEps_eq_kappa]
  exact BinCombinedMerkleCollision.mass iv Q (erase T) budget

theorem average_collision_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (T : Tape → Trace SRun (Outcome × Bool)) (iv : State) (Q : Nat)
    (budget : ∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) :
    AverageCollisionTarget T iv Q (collisionEps Q) := by
  change AspisV8R19.OracleResampling.mean
    (fun t => mass (T t) (Round56.Collision iv Q)) ≤ collisionEps Q
  exact (LazyContext.mean_mono (fun t => collision_target (T t) iv Q (budget t))).trans
    (le_of_eq (AspisV8R19.OracleResampling.mean_const _))

#print axioms collisionEps_eq_kappa
#print axioms collisionEps_formula
#print axioms collision_log_law
#print axioms collision_target
#print axioms average_collision_target
end AspisRR.Round159
end
