import AspisRR158Events
import AspisRR158Structure

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round158
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable

abbrev Q : Nat := 2*Round89.cellCount 18+1264
def delta : ℚ := (1 / (256^32 : ℚ)) ^ Q

theorem numerical_Q : Q = 1049838 := by rw [Q,Round155.count18]

theorem delta_positive : 0 < delta := by
  exact pow_pos (div_pos (by norm_num) (pow_pos (by norm_num) _)) _

theorem probe_read (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Read (eval H (erase (campaign f D))).1 probe := by
  rw [← run_projection,(actual f D H).1]
  apply List.mem_map.mpr
  exact ⟨(probe,H probe),(by simp only [List.mem_cons,List.mem_append,eq_self_iff_true,or_true,true_or]),rfl⟩

/-- The chosen zero probe lies in the original initial-state collision arm. -/
theorem gate_collision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : Round56.Collision 0 Q (run H (campaign f D)) := by
  rw [Round56.collision_actual]
  by_contra clean
  exact (AllAddressCollisionTrace.outside_at_read (0:State) BinRawByteCollisionTargets.pred H
    (eval H (erase (campaign f D))).1 Q (FS.eval_consistent H _) (budget f D H)
    clean probe (probe_read f D H)).1 gate

theorem accepts_collision (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (ok : (eval H (erase (T D))).2.2 = true) : Round56.Collision 0 Q (run H (T D)) :=
  gate_collision (acceptedInput D) D H (accepts_gate (acceptedInput D) D H ok)

theorem reused_iff_accepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (coins : HonestIdeal.Coins) :
    reused (T D) coins (run H (T D)) ↔ (eval H (erase (T D))).2.2 = true := by
  constructor
  · intro h
    rw [reused,run_projection] at h
    exact h.1
  · exact accepts_reused D H coins

/-- Reused acceptance has positive mass in the consumer's own lazy experiment. -/
theorem reused_mass_bounds (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    delta ≤ mass (T D) (reused (T D) coins) ∧
      mass (T D) (reused (T D) coins) ≤ BinCombinedMerkleCollision.kappa Q := by
  have hit : reused (T D) coins (eval HonestCausalSchedule.H (Round104.materialize (T D))).2 := by
    rw [Round104.materialize_eval]
    exact accepts_reused D HonestCausalSchedule.H coins (accepts_witness D)
  have atom := atom_bound (Round104.materialize (T D)) HonestCausalSchedule.H (reused (T D) coins) hit
  have cap : firstReads emptyTable (eval HonestCausalSchedule.H (Round104.materialize (T D))).1 ≤ Q := by
    rw [Round104.materialize_eval,congrArg Prod.fst (run_projection HonestCausalSchedule.H (T D))]
    exact budget _ D _
  have small : (1 / (Fintype.card State : ℚ)) ≤ 1 := by
    have positive : (1:ℚ) ≤ Fintype.card State := by exact_mod_cast Fintype.card_pos
    exact (div_le_one (by positivity)).mpr positive
  have lower := pow_le_pow_of_le_one (by positivity : (0:ℚ) ≤ 1/(Fintype.card State:ℚ)) small cap
  have collisionUpper : mass (T D) (Round56.Collision 0 Q) ≤ BinCombinedMerkleCollision.kappa Q := by
    unfold mass
    calc
      _ = lazyMean (erase (T D)) emptyTable (fun r => if BinCombinedMerkleCollision.Coll (0:State) Q r then (1:ℚ) else 0) := by
        rw [← materialized_score]
        rfl
      _ ≤ _ := BinCombinedMerkleCollision.mass 0 Q (erase (T D)) (budget _ D)
  refine ⟨?_,le_trans ?_ collisionUpper⟩
  · rw [AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat] at lower atom
    exact lower.trans atom
  · unfold mass
    apply OracleProgramLawExt.lazyMean_le_of_eval
    intro H
    rw [Round104.materialize_eval]
    by_cases h : reused (T D) coins (run H (T D))
    · rw [if_pos h,if_pos (accepts_collision D H ((reused_iff_accepts D H coins).mp h))]
    · simp only [if_neg h]; split <;> norm_num

theorem residual_mass (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    mass (T D) (Round117.acceptedResidual D 0 Q (T D) coins) = 0 := by
  apply zero_mass
  intro H h
  have ok : (eval H (erase (T D))).2.2 = true := by
    rw [← run_projection]
    exact h.1.1
  exact h.2.2.1 (accepts_collision D H ok)

theorem collision_mass_bounds (D : LiteralByteProtocol.Decoder) :
    delta ≤ mass (T D) (Round56.Collision 0 Q) ∧
    mass (T D) (Round56.Collision 0 Q) ≤ BinCombinedMerkleCollision.kappa Q := by
  have hit : Round56.Collision 0 Q (eval HonestCausalSchedule.H (Round104.materialize (T D))).2 := by
    rw [Round104.materialize_eval]
    exact accepts_collision D _ (accepts_witness D)
  have atom := atom_bound (Round104.materialize (T D)) HonestCausalSchedule.H (Round56.Collision 0 Q) hit
  have cap : firstReads emptyTable (eval HonestCausalSchedule.H (Round104.materialize (T D))).1 ≤ Q := by
    rw [Round104.materialize_eval,congrArg Prod.fst (run_projection HonestCausalSchedule.H (T D))]
    exact budget _ D _
  have small : (1 / (Fintype.card State : ℚ)) ≤ 1 := by
    have positive : (1:ℚ) ≤ Fintype.card State := by exact_mod_cast Fintype.card_pos
    exact (div_le_one (by positivity)).mpr positive
  have lower := pow_le_pow_of_le_one (by positivity : (0:ℚ) ≤ 1/(Fintype.card State:ℚ)) small cap
  rw [AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat] at lower atom
  refine ⟨lower.trans atom,?_⟩
  unfold mass
  calc
    _ = lazyMean (erase (T D)) emptyTable (fun r => if BinCombinedMerkleCollision.Coll (0:State) Q r then (1:ℚ) else 0) := by
      rw [← materialized_score]
      rfl
    _ ≤ _ := BinCombinedMerkleCollision.mass 0 Q (erase (T D)) (budget _ D)

#print axioms numerical_Q
#print axioms delta_positive
#print axioms probe_read
#print axioms gate_collision
#print axioms accepts_collision
#print axioms reused_iff_accepts
#print axioms reused_mass_bounds
#print axioms residual_mass
#print axioms collision_mass_bounds
end AspisRR.Round158
end
