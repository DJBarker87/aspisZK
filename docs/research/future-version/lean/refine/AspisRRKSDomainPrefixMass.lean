import AspisRRKSDomainPrefix

/-! One total-log collision charge for the concrete first-row prefix lemma
and the already established completed-log collision subevents. This does not
bound arbitrary S-footprint aliasing or the mixed KS failure observable. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.KSDomain
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1

/-- All three subevents use ONE kappa over the complete execution, including
all S work and the unchanged 1111 verifier allowance. The selections in sim,
final and publicPrefixMerge may depend on the completed adaptive output. -/
theorem prefix_conflict_mass {O : Type}
    (sim final : View Bytes State O → List (Bytes × State))
    (iv : State) (P : Program Bytes State O) (Q_H Q_S : Nat)
    (budget : ∀ H : Bytes → State,
      firstReads emptyTable (eval H P).1 ≤ Q_H + Q_S + 1111) :
    lazyMean P emptyTable (fun r => indicator
      (publicPrefixMerge r ∨ selectedStateCollision sim final r ∨
        selectedInputConflict sim final r)) ≤
      6 * ((Q_H + Q_S + 1111 : Nat) : ℚ)^2 / (256^32 : ℚ) := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv _ P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  classical
  apply indicator_mono
  intro hit
  rcases hit with hitPrefix | collision | input
  · exact public_prefix_merge_sub_collision iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) hitPrefix
  · exact selected_collision_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) collision
  · exact selected_input_sub_event sim final iv _ H (eval H P)
      (FS.eval_consistent H P) (budget H) input

#check @prefix_conflict_mass
#print axioms prefix_conflict_mass
end AspisRR.KSDomain
end
