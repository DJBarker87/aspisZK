import AspisRR166SaltedAddresses

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

/-- Exact salted-leaf equality supplies the salt as a literal input window.
This pointwise implication makes no independence assertion about that salt. -/
theorem leaf_touch_salt_window (salt : Fin Round163.N → State) (i : Fin Round163.N)
    (input : Bytes) (touch : input = leafAddress salt i) :
    Round56.SuppliedLabel input (salt i) := by
  subst input
  refine ⟨482,?_,?_⟩
  · rw [leafAddress_length]
  · change (([16,Round84.treeTag .C1] ++ List.replicate 480 0 ++ bytes (salt i)).drop 482).take 32 = _
    simp only [List.drop_append,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate,show 482-2=480 from rfl,List.drop_replicate,Nat.sub_self,
      List.replicate_zero,List.nil_append,List.drop_zero]
    rw [show ([16,Round84.treeTag .C1] : Bytes).drop 482 = [] from rfl,
      List.nil_append,List.nil_append,← bytes_length (salt i),List.take_length]

/-- A first adversary query at a fixed derivation input is execution data. -/
def firstDerivationHit (address : Bytes) (z : Round56.Observation) : Prop :=
  z.2.2.1[0]? = some .adversary ∧ ∃ value, z.1[0]? = some (address,value)

/-- Fixed derivation inputs are queryable with certainty by an unrestricted
adversary on the actual END experiment. Pre-sampling cannot turn this event
into a 256-bit guessing event. This does not assert TerminalArm or a forgery. -/
theorem fixed_derivation_hit_mass (n : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (address : Bytes) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc (.hash address (fun _ => adv))
        0 [] [] 0 ⟨emptyTable,[],[]⟩)
    Round154.mass T (firstDerivationHit address) = 1 := by
  intro T
  unfold Round154.mass
  calc
    _ = lazyMean (Round104.materialize T) emptyTable (fun _ => (1:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round104.materialize_eval]
      have hit : firstDerivationHit address (run H T) := by
        change some Origin.adversary = some Origin.adversary ∧ ∃ value,
          some (address,H address) = some (address,value)
        exact ⟨rfl,H address,rfl⟩
      exact if_pos hit
    _ = 1 := FS.lazyMean_const _ _ _

#print axioms leaf_touch_salt_window
#print axioms fixed_derivation_hit_mass
end AspisRR.Round166
end
