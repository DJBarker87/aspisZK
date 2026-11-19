import AspisRR162Binding

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round162
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisOneTx OraclePortAllSelectedRecoveryC6
attribute [local instance] Classical.propDecidable


open Round154

/-- Corrected target; the original Round154.ReuseTarget is unchanged. -/
def AcceptedReuseTarget (T : Trace SRun (Outcome × Bool))
    (D : LiteralByteProtocol.Decoder) (eps : ℚ) : Prop :=
  mass T (AcceptedReuse D) ≤ eps

/-- Same full experiment and same lazy oracle, including rejected runs. -/
theorem accepted_reuse_mass_le (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (AcceptedReuse D) ≤ mass T Round67.DuplicateHonestLeaf + mass T (Round56.Collision iv Q) := by
  intro T honest budget
  unfold mass
  rw [← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases a : AcceptedReuse D (run H T)
  · by_cases col : Round56.Collision iv Q (run H T)
    · simp only [ite_eq_left a,ite_eq_left col]; split <;> norm_num
    · have dup : Round67.DuplicateHonestLeaf (run H T) := accepted_reuse_included_duplicate H iv n c Q sample runs code provider law
        nc pc adv D (honest H) (budget H) a col
      simp only [ite_eq_left a,ite_eq_left dup,ite_eq_right col]; norm_num
  · simp only [ite_eq_right a]; split <;> split <;> norm_num

theorem accepted_reuse_target (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (N : Nat) (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    Round160.FreshSaltInventory T N address coord →
    AcceptedReuseTarget T D (Round160.duplicateEps N + Round159.collisionEps Q) := by
  intro T honest budget salts
  exact (accepted_reuse_mass_le iv n c Q sample runs code provider law nc pc adv D honest budget).trans
    (add_le_add (Round160.duplicate_target T N address coord salts)
      (Round159.collision_target T iv Q budget))

/-- Recheck the consumer union: acceptance comes from ReusedAccept. A reuse
witness off Collision and Duplicate is impossible, so neither charge is
counted again. The acceptedResidual event itself is unchanged. -/
theorem reused_mass_composition (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    mass T (Round154.reused T coins) ≤
      mass T (Round117.acceptedResidual D iv Q T coins) +
      mass T (Round64.MissingLabelSHA2 D) + mass T (Round56.Collision iv Q) +
      mass T Round67.DuplicateHonestLeaf + mass T (Round80.Outside2 D) := by
  intro T honest budget
  unfold mass
  rw [← lazyMean_add,← lazyMean_add,← lazyMean_add,← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  have inclusion : Round154.reused T coins (run H T) →
      ¬ Round56.Collision iv Q (run H T) →
      ¬ Round67.DuplicateHonestLeaf (run H T) → ¬ Round56.Reuse D (run H T) := by
    intro a col dup reuse
    exact dup (accepted_reuse_included_duplicate H iv n c Q sample runs code provider law
      nc pc adv D (honest H) (budget H) ⟨a.1,reuse⟩ col)
  by_cases a : Round154.reused T coins (run H T) <;>
    by_cases m : Round64.MissingLabelSHA2 D (run H T) <;>
    by_cases col : Round56.Collision iv Q (run H T) <;>
    by_cases dup : Round67.DuplicateHonestLeaf (run H T) <;>
    by_cases o : Round80.Outside2 D (run H T) <;>
    simp_all [Round117.acceptedResidual,Round154.reused] <;> norm_num

theorem average_accepted_reuse_target {Tape : Type} [Fintype Tape] [Nonempty Tape]
    (iv : State) (n c Q N : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Tape → Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (address : Tape → Fin N → Bytes) (coord : Tape → Fin N → CommitmentId × Tree × Nat) :
    let T := fun t => VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code (nc t) (pc t) adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ t H, Round95.HonestRunsClassified code (run H (T t)).2.2.2) →
    (∀ t H, firstReads emptyTable (eval H (erase (T t))).1 ≤ Q) →
    (∀ t, Round160.FreshSaltInventory (T t) N (address t) (coord t)) →
    averageMass T (fun _ => AcceptedReuse D) ≤
      Round160.duplicateEps N + Round159.collisionEps Q := by
  intro T honest budget salts
  exact (LazyContext.mean_mono (fun t => accepted_reuse_target iv n c Q sample runs code
    provider law (nc t) (pc t) adv D N (address t) (coord t) (honest t) (budget t) (salts t))).trans
      (le_of_eq (AspisV8R19.OracleResampling.mean_const _))

#print axioms accepted_reuse_mass_le
#print axioms accepted_reuse_target
#print axioms reused_mass_composition
#print axioms average_accepted_reuse_target
end AspisRR.Round162
end
