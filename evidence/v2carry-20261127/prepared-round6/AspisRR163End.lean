import AspisRR163Witness
import AspisRR163ProbeS7Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRefine OraclePortStoredExperimentC4 Round154
attribute [local instance] Classical.propDecidable
attribute [local irreducible] sample inputs readAll callCode

def delta : ℚ := (1 / (256^32 : ℚ))^1574126

theorem delta_positive : 0 < delta :=
  pow_pos (div_pos (by norm_num) (pow_pos (by norm_num) _)) _

theorem atom_lower (P : Trace SRun (Outcome × Bool)) (H : Bytes → State)
    (E : Round56.Observation → Prop) (hit : E (run H P))
    (cap : firstReads emptyTable (eval H (erase P)).1 ≤ Q) : delta ≤ mass P E := by
  have atom := Round158.atom_bound (Round104.materialize P) H E
    (by rw [Round104.materialize_eval]; exact hit)
  have bound : firstReads emptyTable (eval H (Round104.materialize P)).1 ≤ Q := by
    rw [Round104.materialize_eval,congrArg Prod.fst (run_projection H P)]
    exact cap
  have small : (1 / (Fintype.card State : ℚ)) ≤ 1 := by
    have positive : (1:ℚ) ≤ Fintype.card State := by exact_mod_cast Fintype.card_pos
    exact (div_le_one (by positivity)).mpr positive
  have lower := pow_le_pow_of_le_one (by positivity : (0:ℚ) ≤ 1/(Fintype.card State:ℚ)) small bound
  rw [numerical_Q,AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat] at lower
  rw [AspisV8R19.UniformStateFirstHit.state_card,Nat.cast_pow,Nat.cast_ofNat] at atom
  exact lower.trans atom

theorem positive_acceptance (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    delta ≤ mass (T D) (fun z => z.2.1.2 = true) ∧
    delta ≤ mass (T D) (reused (T D) coins) :=
  ⟨atom_lower _ _ _ (accepts_witness D) (budget (Round158.acceptedInput D) D _),
    atom_lower _ _ _ (reused_witness D coins) (budget (Round158.acceptedInput D) D _)⟩

theorem probe_read (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    probe ∈ (eval H (erase (campaign f D))).1.map Prod.fst := by
  simpa only [campaign,VisitTrace.experiment,adv,
    Round163CampaignS7Core.twoCallTrace,Round163CampaignS7Core.adv,
    Round154.Toy.finish_eq] using
    Round163ProbeS7Core.probe_read sample callCode
      (fun input => AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 input)
      initial probe (Round155.fallback Round155.fixedPublic) f H Round155.fixedPublic
      (sampleLog H) (sampled H) (sampled_eval H)

theorem gate_collision (f : Input) (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (gate : H probe = 0) : Round56.Collision 0 Q (run H (campaign f D)) := by
  rw [Round56.collision_actual]
  by_contra clean
  exact (AllAddressCollisionTrace.outside_at_read (0:State) BinRawByteCollisionTargets.pred H
    (eval H (erase (campaign f D))).1 Q (FS.eval_consistent H _) (budget f D H)
    clean probe (probe_read f D H)).1 gate

theorem collision_bounds (D : LiteralByteProtocol.Decoder) :
    delta ≤ mass (T D) (Round56.Collision 0 Q) ∧
      mass (T D) (Round56.Collision 0 Q) ≤ 6*1574126^2/(256^32 : ℚ) := by
  refine ⟨atom_lower _ _ _
    (gate_collision _ D _ (Round158.indexed_leaf_zero (base 0) 0)) (budget (Round158.acceptedInput D) D _),?_⟩
  have upper := Round159.collision_target (T D) 0 Q (budget (Round158.acceptedInput D) D)
  rw [Round159.collisionEps_formula,numerical_Q] at upper
  exact upper

theorem duplicate_bounds (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (T D) Round67.DuplicateHonestLeaf ∧
      mass (T D) Round67.DuplicateHonestLeaf ≤ (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) := by
  refine ⟨Round158.mass_nonnegative _ _,?_⟩
  have upper := Round160.duplicate_target (T D) N address coord (fresh_inventory (Round158.acceptedInput D) D)
  rw [Round160.duplicateEps_formula] at upper
  exact upper

theorem accepted_reuse_bounds (D : LiteralByteProtocol.Decoder) :
    0 ≤ mass (T D) (Round162.AcceptedReuse D) ∧
      mass (T D) (Round162.AcceptedReuse D) ≤
        (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 6*1574126^2/(256^32 : ℚ) := by
  refine ⟨Round158.mass_nonnegative _ _,?_⟩
  have upper := Round162.accepted_reuse_target 0 1 (Round89.cellCount 18+75)
    Q sample callRuns callCode call_provider call_law
    Round155.tape Round155.tape (adv (Round158.acceptedInput D)) D N address coord
    (honest (Round158.acceptedInput D) D) (budget (Round158.acceptedInput D) D) (fresh_inventory (Round158.acceptedInput D) D)
  rw [Round160.duplicateEps_formula,Round159.collisionEps_formula,numerical_Q] at upper
  exact upper

/-- The entire END premise conjunction on this same oracle-salt campaign. -/
theorem campaign_satisfier (D : LiteralByteProtocol.Decoder) :
    ChronologicalProviderFixed 1 (Round89.cellCount 18+75) callCode ∧
    ConditionalTableLawFixed (Round47.simulator callRuns) 1 callCode ∧
    Round71.SourceOpeningBudget callCode ∧
    (∀ H, Round95.HonestRunsClassified callCode (run H (T D)).2.2.2) ∧
    (∀ H, firstReads emptyTable (eval H (erase (T D))).1 ≤ Q) ∧
    (∀ H, (eval H (erase (T D))).2.1.hashCalls ≤ 1) ∧
    (∀ H, Round75.samplerReads H (T D) = Q_S) ∧
    MissingTarget (T D) D 1 ∧
    Round160.FreshSaltInventory (T D) N address coord ∧ OutsideTarget (T D) D 1 :=
  ⟨call_provider,call_law,call_sourceBudget,honest (Round158.acceptedInput D) D,budget (Round158.acceptedInput D) D,
    fun H => (hashBudget (Round158.acceptedInput D) D H).2,samplerTotal (Round158.acceptedInput D) D,Toy.mass_le_one _ _,fresh_inventory (Round158.acceptedInput D) D,
    Toy.mass_le_one _ _⟩

theorem END_instantiated (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (T D)) ≤
      lazyMean (erase (T D)) emptyTable (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (T D)))) +
      525402*((Nat.choose 264 22 : ℚ)/Nat.choose 262144 22) +
      1 + 6*1574126^2/(256^32 : ℚ) + (Nat.choose 524288 2 : ℚ)/(256^32 : ℚ) + 1 := by
  have result := Round162.RR_end_one_collision_duplicate_reuse Round155.fixedPublic 0 1
    (Round89.cellCount 18+75) Q 1 Q_S N sample callRuns callCode call_provider call_law
    call_sourceBudget Round155.tape Round155.tape (adv (Round158.acceptedInput D)) D coins
    address coord 1 1 (honest (Round158.acceptedInput D) D) (budget (Round158.acceptedInput D) D) (fun H => (hashBudget (Round158.acceptedInput D) D H).2)
    (samplerTotal (Round158.acceptedInput D) D) (Toy.mass_le_one _ _) (fresh_inventory (Round158.acceptedInput D) D) (Toy.mass_le_one _ _)
  simpa only [T,campaign,initial,Round159.collisionEps_formula,Round160.duplicateEps_formula,
    numerical_Q,show 1+Q_S+1111=525402 from rfl,Nat.cast_ofNat] using result

#print axioms delta_positive
#print axioms atom_lower
#print axioms positive_acceptance
#print axioms probe_read
#print axioms gate_collision
#print axioms collision_bounds
#print axioms duplicate_bounds
#print axioms accepted_reuse_bounds
#print axioms campaign_satisfier
#print axioms END_instantiated
end AspisRR.Round163
end
