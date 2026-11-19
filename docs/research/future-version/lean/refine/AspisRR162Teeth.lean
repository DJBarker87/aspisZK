import AspisRR162Average
import AspisRR161Positive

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

attribute [local irreducible] Round157.indexedValue Round157.indexedLog Round157.indexedEvents
  Round157.jointRun Round157.jointLog Round158.acceptedInput Round161.fixtureParsed

/-- The old deterministic indexed campaign cannot satisfy the fresh-oracle
salt premise, for ANY submitted proof or finite census. At the constant-zero
oracle the second call still saves a leaf with salt byte 3 equal to one. -/
theorem indexed_campaign_fails_fresh_inventory (input : Input) (D : LiteralByteProtocol.Decoder)
    (N : Nat) (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    ¬ Round160.FreshSaltInventory (Round158.campaign input D) N address coord := by
  intro inventory
  let H : Bytes → State := fun _ => 0
  let l := Round157.indexedLeaf (Round157.base 1) 0 (H (Round157.indexedAddress (Round157.base 1) 0))
    (Round157.indexedValue (Round157.base 1) H 18 0)
  have saved : Round67.HonestSave (run H (Round158.campaign input D)).2.2.2 .C1 l := by
    refine ⟨Round161.secondInvocation input D H,?_,?_⟩
    · rw [(Round158.actual input D H).2.2]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · change Round49.Saved (Round158.secondTrack H).2.1.privateRun .C1 l
      rw [(Round157.tracked_source H).2.2.2]
      exact Round157.joint_saved (Round157.base 1) H 18 Round155.fixedPublic (Round158.nextHistory H)
        (Round157.histories_agree H).2 0 l (Round157.indexed_first (Round157.base 1) H _ 18)
  obtain ⟨i,_,salt,_⟩ := inventory.2 H .C1 l saved
  have byte := congrFun salt (3 : Fin 32)
  change (1 : Fin 256) = 0 at byte
  norm_num at byte

/-- Round161's actual END counterexample fails a premise of the new theorem.
The original raw reuse witness is retained, with no claimed authentication. -/
theorem round161_teeth (D : LiteralByteProtocol.Decoder) (N : Nat)
    (address : Fin N → Bytes) (coord : Fin N → CommitmentId × Tree × Nat) :
    Round56.Reuse D (run AspisRefine.HonestCausalSchedule.H
      (Round158.campaign (Round161.fixtureInput D) D)) ∧
    ¬ Round67.DuplicateHonestLeaf (run AspisRefine.HonestCausalSchedule.H
      (Round158.campaign (Round161.fixtureInput D) D)) ∧
    ¬ Round160.FreshSaltInventory (Round158.campaign (Round161.fixtureInput D) D) N address coord :=
  ⟨Round161.fixture_witness D,Round158.no_duplicate _ D _,
    indexed_campaign_fails_fresh_inventory _ D N address coord⟩

/-- The unchanged round158 satisfier meets the corrected numerical target.
It does NOT meet FreshSaltInventory; that incompatibility is proved above. -/
theorem round158_accepted_reuse (D : LiteralByteProtocol.Decoder) :
    AcceptedReuseTarget (Round158.T D) D
      (Round160.duplicateEps Round160.leafCensus + Round159.collisionEps Round158.Q) := by
  have upper := accepted_reuse_mass_le 0 1 (Round89.cellCount 18+75) Round158.Q
    (Round155.sample Round155.fixedPublic) Round157.callRuns Round158.callCode
    Round157.call_provider Round157.call_law Round155.tape Round155.tape
    (Round158.adv (Round158.acceptedInput D)) D (Round158.honest _ D) (Round158.budget _ D)
  have duplicate := (Round160.round158_duplicate D).2
  have collision := Round159.collision_target (Round158.T D) 0 Round158.Q (Round158.budget _ D)
  exact upper.trans (add_le_add duplicate collision)

theorem round158_END (D : LiteralByteProtocol.Decoder) (coins : HonestIdeal.Coins) :
    weakMass (erase (Round158.T D)) ≤ Round157.residualExpression + 2 +
      Round159.collisionEps Round158.Q + Round160.duplicateEps Round160.leafCensus := by
  have result := RR_end_one_collision_charged Round155.fixedPublic 0 1 (Round89.cellCount 18+75)
    Round158.Q 1 2 (Round155.sample Round155.fixedPublic) Round157.callRuns Round158.callCode
    Round157.call_provider Round157.call_law Round157.call_sourceBudget Round155.tape Round155.tape
    (Round158.adv (Round158.acceptedInput D)) D coins 1 (Round160.duplicateEps Round160.leafCensus) 1
    (Round158.honest _ D) (Round158.budget _ D) (fun H => (Round158.hashBudget _ D H).2)
    (Round158.samplerTotal _ D) (Toy.mass_le_one _ _) (Round160.round158_duplicate D).2
    (Toy.mass_le_one _ _)
  change weakMass (erase (Round158.T D)) ≤
    lazyMean (erase (Round158.T D)) emptyTable
      (HonestIdeal.coinScore (RootSplit.FreshKS (Round47.own (Round158.T D)))) +
      Round157.residualExpression + 1 + Round159.collisionEps Round158.Q +
      Round160.duplicateEps Round160.leafCensus + 1 at result
  rw [Round158.fresh_mass] at result
  linarith

#print axioms indexed_campaign_fails_fresh_inventory
#print axioms round161_teeth
#print axioms round158_accepted_reuse
#print axioms round158_END
end AspisRR.Round162
end
