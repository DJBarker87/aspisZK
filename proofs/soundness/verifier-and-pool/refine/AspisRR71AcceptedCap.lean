import AspisRR71SourceEnvelope

/-! Obligation 7 on the SAME obligation-5/6 accepted witness. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round71
open FS FS2 AspisV8PairedCommitment AspisRR.RootCoverage
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1 BinMerkle32Path OraclePortStoredExperimentC4
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open OraclePortAllSelectedRecoveryC6
open AspisRR.Operational VisitTrace Round50 Round51 AspisOneTx
attribute [local instance] Classical.propDecidable

open AspisRR.RootCoverage
attribute [local irreducible] Nat.choose

theorem accepted_cap (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.HonestCodeWellFormed3 code)
    (sourceBudget : SourceOpeningBudget code)
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := VisitTrace.run H T
    (∀ H', firstReads emptyTable (eval H' (VisitTrace.erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (VisitTrace.erase T)) coins →
    ¬ Round64.MissingLabelSHA2 D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z →
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144) (kind k : Nat) (v : Invocation SRun),
      Round56.Candidate D z p q kind k v ∧
      ∃ (id : CommitmentId) (t : Tree),
        Round56.Instance v id t (committedRoot p kind) ∧
          Round70.choice q ∈ covered 22 (Round70.pullback kind
            (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) ∧
      (Round70.pullback kind (Round69.openedPositions z.2.2.2 z.2.2.2.length id)).card ≤
        264 * Round71.k z.2.2.2 z.2.2.2.length id ∧
      ((covered 22 (Round70.pullback kind
        (Round69.openedPositions z.2.2.2 z.2.2.2.length id))).card : ℚ) /
        (choices (Pos := Round70.Raw) 22).card ≤
          Round44.coverage (Round71.k z.2.2.2 z.2.2.2.length id) := by
  intro G T z budget accepted noMissing noCollision noDuplicate
  obtain ⟨p,q,kind,k,v,candidate,id,t,inst,positions⟩ :=
    Round69.accepted_positions H iv n c Q sample runs code honest provider law
      nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  have budgets := operational_budgets H sample code sourceBudget nc pc adv D
  exact ⟨p,q,kind,k,v,candidate,id,t,inst,
    (Round70.candidate_transport D z p q kind k v id candidate).2.mp positions,
    historical_cap z.2.2.2 z.2.2.2.length id kind budgets,
    historical_counting z.2.2.2 z.2.2.2.length id kind budgets⟩

/-- Same deterministic kernel at either named numeric policy. No statement
that the wallet satisfies the policy and no actual probability law is made. -/
theorem policy_counting (calls : List (Invocation SRun)) (cut : Nat)
    (id : CommitmentId) (kind K : Nat)
    (budget : ∀ v ∈ calls, OpeningBudget v.call.privateRun)
    (ownership : Round71.k calls cut id ≤ K) :
    ((covered 22 (Round70.pullback kind
      (Round69.openedPositions calls cut id))).card : ℚ) /
        (choices (Pos := Round70.Raw) 22).card ≤ Round44.coverage K :=
  Round44.coverage_le K _ (policy_cap calls cut id kind K budget ownership)

#print axioms accepted_cap
#print axioms policy_counting
end AspisRR.Round71
end
