import AspisRR70CarrierTransport

/-! The obligation-5 accepted witness on the raw coverage carrier. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round70
open FS FS2 AspisV8PairedCommitment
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

theorem accepted_carrier (H : Bytes → State) (iv : State) (n c Q : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (honest : Round68.HonestCodeWellFormed3 code)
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
          choice q ∈ covered 22 (pullback kind
            (Round69.openedPositions z.2.2.2 z.2.2.2.length id)) := by
  intro G T z budget accepted noMissing noCollision noDuplicate
  obtain ⟨p,q,kind,k,v,candidate,id,t,instance,positions⟩ :=
    Round69.accepted_positions H iv n c Q sample runs code honest provider law
      nc pc adv D coins budget accepted noMissing noCollision noDuplicate
  exact ⟨p,q,kind,k,v,candidate,id,t,instance,
    (candidate_transport D z p q kind k v id candidate).2.mp positions⟩

/-- Finite envelope only, before the obligation-7 historical union cap. -/
theorem counting_envelope (kind : Nat) (opened : Finset Nat) :
    ((covered 22 (pullback kind opened)).card : ℚ) /
        (choices (Pos := Raw) 22).card ≤
      (Nat.choose (if kind = 2 then opened.card * 4 else opened.card) 22 : ℚ) /
        Nat.choose 262144 22 := by
  rw [counting]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose 22 (pullback_card kind opened)

#print axioms accepted_carrier
#print axioms counting_envelope
end AspisRR.Round70
end
