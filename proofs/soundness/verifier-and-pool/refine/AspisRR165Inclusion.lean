import AspisRR116Inclusion
import AspisRR165Origin

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.TerminalOnly.Round116
open AspisRR.Round116
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- The authorized strengthening, retaining the exact selector, origin gate,
chronological index, inventory and full scanner event of round 115. -/
def E_j (iv : State) (Q : Nat) (H : Bytes → State)
    (T : Trace SRun (Outcome × Bool)) (j : Nat) : Prop :=
  ∃ (f : Round72.QueryCut) (s : Round105.Selection),
    (Round72.cuts H T [] [])[j]? = some f ∧ f.beforeLog.length = j ∧
    Round110.selector (Round105.prefixOfCut f) = some s ∧
    EarliestEligible (Round105.prefixOfCut f) s ∧ Round115.OriginGate f.origin ∧
    Round102.ChainScannerEvent iv Q f.beforeLog (Round113.prefixTable f.beforeLog)
      (Round113.selectedAbsorb (Round105.prefixOfCut f) s)
      (Round102.RawScannerInside (Round73.opened f (s.owner.2.1,s.kind.val)))
      ((run H T).1.drop j,())

theorem accepted_E_inclusion (H : Bytes → State) (x0 : Public) (iv : State)
    (n c Q Q_H Q_S : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let G := VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33 G
    let z := run H T
    Round95.HonestRunsClassified code z.2.2.2 →
    (∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q) →
    RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins →
    ¬ Round164.TerminalArm D z → ¬ Round56.Collision iv Q z →
    ¬ Round67.DuplicateHonestLeaf z → ¬ Round80.Outside2 D z → ¬ Round56.Reuse D z →
    (eval H (erase T)).2.1.hashCalls ≤ Q_H → Round75.samplerReads H T = Q_S →
    ∃ j, E_j iv Q H T j := by
  intro G T z honest budget accepted noMissing noCollision noDuplicate noOutside noReuse
    hashBudget samplerTotal
  obtain ⟨j,event⟩ := AspisRR.Round165.TerminalOnly.Round115.accepted_E_double_prime_inclusion H x0 iv n c Q Q_H Q_S
    sample runs code provider law sourceBudget nc pc adv D coins honest budget accepted
    noMissing noCollision noDuplicate noOutside noReuse hashBudget samplerTotal
  exact ⟨j,E_double_prime_subset iv Q H T j event⟩


#print axioms accepted_E_inclusion
end AspisRR.Round165.TerminalOnly.Round116
end
