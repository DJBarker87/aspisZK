import AspisRR117AcceptedSum
import AspisRR165Inclusion

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round165.TerminalOnly.Round117
open AspisRR.Round117
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
attribute [local instance] Classical.propDecidable

/-- Exactly the accepted reused event off the five unchanged charged events,
on the same materialized observation. No budget or gate is added to it. -/
def acceptedResidual (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : List (Bytes × State) × ((Outcome × Bool) × List VisitTrace.Origin × List (Invocation SRun))) : Prop :=
  RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins ∧
  ¬ Round164.TerminalArm D z ∧ ¬ Round56.Collision iv Q z ∧
  ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round80.Outside2 D z ∧ ¬ Round56.Reuse D z

def acceptedResidual (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (z : List (Bytes × State) × ((Outcome × Bool) × List VisitTrace.Origin × List (Invocation SRun))) : Prop :=
  RootSplit.ReusedAccept (Round47.own T) (z.1,z.2.1) coins ∧
  ¬ Round164.TerminalArm D z ∧ ¬ Round56.Collision iv Q z ∧
  ¬ Round67.DuplicateHonestLeaf z ∧ ¬ Round80.Outside2 D z ∧ ¬ Round56.Reuse D z

theorem accepted_residual_sum (x0 : Public) (iv : State) (n c Q K : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (runs : Public → History → Law SRun)
    (code : Fin n → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed (Round47.simulator runs) n code)
    (sourceBudget : Round71.SourceOpeningBudget code)
    (nc pc : Nat → Fin n) (adv : Adversary) (D : LiteralByteProtocol.Decoder)
    (coins : HonestIdeal.Coins) :
    let T := VisitTrace.experiment D AspisR33.dV_aspisR33
      (VisitTrace.game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H, Round95.HonestRunsClassified code (run H T).2.2.2) →
    (∀ H, firstReads emptyTable (eval H (erase T)).1 ≤ Q) →
    (∀ (H : Bytes → State) (j : Nat) (f : Round72.QueryCut) (s : Round105.Selection),
      (Round72.cuts H T [] [])[j]? = some f →
      Round110.selector (Round105.prefixOfCut f) = some s →
      Round71.k f.beforeCalls f.beforeCalls.length s.owner.2.1 ≤ K) →
    lazyMean (Round104.materialize T) emptyTable
      (fun r => if acceptedResidual D iv Q T coins r.2 then (1 : ℚ) else 0) ≤
    lazyMean (Round104.materialize T) emptyTable
      (fun r => (gateCount (Round72.cuts (Round56.oracle r.2) T [] []) : ℚ)) *
        ((Nat.choose (264*K) 22 : ℚ) / Nat.choose 262144 22) := by
  intro T honest budget ownerBound
  apply le_trans _ (chronological_sum iv Q K T
    (fun H => Round71.operational_budgets H sample code sourceBudget nc pc adv D) ownerBound)
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [Round104.materialize_eval]
  by_cases event : acceptedResidual D iv Q T coins (run H T)
  · obtain ⟨accepted,noMissing,noCollision,noDuplicate,noOutside,noReuse⟩ := event
    let J := Round56.oracle (run H T)
    have agree : ∀ av ∈ (run H T).1, J av.1 = av.2 := by
      intro av mem
      have consistent : ∀ q ∈ (run H T).1, q.2 = H q.1 := by
        rw [congrArg Prod.fst (run_projection H T)]
        exact FS.eval_consistent H _
      exact (OracleProgramReplay.oracleOf_eq H _ consistent av.1
        (List.mem_map.mpr ⟨av,mem,rfl⟩)).trans (consistent av mem).symm
    have replay : run J T = run H T := Round37.run_agrees T H J agree
    have projection : eval J (erase T) = ((run H T).1,(run H T).2.1) := by
      rw [← run_projection J T,replay]
    have hit : ∃ j, Round116.E_j iv Q J T j :=
      AspisRR.Round165.TerminalOnly.Round116.accepted_E_inclusion J x0 iv n c Q
        (eval J (erase T)).2.1.hashCalls (Round75.samplerReads J T)
        sample runs code provider law sourceBudget nc pc adv D coins (honest J) budget
        (by rw [projection]; exact accepted)
        (by change ¬ Round164.TerminalArm D (run J T); rw [replay]; exact noMissing)
        (by change ¬ Round56.Collision iv Q (run J T); rw [replay]; exact noCollision)
        (by change ¬ Round67.DuplicateHonestLeaf (run J T); rw [replay]; exact noDuplicate)
        (by change ¬ Round80.Outside2 D (run J T); rw [replay]; exact noOutside)
        (by change ¬ Round56.Reuse D (run J T); rw [replay]; exact noReuse) (le_refl _) rfl
    change ∃ j, Round116.E_j iv Q (Round56.oracle (run H T)) T j at hit
    have event : acceptedResidual D iv Q T coins (run H T) :=
      ⟨accepted,noMissing,noCollision,noDuplicate,noOutside,noReuse⟩
    simp only [ite_eq_left event,ite_eq_left hit,le_refl]
  · simp only [ite_eq_right event]
    split <;> norm_num


#print axioms accepted_residual_sum
end AspisRR.Round165.TerminalOnly.Round117
end
