import AspisRR328Owner
import AspisRR322Budget

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round328
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft OraclePortSelectedDraft
open OraclePortBatchDraft OraclePortAllSelectedRecoveryC6
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round323 AspisRR.Round324 AspisRR.Round325 AspisRR.Round326

open AspisRR.Round327

/-- Data-only positions in the actual returned call's explicit public openings. -/
def openingInventory (v : Invocation SRun) (id : CommitmentId) : Finset Nat :=
  (((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).toFinset).image Leaf.position

theorem visible_in_inventory (node : NodeAddress) (v : Invocation SRun) (id : CommitmentId) (m : Leaf)
    (visible : Semantics.Visible node v m) (owner : m.instanceId = id) :
    m.position ∈ openingInventory v id := by
  apply Finset.mem_image.mpr
  refine ⟨m,?_,rfl⟩
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_,owner⟩
  exact List.mem_filterMap.mpr ⟨.opening m,visible.1,rfl⟩

theorem genNK_inventory_cap (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D d)).2.2.2)
    (id : CommitmentId) : (openingInventory v id).card ≤ 66 := by
  obtain ⟨seed,code⟩ := Round321.genNK_visit_code node tape C D d H v member
  have budget := callN_sourceBudget node tape seed v.publicInput v.history H
  rw [complete_agrees H v.history.table (Round321.genNK_visit_agree node tape C D d H v member)] at budget
  rw [← code] at budget
  calc
    _ ≤ (((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).toFinset).card :=
      Finset.card_image_le
    _ ≤ ((Round71.openings v.call.privateRun).filter (fun l => l.instanceId = id)).length := List.toFinset_card_le _
    _ ≤ (Round71.openings v.call.privateRun).length := List.length_filter_le _ _
    _ ≤ 66 := budget

/-- The scanner coverage implication is discharged for a bounded inventory of
one actual completed call. This theorem does not place that call before the
earliest challenge read, so it is not a predictable-prefix event bound. -/
theorem indexed_residual_inventory (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))))
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (residual : acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
      (submissionObservation pre L V inp true))
    (p : Parsed) (q : Fin 22 → Fin 262144) (kind j : Nat) (v : Invocation SRun)
    (id : CommitmentId) (t : Tree)
    (candidate : Semantics.Candidate node D (submissionObservation pre L V inp true) p q kind j v)
    (built : Semantics.Instance v id t (committedRoot p kind)) :
    Round96.rawChoice q ⊆ Round70.pullback kind (openingInventory v id) ∧
      (Round70.pullback kind (openingInventory v id)).card ≤ 264 := by
  have allPositions := indexed_residual_owner_visibility node width head injective tape C D H
    pre post L V inp split iv Q budget clean T coins residual p q kind j v id t candidate built
  have included : ∀ pos : Fin 22, index q kind pos.val ∈ openingInventory v id := by
    intro pos
    obtain ⟨m,visible,owner,position⟩ := allPositions pos
    rw [← position]
    exact visible_in_inventory node v id m visible owner
  have vm := submission_call_member node tape C D _ H pre post L V inp true split v
    (List.mem_of_getElem? candidate.2.2.2.1)
  have cap := genNK_inventory_cap node tape C D _ H v vm id
  have pull := Round70.pullback_card kind (openingInventory v id)
  refine ⟨?_,?_⟩
  · exact (Round70.subset_exact q kind _).mpr included
  · split_ifs at pull <;> omega

#print axioms visible_in_inventory
#print axioms genNK_inventory_cap
#print axioms indexed_residual_inventory
end AspisRR.Round328
end
