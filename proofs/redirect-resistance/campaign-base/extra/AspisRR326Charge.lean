import AspisRR326Indexed

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round324 AspisRR.Round325
attribute [local instance] Classical.propDecidable

/-- Observe an event at any accepting submission's own terminal boundary. -/
def observedK (E : Round56.Observation → Prop) (bs : List KBlk) : Prop :=
  ∃ pre post L V inp, bs = pre ++ KBlk.sub L inp true V :: post ∧
    E (submissionObservation pre L V inp true)

/-- The union is measured under the actual interleaved execution law. -/
def observedKMass (node : NodeAddress) {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (E : Round56.Observation → Prop) : ℚ :=
  lazyMean (erase (genNK node tape C D d)) emptyTable (fun r =>
    if observedK E (blocks node tape C D d (OracleProgramReplay.oracleOf r.1)) then 1 else 0)

/-- The raw-reuse union carries no additional event after charging. -/
theorem observed_reuse_inclusion (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (hit : observedK (Semantics.Reuse node D)
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H)) :
    observedK Round67.DuplicateHonestLeaf
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) ∨
    BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) := by
  obtain ⟨pre,post,L,V,inp,split,reuse⟩ := hit
  rcases indexed_reuse_charged node width head injective tape C D H iv Q budget
      pre post L V inp split reuse with duplicate | collision
  · exact Or.inl ⟨pre,post,L,V,inp,split,duplicate⟩
  · exact Or.inr collision

/-- Raw reuse costs only the duplicate-save union and one full-log collision mass. -/
theorem raw_reuse_mass (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q) :
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Semantics.Reuse node D) ≤
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) Round67.DuplicateHonestLeaf +
    lazyMean (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))) emptyTable
      (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) := by
  unfold observedKMass
  rw [← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [blocks_replay]
  have inclusion := observed_reuse_inclusion node width head injective tape C D H iv Q (budget H)
  by_cases reuse : observedK (Semantics.Reuse node D)
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) <;>
    by_cases duplicate : observedK Round67.DuplicateHonestLeaf
      (blocks node tape C D (RoundKS14.decision (childrenNode node)) H) <;>
    by_cases collision : BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) <;>
    simp_all

/-- The item-29 mass charge retains only a total-read budget as security premise. -/
theorem item29_raw_reuse_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q) :
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
      (Semantics.Reuse item29Node D) ≤
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
      Round67.DuplicateHonestLeaf +
    lazyMean (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))) emptyTable
      (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) :=
  raw_reuse_mass item29Node item29_node_length Round321.item29_head item29_children_injective
    tape C D iv Q budget

/-- The parameterised residual inclusion at an actual indexed boundary has
five alternatives. The collision alternative covers the complete execution. -/
theorem indexed_inclusion (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input)
    (split : blocks node tape C D (RoundKS14.decision (childrenNode node)) H =
      pre ++ KBlk.sub L inp true V :: post)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins)
    (hit : Round325.reused node T coins (submissionObservation pre L V inp true)) :
    acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins
        (submissionObservation pre L V inp true) ∨
      Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))
        (submissionObservation pre L V inp true) ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      Round67.DuplicateHonestLeaf (submissionObservation pre L V inp true) ∨
      Semantics.Outside2 node D (submissionObservation pre L V inp true) := by
  have inc := reused_inclusion_with_reuse node D (RoundKS14.decision (childrenNode node))
    iv Q T coins (submissionObservation pre L V inp true) hit
  rcases inc with residual | terminal | collision | duplicate | outside | reuse
  · exact Or.inl residual
  · exact Or.inr (Or.inl terminal)
  · exact Or.inr (Or.inr (Or.inl (submission_collision_full node tape C D _ H
      pre post L V inp true split iv Q collision)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl duplicate)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr outside)))
  · rcases indexed_reuse_charged node width head injective tape C D H iv Q budget
        pre post L V inp split reuse with duplicate | collision
    · exact Or.inr (Or.inr (Or.inr (Or.inl duplicate)))
    · exact Or.inr (Or.inr (Or.inl collision))

#print axioms observed_reuse_inclusion
#print axioms raw_reuse_mass
#print axioms item29_raw_reuse_mass
#print axioms indexed_inclusion
end AspisRR.Round326
end
