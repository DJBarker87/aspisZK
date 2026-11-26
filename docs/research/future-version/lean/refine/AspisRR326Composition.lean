import AspisRR326Charge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round326
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round320 AspisRR.Round322 AspisRR.Round324 AspisRR.Round325
attribute [local instance] Classical.propDecidable

/-- Direct composition charges the full-log collision once and keeps the
duplicate-save coefficient one; no raw-reuse mass is added. T and coins select
the retained residual observable and introduce no probability assumption. -/
theorem indexed_mass_composition (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    (injective : Function.Injective (childrenNode node))
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Round325.reused node T coins) ≤
      observedKMass node tape C D (RoundKS14.decision (childrenNode node))
        (acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins) +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node))
        (Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))) +
      lazyMean (erase (genNK node tape C D (RoundKS14.decision (childrenNode node)))) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node)) Round67.DuplicateHonestLeaf +
      observedKMass node tape C D (RoundKS14.decision (childrenNode node)) (Semantics.Outside2 node D) := by
  unfold observedKMass
  rw [← lazyMean_add,← lazyMean_add,← lazyMean_add,← lazyMean_add]
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [blocks_replay]
  let bs := blocks node tape C D (RoundKS14.decision (childrenNode node)) H
  have inclusion : observedK (Round325.reused node T coins) bs →
      observedK (acceptedResidual node D (RoundKS14.decision (childrenNode node)) iv Q T coins) bs ∨
      observedK (Semantics.TerminalArm node D (RoundKS14.decision (childrenNode node))) bs ∨
      BinCombinedMerkleCollision.Coll iv Q
        (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) ∨
      observedK Round67.DuplicateHonestLeaf bs ∨ observedK (Semantics.Outside2 node D) bs := by
    rintro ⟨pre,post,L,V,inp,split,hit⟩
    rcases indexed_inclusion node width head injective tape C D H iv Q (budget H)
        pre post L V inp split T coins hit with residual | terminal | collision | duplicate | outside
    · exact Or.inl ⟨pre,post,L,V,inp,split,residual⟩
    · exact Or.inr (Or.inl ⟨pre,post,L,V,inp,split,terminal⟩)
    · exact Or.inr (Or.inr (Or.inl collision))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pre,post,L,V,inp,split,duplicate⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pre,post,L,V,inp,split,outside⟩)))
  by_cases hit : observedK (Round325.reused node T coins) bs <;>
    by_cases residual : observedK (acceptedResidual node D
      (RoundKS14.decision (childrenNode node)) iv Q T coins) bs <;>
    by_cases terminal : observedK (Semantics.TerminalArm node D
      (RoundKS14.decision (childrenNode node))) bs <;>
    by_cases collision : BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D (RoundKS14.decision (childrenNode node))))) <;>
    by_cases duplicate : observedK Round67.DuplicateHonestLeaf bs <;>
    by_cases outside : observedK (Semantics.Outside2 node D) bs <;>
    simp_all [bs] <;> norm_num

/-- Item 29 discharges all node-format conditions on the direct composition. -/
theorem item29_indexed_mass_composition {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (iv : State) (Q : Nat)
    (budget : ∀ H, firstReads emptyTable
      (eval H (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)))).1 ≤ Q)
    (T : Trace SRun (Outcome × Bool)) (coins : HonestIdeal.Coins) :
    observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Round325.reused item29Node T coins) ≤
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (acceptedResidual item29Node D (RoundKS14.decision RoundKS14.separatedNode) iv Q T coins) +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Semantics.TerminalArm item29Node D (RoundKS14.decision RoundKS14.separatedNode)) +
      lazyMean (erase (genNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode))) emptyTable
        (fun r => if BinCombinedMerkleCollision.Coll iv Q r then 1 else 0) +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        Round67.DuplicateHonestLeaf +
      observedKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode)
        (Semantics.Outside2 item29Node D) :=
  indexed_mass_composition item29Node item29_node_length Round321.item29_head item29_children_injective
    tape C D iv Q budget T coins

#print axioms indexed_mass_composition
#print axioms item29_indexed_mass_composition
end AspisRR.Round326
end
