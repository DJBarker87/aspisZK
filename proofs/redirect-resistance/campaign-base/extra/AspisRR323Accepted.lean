import AspisRR322Authentication

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round323
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open AspisOneTx AspisR33 AspisR33.Run
open AspisRR.Round320 AspisRR.Round321 AspisRR.Round322
attribute [local instance] Classical.propDecidable

/-- Every accepted submission supplies its recorded paths at the chosen node function. -/
theorem accepted_paths (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State)
    (ha : (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
            (fullTrace node H path (leaf p kind pos)) := by
  obtain ⟨p,q,hp,hq,merged⟩ := RoundKS25.accepted_merged (childrenNode node) D P H ha
  obtain ⟨p',q',guard,len,hp',hq',_,_⟩ := RoundKS22.accepted_parts (childrenNode node) D P H ha
  have psame : p' = p := Option.some.inj (hp'.symm.trans hp)
  have qsame : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'; subst q'
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := RoundKS28.merged_path (childrenNode node) H p q kind pos
    (sortedAll_mem q kind pos hpos) (merged kind hk).1
  refine ⟨path,root,?_⟩
  intro a mem
  have read := reads a mem
  have allRead := (merged kind hk).2 a read
  have terminalRead : Read
      (eval H (RoundKS14.decision (childrenNode node) (input P H).stored
        (reached40 D P H) (terminal40 P H))).1 a := by
    simpa only [RoundKS14.decision,if_pos (And.intro guard len),hp,hq,eval_bind,eval,
      List.append_nil] using allRead
  have originalRead := RoundKS29.decision_read D (RoundKS14.decision (childrenNode node)) P H a terminalRead
  obtain ⟨entry,member,eq⟩ := List.mem_map.mp originalRead
  have consistent := FS.eval_consistent H _ entry member
  cases entry with
  | mk x y =>
    dsimp only at eq consistent
    subst x
    subst y
    exact member

/-- The accepted path authenticates any recorded comparison path in the same run. -/
theorem accepted_authentication (node : NodeAddress)
    (injective : Function.Injective (childrenNode node)) (D : LiteralByteProtocol.Decoder)
    (P : Prover) (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).2.2 = true)
    (budget : firstReads emptyTable
      (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS28.fold (childrenNode node) path (H (leaf p kind pos)) H = committedRoot p kind ∧
          Round50.RecordedInputs H
            (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
            (fullTrace node H path (leaf p kind pos)) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            Round50.RecordedInputs H
              (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)).1
              (fullTrace node H other b) →
            RoundKS28.fold (childrenNode node) other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              RoundKS28.trace (childrenNode node) path (H (leaf p kind pos)) H =
                RoundKS28.trace (childrenNode node) other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q
                (eval H (HitMass.original D (RoundKS14.decision (childrenNode node)) P)) := by
  obtain ⟨p,q,hp,hq,paths⟩ := accepted_paths node D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,recorded⟩ := paths kind hk pos hpos
  refine ⟨path,root,recorded,?_⟩
  intro other b reads otherRoot
  exact leaf_path_authentication node injective iv Q H _ (FS.eval_consistent H _)
    budget path other (leaf p kind pos) b recorded reads (root.trans otherRoot.symm)

#print axioms accepted_paths
#print axioms accepted_authentication
end AspisRR.Round323
end
