import AspisRRKS98LaterLookup

/-! Successful recovery persists across a nested recorded log outside collision. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS98
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkleRecordedLog
attribute [local instance] Classical.propDecidable

theorem recovery_later {O : Type} (node : Children → Bytes)
    (iv : State) (Q : Nat) (H : Bytes → State) (v : View Bytes State O)
    (consistent : ∀ q ∈ v.1, q.2 = H q.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (early late : Log)
    (nested : ∀ e ∈ early, e ∈ late) (recorded : ∀ e ∈ late, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (slots : List (Fin 2)) (root : State)
    (data : BinMerkleLeafRecovery.LeafData)
    (found : BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node early)
      (leaves tag width early) slots root = some data) :
    BinMerkleLeafRecovery.recover (AspisRR.RoundKS62.nodes node late)
      (leaves tag width late) slots root = some data ∨ BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases bad : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr bad
  · left
    have walk : ∀ (ss : List (Fin 2)) (r d : State),
        BinMerkleTable.walk (AspisRR.RoundKS62.nodes node early) ss r = some d →
        BinMerkleTable.walk (AspisRR.RoundKS62.nodes node late) ss r = some d := by
      intro ss
      induction ss with
      | nil => intro r d h; exact h
      | cons s ss ih =>
        intro r d h
        change (BinMerkleTable.walk (AspisRR.RoundKS62.nodes node early) ss r).bind
          (fun x => (BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node early) x).map (fun cs => cs s)) = some d at h
        cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes node early) ss r with
        | none => simp [hw] at h
        | some x =>
          cases hl : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node early) x with
          | none => simp [hw, hl] at h
          | some c =>
            have hl' := (node_lookup_later node iv Q H v consistent budget early late nested recorded x c hl).resolve_right bad
            change (BinMerkleTable.walk (AspisRR.RoundKS62.nodes node late) ss r).bind
              (fun x => (BinMerkleTable.lookup (AspisRR.RoundKS62.nodes node late) x).map (fun cs => cs s)) = some d
            rw [ih r x hw]
            simp only [Option.bind_some, hl', Option.map_some]
            simpa [hw, hl] using h
    unfold BinMerkleLeafRecovery.recover at found ⊢
    cases hw : BinMerkleTable.walk (AspisRR.RoundKS62.nodes node early) slots root with
    | none => simp [hw] at found
    | some d =>
      have leaf : BinMerkleLeafRecovery.lookupLeaf (leaves tag width early) d = some data := by simpa [hw] using found
      rw [walk slots root d hw]
      exact (leaf_lookup_later iv Q H v consistent budget early late nested recorded tag width d data leaf).resolve_right bad

#print axioms recovery_later
end AspisRR.RoundKS98
end
