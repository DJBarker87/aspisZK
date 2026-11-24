import AspisRRKS76Accepted

/-! A nodeC cut-table walk follows a recorded authentication path. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem walk_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : BinMerkleRecordedLog.Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (clean : ¬ BinCombinedMerkleCollision.Coll iv Q v)
    {slots : List (Fin 2)} (path : Path slots) (value : State)
    (reads : ∀ a ∈ AspisRR.RoundKS23.trace path value H, Read log a) :
    BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      slots (AspisRR.RoundKS23.fold path value H) = some value := by
  induction path generalizing value with
  | nil => rfl
  | @cons slot slots sibling tail ih =>
    let c := fillChild slot sibling value
    let a := AspisRR.RoundKS23.node c
    have read : Read log a := reads a (by simp [AspisRR.RoundKS23.trace, a, c])
    obtain ⟨⟨x,y⟩, mem, eq⟩ := List.mem_map.mp read
    dsimp only at eq
    subst x
    have cy := consistent (a,y) (sub _ mem)
    dsimp only at cy
    subst y
    have entry : (AspisRR.RoundKS23.node c, H (AspisRR.RoundKS23.node c)) ∈ log := mem
    have lookup := AspisRR.RoundKS76.lookup_node_or_collision iv Q H v consistent budget log sub c entry
    have lookup' : BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
        (H a) = some c := by
      rcases lookup with h | h
      · exact h
      · exact False.elim (clean h)
    have tailreads : ∀ b ∈ AspisRR.RoundKS23.trace tail (H a) H, Read log b := by
      intro b hb
      apply reads b
      exact List.mem_cons_of_mem _ hb
    have walk := ih (H a) tailreads
    change (BinMerkleTable.walk (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log)
      slots (AspisRR.RoundKS23.fold tail (H a) H)).bind
      (fun d => (BinMerkleTable.lookup (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) d).map
        (fun cs => cs slot)) = some value
    rw [walk]
    simp only [Option.bind_some, lookup', Option.map_some]
    simp [c, fillChild]

#print axioms walk_of_recorded
end AspisRR.RoundKS77
end
