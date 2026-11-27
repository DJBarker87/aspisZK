import AspisRRKS77Leaf

/-! Deterministic nodeC recovery from a recorded path and leaf. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS77
open FS FS2 FS2.Duplex AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinMerkle32Leaf AspisR1.OraclePortFrozenOrder
open AspisR1.BinMerkleLeafRecovery AspisR1.BinMerkleRecordedLog
attribute [local instance] Classical.propDecidable

theorem recover_of_recorded {O : Type} (iv : State) (Q : Nat) (H : Bytes → State)
    (v : View Bytes State O) (consistent : ∀ e ∈ v.1, e.2 = H e.1)
    (budget : firstReads emptyTable v.1 ≤ Q) (log : Log)
    (sub : ∀ e ∈ log, e ∈ v.1)
    (tag : BinMerkle32Path.Byte) (width : Nat) (packed salt : Bytes)
    (hw : packed.length = width) (hs : salt.length = 32)
    {slots : List (Fin 2)} (path : Path slots)
    (reads : ∀ a ∈ (leafInput tag packed salt ::
      AspisRR.RoundKS23.trace path (H (leafInput tag packed salt)) H), Read log a) :
    recover (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node log) (leaves tag width log)
      slots (AspisRR.RoundKS23.fold path (H (leafInput tag packed salt)) H) = some (packed,salt) ∨
      BinCombinedMerkleCollision.Coll iv Q v := by
  by_cases bad : BinCombinedMerkleCollision.Coll iv Q v
  · exact Or.inr bad
  · left
    have leafread := reads (leafInput tag packed salt) (List.mem_cons_self ..)
    obtain ⟨⟨a,b⟩, mem, eq⟩ := List.mem_map.mp leafread
    dsimp only at eq
    subst a
    have hb := consistent _ (sub _ mem)
    dsimp only at hb
    subst b
    have looked := lookup_leaf_of_recorded iv Q H v consistent budget log sub tag width packed salt hw hs mem
    rcases looked with looked | coll
    · have walked := walk_of_recorded iv Q H v consistent budget log sub bad path
        (H (leafInput tag packed salt)) (fun a ha => reads a (List.mem_cons_of_mem _ ha))
      simp only [recover, walked, Option.bind_some, looked]
    · exact False.elim (bad coll)

#print axioms recover_of_recorded
end AspisRR.RoundKS77
end
