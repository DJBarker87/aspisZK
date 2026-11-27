import AspisRRKS28Paths
import AspisRRKS27Accepted

/-! Accepted nodeC runs produce recorded authentication paths. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS28
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem fold_nodeC {slots : List (Fin 2)} (path : Path slots) (v : State) (H : Bytes → State) :
    fold separatedNode path v H = AspisRR.RoundKS23.fold path v H := by
  induction path generalizing v with
  | nil => rfl
  | cons s p ih => exact ih _

theorem trace_nodeC {slots : List (Fin 2)} (path : Path slots) (v : State) (H : Bytes → State) :
    trace separatedNode path v H = AspisRR.RoundKS23.trace path v H := by
  induction path generalizing v with
  | nil => rfl
  | cons s p ih => simp only [trace, AspisRR.RoundKS23.trace, separatedNode, AspisRR.RoundKS23.node, ih]

theorem accepted_nodeC_paths (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (mergedAll separatedNode p q)).1 a := by
  obtain ⟨p,q,hp,hq,hm⟩ := AspisRR.RoundKS25.accepted_merged separatedNode D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := merged_path separatedNode H p q kind pos
    (sortedAll_mem q kind pos hpos) (hm kind hk).1
  refine ⟨path,?_,?_⟩
  · simpa only [fold_nodeC] using root
  · intro a h
    apply (hm kind hk).2 a
    apply reads a
    simpa only [trace_nodeC] using h

#print axioms fold_nodeC
#print axioms trace_nodeC
#print axioms accepted_nodeC_paths
end AspisRR.RoundKS28
end
