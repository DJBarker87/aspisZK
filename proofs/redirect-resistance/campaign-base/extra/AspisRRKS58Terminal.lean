import AspisRRKS29Terminal
import AspisRRKS40Terminal

/-! The accepted path is both recorded and authenticates any recorded comparison path. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS58
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14 AspisRR.Round50
attribute [local instance] Classical.propDecidable

theorem accepted_recorded_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          (∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q kind pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p kind →
            (leaf p kind pos = b ∧
              AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H =
                AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,reads,?_⟩
  intro other b recorded otherRoot
  apply AspisRR.RoundKS23.leaf_path_authentication iv Q H _ (FS.eval_consistent H _) budget path other
    (leaf p kind pos) b ?_ recorded (root.trans otherRoot.symm)
  intro a mem
  have read := reads a mem
  obtain ⟨entry,entryMem,entryEq⟩ := List.mem_map.mp read
  have consistent := FS.eval_consistent H _ entry entryMem
  cases entry with
  | mk x y =>
    dsimp only at entryEq consistent
    subst x
    subst y
    exact entryMem

#print axioms accepted_recorded_auth
end AspisRR.RoundKS58
end
