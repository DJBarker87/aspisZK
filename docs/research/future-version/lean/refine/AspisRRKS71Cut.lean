import AspisRRKS71Targets
import AspisRRKS70Chain

/-! Accepted nodeC paths are in the actual commitment cut or hit the target event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS71
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_cut_or_hit (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        ∃ path : BinMerkle32Path.Path (BinMultiproof.slots 18 (index q k.val pos)),
          AspisRR.RoundKS23.fold path (H (leaf p k.val pos)) H = committedRoot p k.val ∧
          (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ a ∈ (leaf p k.val pos :: AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H),
            Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
              (frames40 separatedNode D P H k)) a) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS70.accepted_path_prediction D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  obtain ⟨path,root,rec⟩ := paths k.val k.isLt pos hpos
  refine ⟨path,root,?_⟩
  have fr : Read (eval H (HitMass.original D (decision separatedNode) P)).1
      (frames40 separatedNode D P H k) := by
    apply AspisRR.RoundKS71R33.frame_read40
    fin_cases k <;> decide
  have target := node_targets40 separatedNode D P H ha p q hp hq k
  have target' : AspisRR.RoundKS60.nodeCTarget (OraclePortReachedRootsC6.selectors k)
      (frames40 separatedNode D P H k) = some (committedRoot p k.val) := by
    fin_cases k <;> simpa [AspisRR.RoundKS60.nodeCTarget, OraclePortReachedRootsC6.selectors] using target
  exact rec _ _ fr target'

#print axioms accepted_cut_or_hit
end AspisRR.RoundKS71
end
