import AspisRRKS71Cut
import AspisRRKS40Terminal

/-! Authentication of an accepted path present in the commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS72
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

theorem accepted_cut_auth (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ k : Fin 3, ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q k.val pos)),
          AspisRR.RoundKS23.fold path (H (leaf p k.val pos)) H = committedRoot p k.val ∧
          (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          (∀ a ∈ (leaf p k.val pos :: AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H),
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                (AspisRR.RoundKS71.frames40 separatedNode D P H k)) a) ∧
          ∀ (other : Path (BinMultiproof.slots 18 (index q k.val pos))) (b : Bytes),
            RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
              (b :: AspisRR.RoundKS23.trace other (H b) H) →
            AspisRR.RoundKS23.fold other (H b) H = committedRoot p k.val →
            (leaf p k.val pos = b ∧ AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H =
              AspisRR.RoundKS23.trace other (H b) H) ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P))) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS71.accepted_cut_or_hit D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  obtain ⟨path,root,cut⟩ := paths k pos hpos
  refine ⟨path,root,?_⟩
  rcases cut with bad | hcut
  · exact Or.inl bad
  · right
    refine ⟨hcut, ?_⟩
    intro other b recorded otherRoot
    have readsPath : RecordedInputs H (eval H (HitMass.original D (decision separatedNode) P)).1
        (leaf p k.val pos :: AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H) := by
      intro a mem
      obtain ⟨entry,entryMem,entryEq⟩ := List.mem_map.mp (hcut a mem)
      have inLog := List.mem_of_mem_take entryMem
      have consistent := FS.eval_consistent H _ entry inLog
      cases entry with
      | mk x y =>
        dsimp only at entryEq consistent
        subst x
        subst y
        exact inLog
    exact AspisRR.RoundKS23.leaf_path_authentication iv Q H _ (FS.eval_consistent H _) budget path other
      (leaf p k.val pos) b readsPath recorded (root.trans otherRoot.symm)

#print axioms accepted_cut_auth
end AspisRR.RoundKS72
end
