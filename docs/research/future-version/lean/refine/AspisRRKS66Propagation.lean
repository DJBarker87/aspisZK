import AspisRRKS63Cut
import AspisRRKS29Terminal

/-! Terminal-log instantiation of nodeC child propagation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS66
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.BinRawByteCutRecovery
open AspisR1.OraclePortFrozenOrder AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem terminal_chain_in_cut_or_collision
    (D : LiteralByteProtocol.Decoder) (P : Prover) (H : Bytes → State)
    (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (frame : Bytes) (chain : List Bytes),
            AspisRR.RoundKS63.linked H chain →
            (∀ a ∈ chain, a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H)) →
            (∀ a ∈ chain.take 1, Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a) →
            hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
            ∀ a ∈ chain, Read (cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro frame chain linked sub first
  exact AspisRR.RoundKS63.chain_in_cut_or_collision iv H _ Q (FS.eval_consistent H _) budget
    frame chain linked (fun a h => reads a (sub a h)) first

#print axioms terminal_chain_in_cut_or_collision
end AspisRR.RoundKS66
end
