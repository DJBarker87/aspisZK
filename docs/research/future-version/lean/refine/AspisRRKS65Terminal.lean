import AspisRRKS65Chain
import AspisRRKS29Terminal

/-! Accepted nodeC paths admit downward propagation at any cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS65
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

/-- The cut condition is a conclusion-side implication, not a claim that
an accepted run puts its root input before a commitment frame. -/
theorem accepted_path_cut_propagation (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ frame : Bytes,
            (∀ a ∈ ((leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse).take 1,
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a) →
            hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
              (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
            ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
              Read (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro frame top
  have h := AspisRR.RoundKS63.chain_in_cut_or_collision iv H _ Q
    (FS.eval_consistent H _) budget frame _ (reverse_path_linked H path (leaf p kind pos))
    (by intro a hm; exact reads a (List.mem_reverse.mp hm)) top
  rcases h with bad | all
  · exact Or.inl bad
  · right
    intro a hm
    exact all a (List.mem_reverse.mpr hm)

#print axioms accepted_path_cut_propagation
end AspisRR.RoundKS65
end
