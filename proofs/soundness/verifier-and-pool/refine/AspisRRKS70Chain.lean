import AspisRRKS70Prediction

/-! Accepted paths propagate from a predicted root into a commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS70
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem accepted_path_prediction (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) P)).1 ≤ Q) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ (frame : Bytes) (j : Fin 5),
          Read (eval H (HitMass.original D (decision separatedNode) P)).1 frame →
          AspisRR.RoundKS60.nodeCTarget j frame = some (committedRoot p kind) →
          hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
            (eval H (HitMass.original D (decision separatedNode) P)).1 ∨
          ∀ a ∈ leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H,
            Read (BinRawByteCutRecovery.cut
              (eval H (HitMass.original D (decision separatedNode) P)).1 frame) a := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro frame j frameRead target
  have target' : AspisRR.RoundKS60.nodeCTarget j frame =
      some (AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H) := by rw [root]; exact target
  rcases path_top_in_cut_or_hit (HitMass.original D (decision separatedNode) P) H iv
      AspisRR.RoundKS60.nodeCTarget Q j frame (leaf p kind pos) path budget reads frameRead target' with head | hit
  · have link := AspisRR.RoundKS68.path_chain_linked H path (leaf p kind pos)
    have chainreads : ∀ a ∈ ((AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).reverse ++ [leaf p kind pos]),
        Read (eval H (HitMass.original D (decision separatedNode) P)).1 a := by
      intro a hm
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hm
      apply reads
      simp only [List.mem_cons]
      rcases hm with hm | hm
      · exact Or.inr hm
      · exact Or.inl hm
    rcases AspisRR.RoundKS63.chain_in_cut_or_collision iv H _ Q
        (FS.eval_consistent H _) budget frame _ link chainreads head with hc | all
    · exact Or.inl hc
    · right
      intro a hm
      apply all
      simp only [List.mem_append, List.mem_reverse, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inr hm
      · exact Or.inl hm
  · exact Or.inl hit

#print axioms accepted_path_prediction
end AspisRR.RoundKS70
end
