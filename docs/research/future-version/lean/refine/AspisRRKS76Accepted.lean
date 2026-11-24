import AspisRRKS76Lookup

/-! Level-indexed node table entries in the actual commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS76
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisRR.RoundKS75

theorem accepted_cut_exact (D : LiteralByteProtocol.Decoder) (P : Prover)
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
          ∀ j : Fin (AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).length,
            ∃ c, AspisRR.RoundKS23.node c =
              ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j) ∧
            (BinMerkleTable.lookup
              (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
                (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                  (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
              (H ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j)) = some c ∨
              BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) P)))) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS71.accepted_cut_or_hit D P H iv Q ha budget
  refine ⟨p,q,hp,hq,?_⟩
  intro k pos hpos
  obtain ⟨path,root,cut⟩ := paths k pos hpos
  refine ⟨path,root,?_⟩
  rcases cut with bad | reads
  · exact Or.inl bad
  · right
    intro j
    let a := (AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j
    obtain ⟨c,hc⟩ := trace_node path _ H a (List.get_mem _ _)
    have read := reads a (List.mem_cons_of_mem _ (List.get_mem _ _))
    obtain ⟨⟨x,y⟩, mem, eq⟩ := List.mem_map.mp read
    dsimp only at eq
    subst x
    have consistent := FS.eval_consistent H _ (a,y) (List.mem_of_mem_take mem)
    dsimp only at consistent
    subst y
    have entry : (AspisRR.RoundKS23.node c, H a) ∈
        BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
          (AspisRR.RoundKS71.frames40 separatedNode D P H k) := by
      rw [hc]
      exact mem
    have entry2 : (AspisRR.RoundKS23.node c, H (AspisRR.RoundKS23.node c)) ∈
        BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
          (AspisRR.RoundKS71.frames40 separatedNode D P H k) := by rw [hc]; exact mem
    refine ⟨c, hc, ?_⟩
    have result := AspisRR.RoundKS76.lookup_node_or_collision iv Q H _ (FS.eval_consistent H _) budget
      _ (fun _ h => List.mem_of_mem_take h) c entry2
    change AspisRR.RoundKS23.node c = (AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j at hc
    rw [hc] at result
    exact result

#print axioms accepted_cut_exact
end AspisRR.RoundKS76
end
