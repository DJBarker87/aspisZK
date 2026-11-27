import AspisRRKS71Cut

/-! Level-indexed node table entries in the actual commitment cut. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS75
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortCompactDraft
open AspisR1.OraclePortSelectedDraft AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem trace_node {slots : List (Fin 2)} (path : Path slots)
    (v : State) (H : Bytes → State) (a : Bytes)
    (ha : a ∈ AspisRR.RoundKS23.trace path v H) :
    ∃ c : Children, AspisRR.RoundKS23.node c = a := by
  induction path generalizing v with
  | nil => simp [AspisRR.RoundKS23.trace] at ha
  | cons s p ih =>
    simp only [AspisRR.RoundKS23.trace, List.mem_cons] at ha
    rcases ha with eq | rest
    · exact ⟨_, eq.symm⟩
    · exact ih _ rest

theorem accepted_cut_table (D : LiteralByteProtocol.Decoder) (P : Prover)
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
            ∃ cs, BinMerkleTable.lookup
              (AspisRR.RoundKS62.nodes AspisRR.RoundKS23.node
                (BinRawByteCutRecovery.cut (eval H (HitMass.original D (decision separatedNode) P)).1
                  (AspisRR.RoundKS71.frames40 separatedNode D P H k)))
              (H ((AspisRR.RoundKS23.trace path (H (leaf p k.val pos)) H).get j)) = some cs) := by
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
    exact AspisRR.RoundKS62.nodeC_present entry

#print axioms trace_node
#print axioms accepted_cut_table
end AspisRR.RoundKS75
end
