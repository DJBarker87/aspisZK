import AspisRRKS29Terminal

/-! Level-indexed reads of accepted nodeC authentication paths. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS74
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14

theorem trace_length {slots : List (Fin 2)} (path : Path slots)
    (v : State) (H : Bytes → State) :
    (AspisRR.RoundKS23.trace path v H).length = slots.length := by
  induction path generalizing v with
  | nil => rfl
  | cons s p ih => simp only [AspisRR.RoundKS23.trace, List.length_cons, ih]

theorem accepted_indexed_terminal_reads (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ j : Fin (AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).length,
            Read (eval H (HitMass.original D (decision separatedNode) P)).1
              ((AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H).get j) := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS29.accepted_paths_terminal D P H ha
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro j
  apply reads
  exact List.mem_cons_of_mem _ (List.get_mem _ _)

#print axioms trace_length
#print axioms accepted_indexed_terminal_reads
end AspisRR.RoundKS74
end
