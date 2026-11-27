import AspisRRKS28Accepted

/-! NodeC path reads in the full terminal experiment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS29
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw
open AspisR1 AspisR1.BinMerkle32Path AspisR1.OraclePortFrozenOrder
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft AspisR1.OraclePortStoredExperimentC4
open AspisR1.OraclePortStoredAdmissionC4 AspisR1.OraclePortStoredDecisionDraftC4
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem decision_read (D : LiteralByteProtocol.Decoder) (d : Decision)
    (P : Prover) (H : Bytes → State) (a : Bytes)
    (read : Read (eval H (d (input P H).stored (reached40 D P H) (terminal40 P H))).1 a) :
    Read (eval H (HitMass.original D d P)).1 a := by
  rw [HitMass.original_eval]
  change Read ((eval H P).1 ++ (eval H (AspisR33.Decision.verifier D (input P H).stored
    (d (input P H).stored) (input P H).statement (input P H).proof)).1) a
  rw [AspisR33.Decision.verifier_eval]
  dsimp only
  simp only [Read,List.map_append,List.mem_append]
  exact Or.inr (Or.inr read)

theorem accepted_paths_terminal (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State)
    (ha : (eval H (HitMass.original D (decision separatedNode) P)).2.2 = true) :
    ∃ p q, parseReachedS (input P H).stored (reached40 D P H) = some p ∧
      queries (take33 (reached40 D P H)) = some q ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          AspisRR.RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: AspisRR.RoundKS23.trace path (H (leaf p kind pos)) H),
            Read (eval H (HitMass.original D (decision separatedNode) P)).1 a := by
  obtain ⟨p,q,hp,hq,paths⟩ := AspisRR.RoundKS28.accepted_nodeC_paths D P H ha
  obtain ⟨p',q',guard,len,hp',hq',_,_⟩ := AspisRR.RoundKS22.accepted_parts separatedNode D P H ha
  have psame : p' = p := Option.some.inj (hp'.symm.trans hp)
  have qsame : q' = q := Option.some.inj (hq'.symm.trans hq)
  subst p'; subst q'
  refine ⟨p,q,hp,hq,?_⟩
  intro kind hk pos hpos
  obtain ⟨path,root,reads⟩ := paths kind hk pos hpos
  refine ⟨path,root,?_⟩
  intro a mem
  apply decision_read D (decision separatedNode) P H a
  simpa only [AspisRR.RoundKS14.decision,if_pos (And.intro guard len),hp,hq,eval_bind,eval,List.append_nil]
    using reads a mem

#print axioms decision_read
#print axioms accepted_paths_terminal
end AspisRR.RoundKS29
end
