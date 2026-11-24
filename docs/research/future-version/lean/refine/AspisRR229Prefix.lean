import AspisRR228Class
import AspisRR223Forged

/-! Accepted verifier rows on a selected submission prefix of the interleaved campaign. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round229
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.Round222 AspisRR.Round226 AspisRR.Round228

/-- The accepted rows of any submission, in the prefix ending with its verifier pass. -/
theorem genNK_forged_rows_chained_PL {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).1 = bs.flatMap KBlk.log ∧
      ∀ (pre post : List KBlk) (L : List (Bytes × State)) (inp : Input)
        (V : List (Bytes × State)),
        bs = pre ++ KBlk.sub L inp true V :: post →
        let before := pre.flatMap KBlk.log ++ L
        let rows := (eval H (AspisR33.rowsR33 (AspisR33.pr D) inp.stored inp.proof 40 0
          ⟨inp.statement, []⟩)).1
        ∃ (root : State) (T : List (Bytes × State)),
          V = rows ++ T ∧
          LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof 0) = .initial root ∧
          (∀ i, i < 40 → ∀ m,
            LiteralTranscript.erase (MS D inp.stored H inp.statement inp.proof i) = .payload m →
            PL D inp.stored H inp.statement inp.proof i = m.val) ∧
          ∀ i a u, i < rows.length → (before ++ V)[before.length + i]? = some (a,u) →
            RowRead inp.statement (before ++ V) root (PL D inp.stored H inp.statement inp.proof)
              (before.length + i) a u := by
  obtain ⟨bs, lg, _, _, _, _, _, good⟩ := genNK_blocks tape C D H
  refine ⟨bs, lg, ?_⟩
  intro pre post L inp V eq before rows
  have hv := good_sub_splitK tape D H pre post L inp true V 0 (by rw [← eq]; exact good)
  have hv1 : V = (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).1 := by
    have := congrArg Prod.fst hv
    exact this
  have ha : (eval H (AspisR33.Decision.verifier D inp.stored
      (AspisR33.dV_aspisR33 inp.stored) inp.statement inp.proof)).2 = true := by
    have := congrArg Prod.snd hv
    exact this.symm
  obtain ⟨root, T, h0, hV, _, _, _, hP⟩ :=
    accepted_verifier_chained D inp.stored H inp.statement inp.proof ha before
  obtain ⟨root', h0', hpl, _⟩ := verifier_rows_chained D inp.stored H inp.statement inp.proof
    (accepted_rowShape D inp.stored H inp.statement inp.proof ha)
  have e : root' = root := by
    have := h0'.symm.trans h0
    injection this
  subst root'
  refine ⟨root, T, ?_, h0, hpl, ?_⟩
  · rw [hv1, hV]
  · rw [hv1]
    exact hP

#print axioms genNK_forged_rows_chained_PL
end AspisRR.Round229
end
