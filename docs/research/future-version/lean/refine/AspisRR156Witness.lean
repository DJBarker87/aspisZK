import AspisRR156Budgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round156
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

def leaf (H : Bytes → State) (a i : Nat) : Leaf :=
  Round89.uniformLeaf (base a) i (H (Round89.uniformAddress (base a)))
    (Round89.uniformValue (base a) H 18)

theorem tracked_calls (H : Bytes → State) :
    (firstTrack H).2.1 = (eval H (Round155.publishedCode (base 0) 0 Round155.fixedPublic (firstHistory H))).2 ∧
    (secondTrack H).2.1 = (eval H (Round155.publishedCode (base 1) 0 Round155.fixedPublic (nextHistory H))).2 := by
  simp only [firstTrack,secondTrack,track_eval,code,(ledger_lengths H).1,(ledger_lengths H).2,and_self]

theorem call_saves (H : Bytes → State) :
    Round49.Saved (firstTrack H).2.1.privateRun .C1 (leaf H 0 0) ∧
    Round49.Saved (firstTrack H).2.1.privateRun .C1 (leaf H 0 1) ∧
    Round49.Saved (secondTrack H).2.1.privateRun .C1 (leaf H 1 0) := by
  rw [(tracked_calls H).1,(tracked_calls H).2]
  have first := Round155.source_shape (base 0) 18 H Round155.fixedPublic
    Round155.fixed_public_source (firstHistory H) (histories_agree H).1
  have second := Round155.source_shape (base 1) 18 H Round155.fixedPublic
    Round155.fixed_public_source (nextHistory H) (histories_agree H).2
  refine ⟨first.2.2.1,?_,second.2.2.1⟩
  have saved := Round89.joint_saved (base 0) H 18 Round155.fixedPublic (firstHistory H)
    (histories_agree H).1 1 (leaf H 0 1) (Round89.uniform_second (base 0) H _ 17)
  change Round49.Saved (eval H (Round155.publishedCodeAt (base 0) 18 0 Round155.fixedPublic (firstHistory H))).2.privateRun
    .C1 (leaf H 0 1)
  rw [Round155.source_eval (base 0) 18 0 H Round155.fixedPublic Round155.fixed_public_source]
  exact saved

/-- The freshness clause has two actual structured carrying witnesses. -/
theorem nonvacuous (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ v w : Invocation SRun,
      (run H (campaign D)).2.2.2 = [v,w] ∧
      Round95.Carries v.call.privateRun (base 0).instanceId ∧
      Round95.Carries w.call.privateRun (base 1).instanceId ∧
      (base 0).instanceId.attempt ≠ (base 1).instanceId.attempt ∧
      Round49.Saved v.call.privateRun .C1 (leaf H 0 0) ∧
      Round49.Saved w.call.privateRun .C1 (leaf H 1 0) ∧
      (leaf H 0 0).salt ≠ (leaf H 1 0).salt ∧ probe = (leaf H 0 0).address := by
  have calls := (actual D H).2.2
  refine ⟨_,_,calls,Round95.saved_carries _ .C1 (leaf H 0 0) (call_saves H).1,
    Round95.saved_carries _ .C1 (leaf H 1 0) (call_saves H).2.2,by decide,
    (call_saves H).1,(call_saves H).2.2,base_salts_distinct,rfl⟩

/-- The unchanged uniform construction necessarily repeats a leaf input. -/
theorem duplicate (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    Round67.DuplicateHonestLeaf (run H (campaign D)) := by
  rw [Round67.DuplicateHonestLeaf,(actual D H).2.2]
  refine ⟨.C1,.C1,leaf H 0 0,leaf H 0 1,?_,?_,?_,rfl⟩
  · exact ⟨_,List.mem_cons_self,(call_saves H).1⟩
  · exact ⟨_,List.mem_cons_self,(call_saves H).2.1⟩
  · intro eq
    have pos := congrArg (fun c : CommitmentId × Tree × Nat => c.2.2) eq
    change (0:Nat) = 1 at pos
    omega

/-- This exact reuse cannot meet any duplicate bound below one. -/
theorem duplicate_mass (D : LiteralByteProtocol.Decoder) :
    Round154.mass (campaign D) Round67.DuplicateHonestLeaf = 1 := by
  unfold Round154.mass
  calc
    _ = lazyMean (Round104.materialize (campaign D)) emptyTable (fun _ => (1:ℚ)) := by
      apply OracleProgramLawExt.lazyMean_eq_of_eval
      intro H
      rw [Round104.materialize_eval]
      simp only [if_pos (duplicate D H)]
    _ = 1 := FS.lazyMean_const _ _ _

theorem duplicate_target_iff (D : LiteralByteProtocol.Decoder) (eps : ℚ) :
    Round154.DuplicateTarget (campaign D) eps ↔ 1 ≤ eps := by
  unfold Round154.DuplicateTarget
  rw [duplicate_mass]

#print axioms tracked_calls
#print axioms call_saves
#print axioms nonvacuous
#print axioms duplicate
#print axioms duplicate_mass
#print axioms duplicate_target_iff
end AspisRR.Round156
end
