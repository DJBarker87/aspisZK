import AspisRR228View

/-! A nonempty submission list has a final submission block. -/
set_option autoImplicit false
namespace AspisRR.Round304
open FS FS2 AspisR1
open AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226
open AspisRR.Round228

theorem exists_last_submission (bs : List KBlk) (h : bs.filter KBlk.isSub ≠ []) :
    ∃ pre post L inp ok V,
      bs = pre ++ KBlk.sub L inp ok V :: post ∧ post.filter KBlk.isSub = [] := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    by_cases hr : bs.filter KBlk.isSub = []
    · cases b with
      | adv L => simp [hr] at h
      | call S CL v => simp [hr] at h
      | sub L inp ok V => exact ⟨[], bs, L, inp, ok, V, rfl, hr⟩
    · obtain ⟨pre, post, L, inp, ok, V, he, hp⟩ := ih hr
      exact ⟨b :: pre, post, L, inp, ok, V, by simp [he], hp⟩

/-- Every positive-submission run has a final submission block in its block witness. -/
theorem genNK_last_block {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (hk : 0 < k) :
    ∃ pre post L inp ok V,
      (run H (genNK tape C D)).1 = (pre ++ KBlk.sub L inp ok V :: post).flatMap KBlk.log ∧
      (run H (genNK tape C D)).2.1.subs =
        (pre ++ KBlk.sub L inp ok V :: post).filterMap KBlk.subRec ∧
      post.filter KBlk.isSub = [] := by
  obtain ⟨bs, lg, _, _, subs, _, count, _⟩ := genNK_blocks tape C D H
  have hn : bs.filter KBlk.isSub ≠ [] := by
    intro hz
    rw [hz] at count
    simp at count
    omega
  obtain ⟨pre, post, L, inp, ok, V, he, hp⟩ := exists_last_submission bs hn
  exact ⟨pre, post, L, inp, ok, V, he ▸ lg, he ▸ subs, hp⟩

#print axioms exists_last_submission
#print axioms genNK_last_block
end AspisRR.Round304
