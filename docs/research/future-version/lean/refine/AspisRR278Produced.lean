import AspisRR274Rational
import AspisRR244Binding

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round278
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Operational AspisRR.VisitTrace
open OraclePortStoredExperimentC4 AspisRR.Round226 AspisRR.Round228 AspisRR.Round272

/-- Roots drawn by the honest invocations in the given campaign blocks. -/
def blockRoots (bs : List KBlk) : List State :=
  (bs.flatMap KBlk.vis).flatMap fun w =>
    (Round47.drawn w.publicInput w.history w.call).roots

/-- The concrete block cut can only remove roots drawn by honest calls. -/
theorem blockRoots_cut_subset (bs : List KBlk) :
    ∀ x, x ∈ blockRoots (cut bs) → x ∈ blockRoots bs := by
  obtain ⟨tail, eq, _⟩ := cut_tail bs
  intro x hx
  rw [eq]
  simp only [blockRoots, List.flatMap_append] at hx ⊢
  exact List.mem_append_left _ hx

/-- Roots drawn before the concrete cut are among the roots of the full
    genNK run's honest invocations. -/
theorem genNK_cut_roots_subset {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ∃ bs : List KBlk,
      (run H (genNK tape C D)).2.2.2 = bs.flatMap KBlk.vis ∧
      ∀ x, x ∈ blockRoots (cut bs) →
        x ∈ ((run H (genNK tape C D)).2.2.2.flatMap fun w =>
          (Round47.drawn w.publicInput w.history w.call).roots) := by
  obtain ⟨bs, _, _, vs, _, _, _, _⟩ := genNK_blocks tape C D H
  refine ⟨bs, vs, ?_⟩
  intro x hx
  rw [vs]
  exact blockRoots_cut_subset bs x hx

#print axioms blockRoots_cut_subset
#print axioms genNK_cut_roots_subset
end AspisRR.Round278
end
