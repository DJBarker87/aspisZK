import AspisRRSalt72Stages

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt73
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49

/-- Two independently indexed completed stages do not in general form a
well-formed concatenated run: the second marker still points to index zero. -/
theorem two_stages_unshifted (t u : Tree) (different : t ≠ u)
    (id₁ id₂ : CommitmentId) (a b : Nat → Leaf) (K : Bytes → State)
    (x : Public) (h : History) :
    ¬ RoundSalt55.WellFormedTree nodeC x h
      ⟨[], completed nodeC t id₁ a K 0 ++ completed nodeC u id₂ b K 0, none⟩ := by
  intro wf
  have marker := wf.2.2 3 id₂ u 0 0 (K (b 0).address) (by rfl)
  obtain ⟨build, idx, _, valid, _⟩ := marker
  cases build with
  | leaf j l =>
    simp only [Round50.TreeBuild.event] at idx
    subst j
    obtain ⟨_, _, _, v, p, c, o, hit, _⟩ := valid
    change some (SEvent.commit t (a 0) (K (a 0).address) false false (K (a 0).address, [])) =
      some (SEvent.commit u l v p c o) at hit
    cases hit
    exact different rfl

#print axioms two_stages_unshifted
end AspisRR.RoundSalt73
end
