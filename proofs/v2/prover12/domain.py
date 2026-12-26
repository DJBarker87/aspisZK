"""Separate the proven SHA replies from the interior counter ranges."""
from seeds import recording, NEW, HEADER, END


def source():
    groups = recording.groups
    out = ["import Seeds12" + HEADER, """
open V2.Prover10 V2.Prover11

inductive Draw : Bytes → Prop"""]
    for n, _, size, width in groups:
        out.append(f"  | {n} (j : ℕ) (lo : 0 < j) (hi : j < {size-1}) : Draw ({n}Pre ++ le{8*width} j)")
    out.append("""
theorem initial_outside : Agrees (fun k => Initial k ∧ ¬ Draw k) Events.combined sha256Real := by
  rintro k ⟨key,off⟩
  cases key""")
    for name in recording.fixed:
        proof = "new" + name if name in NEW else "V2.Prover8." + name
        out.append(f"  · exact Events.initial.{name}_eq.trans (congrArg blockOfBytes {proof}_hash).symm")
    for n, _, size, _ in groups:
        pre = "expand" if n == "legacy" else n
        out.append(f"""  · rename_i j hj
    rw [Events.initial.{n}_eq j hj]
    by_cases z : j = 0
    · subst j
      exact (congrArg blockOfBytes V2.Prover8.{pre}Start_hash).symm
    by_cases e : j = {size-1}
    · subst j
      exact (congrArg blockOfBytes V2.Prover8.{pre}End_hash).symm
    exact (off (Draw.{n} j (by omega) (by omega))).elim""")
    out.append("""
def pending (k : Bytes) :=
  Draw k ∨ ((∃ d, some (k,d) ∈ Events.events) ∧ ¬ Frames.Needs Frames.fixture k)

theorem outside : Agrees (fun k => ¬ pending k) corrected sha256Real := by
  intro k hk
  by_cases key : Selected k
  · rw [corrected,extendSHA,ite_eq_left key]
    rcases key with init | ev
    · exact initial_outside k ⟨init,fun d => hk (.inl d)⟩
    · exact (Frames.reads_iff _ Frames.answered).mp real_reads k
        (Classical.byContradiction fun miss => hk (.inr ⟨ev,miss⟩))
  · rw [corrected,extendSHA,ite_eq_right key]

abbrev narrow := extendSHA Draw Events.combined

theorem answers : Answers narrow := by
  apply (initial_iff Events.initial).mpr
  intro k key
  unfold narrow extendSHA
  split
  · rfl
  · exact initial_outside k ⟨key,‹_›⟩

theorem frames : Frames.Reads Frames.fixture narrow := by
  apply (Frames.reads_iff _ Frames.answered).mpr
  intro k key
  unfold narrow extendSHA
  split
  · rfl
  · exact (Frames.reads_iff _ Frames.answered).mp real_reads k key

theorem exact_draws : narrow = sha256Real ↔ Interior := by
  constructor
  · intro h
    exact initial_iff_interior.mp (h ▸ answers)
  · intro h
    refine (extension_iff _ _).mpr fun k hk =>
      (initial_iff Events.initial).mp (initial_iff_interior.mpr h) k ?_
    cases hk""")
    for n, _, _, _ in groups:
        out.append(f"    · exact .{n} _ (by omega)")
    out.append("""
#print axioms initial_outside
#print axioms outside
#print axioms answers
#print axioms frames
#print axioms exact_draws""")
    return "\n".join(out) + END


if __name__ == "__main__":
    recording.emit([("Domain12", source())])
