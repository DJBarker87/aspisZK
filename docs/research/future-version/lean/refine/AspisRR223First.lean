import AspisRR219First
import AspisRR222Verifier
import AspisRR26VisitTrace

/-! Round 223, item 3 (two bridges for `ProverFirstPaid`).

* `firstMark_mark_false`: if the first read of `a` along a marked trace tree `mark choose P` is
  unpaid, then some entry of the run's log with address `a` has an origin that `choose` marks
  unpaid.  (So a paid-first-read statement fails only through an honest-origin read of `a`.)
* `firstCell_in_rows`: the first cell of row `n` of the forged proof's chain is read in the row part
  `rowsR33 ... 40 0` of the verifier's log, at some index.

Both are generic; neither refers to the experiment's fixture. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round223
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open AspisRR.Round219
attribute [local instance] Classical.propDecidable

theorem firstMark_mark_false {Tape O : Type} (H : Bytes → State) (choose : Origin → Bool)
    (a : Bytes) :
    ∀ (P : Trace Tape O), a ∈ (run H P).1.map Prod.fst →
      firstMark H a (mark choose P) = false →
      ∃ (i : Nat) (u : State) (o : Origin), (run H P).1[i]? = some (a, u) ∧
        (run H P).2.2.1[i]? = some o ∧ choose o = false := by
  intro P
  induction P with
  | done o => intro h; simp [run] at h
  | ask origin b next ih =>
    intro hmem hfm
    by_cases hba : b = a
    · subst hba
      simp only [mark, firstMark, if_true] at hfm
      exact ⟨0, H b, origin, by simp [run], by simp [run], hfm⟩
    · simp only [mark, firstMark, hba, if_false] at hfm
      have hmem' : a ∈ (run H (next (H b))).1.map Prod.fst := by
        simp only [run, List.map_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact absurd h.symm hba
        · exact h
      obtain ⟨i, u, o, h1, h2, h3⟩ := ih (H b) hmem' hfm
      exact ⟨i + 1, u, o, by simpa [run] using h1, by simpa [run] using h2, h3⟩
  | visit x h r next ih =>
    intro hmem hfm
    simp only [mark] at hfm
    exact ih (by simpa [run] using hmem) hfm

theorem firstCell_mem {I A C : Type} [DecidableEq I] [Inhabited A] (H : I → A)
    (s : Sampler I A C) (a : I) (ha : firstCell s = some a) :
    a ∈ (eval H s.toProgram).1.map Prod.fst := by
  cases s with
  | done c => cases ha
  | ask i k =>
      simp only [FS2.firstCell, Option.some.injEq] at ha
      subst i
      exact List.mem_cons_self ..
  | multi c cs nd k =>
      simp only [FS2.firstCell, Option.some.injEq] at ha
      subst c
      exact List.mem_cons_self ..

theorem rows_cover (pr : AspisR33.ProtocolR33) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) :
    ∀ (k i : Nat) (P : LiteralTranscript.Prefix),
      P = AspisR33.transcriptR33 pr stored H pub pf i →
      ∀ n, i ≤ n → n < i + k →
        ∀ q ∈ (eval H (AspisR33.chainR33 pr stored H pub pf n).toProgram).1,
          q ∈ (eval H (AspisR33.rowsR33 pr stored pf k i P)).1 := by
  intro k
  induction k with
  | zero => intro i P _ n h1 h2; omega
  | succ k ih =>
    intro i P hP n h1 h2 q hq
    subst hP
    simp only [AspisR33.rowsR33, eval_bind, List.mem_append]
    by_cases hni : n = i
    · subst hni
      left
      exact hq
    · right
      have e : (AspisR33.transcriptR33 pr stored H pub pf i).ext
          (pr.msg stored pf i (AspisR33.transcriptR33 pr stored H pub pf i))
          (eval H (pr.samp i (AspisR33.transcriptR33 pr stored H pub pf i)
            (pr.msg stored pf i (AspisR33.transcriptR33 pr stored H pub pf i))).toProgram).2 =
          AspisR33.transcriptR33 pr stored H pub pf (i + 1) := rfl
      exact ih (i + 1) _ e n (by omega) (by omega) q hq

/-- The first cell of row `n` of the forged proof's chain is read in the row part of the
verifier's log. -/
theorem firstCell_in_rows (D : LiteralByteProtocol.Decoder) (stored : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (n : Nat) (hn : n < 40)
    (a : Bytes)
    (h : firstCell (AspisR33.chainR33 (AspisR33.pr D) stored H pub pf n) = some a) :
    ∃ (j : Nat) (u : State),
      (eval H (AspisR33.rowsR33 (AspisR33.pr D) stored pf 40 0 ⟨pub, []⟩)).1[j]? = some (a, u) := by
  obtain ⟨⟨a', u⟩, hq, rfl⟩ := List.mem_map.mp (firstCell_mem H _ a h)
  have hmem := rows_cover (AspisR33.pr D) stored H pub pf 40 0 ⟨pub, []⟩ rfl n (by omega)
    (by omega) _ hq
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  exact ⟨j, u, hj⟩

#print axioms firstMark_mark_false
#print axioms firstCell_mem
#print axioms rows_cover
#print axioms firstCell_in_rows
end AspisRR.Round223
end
