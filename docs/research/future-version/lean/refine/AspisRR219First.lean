import AspisRR218Paid

/-! Round 219, item 3 (reshaped): the first occurrence of an address in a marked trace.

`MarkedMass.Hit` charges a decoded start at the FIRST read of its address in the trace, and
attributes it to the mark of that read.  `firstMark H a q` is that mark: the mark of the first
`ask` of address `a` on the path of the oracle `H` through the marked tree `q`.

`hit_of_first_paid`: if the first read of `a` is paid, a start at `a` whose chain reaches the
classifier is a `Hit`.  This is the marked analogue of `hitsChain3_of_first`; it is the bridge
from "the forged proof's own chain start is read first by an adversary or verifier read" to the
restricted event `prefixHitAdv`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round219
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.MarkedMass AspisRR.Round218
attribute [local instance] Classical.propDecidable

variable {X M C I A Y O : Type} [DecidableEq I] [Inhabited A]

/-- The mark of the first read of `a` on the path of `H` through `q`; `false` if `a` is not read. -/
def firstMark (H : I → A) (a : I) : Marked I A O → Bool
  | .done _ => false
  | .ask paid i next => if i = a then paid else firstMark H a (next (H i))

theorem hit_of_first_paid (dec : Dec X M C I A Y)
    (bad : Prefix X M C → M → Table I A → C → Prop) (H : I → A) (a : I) :
    ∀ (q : Marked I A O) (t : Table I A),
      a ∈ (eval H (erase q)).1.map Prod.fst → t a = none → firstMark H a q = true →
      (∃ own pend g P m c, dec a (tableBefore t (eval H (erase q)).1 a) = some (own, pend, g) ∧
        bfollow g (traceFrom (eval H (erase q)).1 a) own pend
          (tableBefore t (eval H (erase q)).1 a) = some (P, m, c) ∧
        bad P m (tableBefore t (eval H (erase q)).1 a) c) →
      Hit dec bad q t (eval H (erase q)).1 := by
  intro q
  induction q with
  | done o =>
    intro t hmem
    simp [erase, eval] at hmem
  | ask paid i next ih =>
    intro t hmem hnone hfm hdata
    by_cases hia : i = a
    · subst hia
      have hp : paid = true := by simpa [firstMark] using hfm
      subst hp
      simp only [erase, eval, tableBefore, traceFrom, ite_true] at hdata ⊢
      refine Or.inl ⟨rfl, hnone, ?_⟩
      exact hdata
    · simp only [erase, eval, tableBefore, traceFrom, hia, ite_false] at hdata hmem ⊢
      refine Or.inr (ih (H i) (put t i (H i)) ?_ ?_ ?_ hdata)
      · simp only [List.map_cons, List.mem_cons] at hmem
        rcases hmem with h | h
        · exact absurd h.symm hia
        · exact h
      · simp [put, Ne.symm hia, hnone]
      · simpa [firstMark, hia] using hfm

#print axioms hit_of_first_paid
end AspisRR.Round219
end
