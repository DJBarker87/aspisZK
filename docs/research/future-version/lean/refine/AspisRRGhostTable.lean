import AspisRRConditionalTable

/-! Exact finite-coordinate ghost completion against an arbitrary saved cache.
Reserved addresses are fixed BEFORE the independent label/oracle draws.
This ordering is a real restriction: an adaptive payload provider still needs
its chronological source join; fresh addresses alone do not discharge it. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.GhostTable
open AspisV8R19.OracleResampling AspisV8R19.MemoizedProgramLaw
open AspisV8PairedCommitment AspisRR.ConditionalTable
variable {I A O : Type} [DecidableEq I]

/-- Replace just the reserved coordinates, keeping the rest of the tape. -/
def splice (reserved : Finset I) (H : I → A) (labels : reserved → A) : I → A :=
  fun i => if hi : i ∈ reserved then labels ⟨i,hi⟩ else H i

/-- Swap every reserved oracle coordinate with its ghost label coordinate.
The operation is an involution, hence preserves the ORIGINAL product law. -/
def swap (reserved : Finset I) : ((I → A) × (reserved → A)) ≃
    ((I → A) × (reserved → A)) where
  toFun p := (splice reserved p.1 p.2, fun i => p.1 i)
  invFun p := (splice reserved p.1 p.2, fun i => p.1 i)
  left_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ reserved <;> simp [splice,hi]
    · funext i; simp [splice,i.property]
  right_inv p := by
    apply Prod.ext
    · funext i
      by_cases hi : i ∈ reserved <;> simp [splice,hi]
    · funext i; simp [splice,i.property]

/-- Cached entries are immutable; reserving a missing coordinate places its
saved label there. No fresh uniformity is asserted at later disclosure. -/
theorem saved_completion (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none) (H : I → A) (labels : reserved → A) :
    (∀ i a, t i = some a → complete t (splice reserved H labels) i = a) ∧
    (∀ i : reserved, complete t (splice reserved H labels) i = labels i) := by
  constructor
  · intro i a ha; exact complete_cached t _ i a ha
  · intro i
    rw [complete_missing t _ i (fresh i i.property)]
    simp [splice,i.property]

/-- JOINT law of the complete oracle AND all saved labels. Observe can build
all parents, reveal roots, choose later opens, run the final verifier and
extract from its full log. It may also gate/condition on any such disclosure.
No post-selection independence premise is used. -/
theorem completion_law [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (observe : (I → A) → (reserved → A) → ℚ) :
    mean (fun H => mean (fun labels =>
      observe (complete t (splice reserved H labels)) labels)) =
    mean (fun H => observe (complete t H) (fun i => complete t H i)) := by
  have h := mean_equiv (swap (A := A) reserved)
    (fun p => observe (complete t p.1) (fun i => complete t p.1 i))
  simp only [swap, Equiv.coe_fn_mk] at h
  have hs : ∀ H labels, (fun i : reserved =>
      complete t (splice reserved H labels) i) = labels := by
    intro H labels
    funext i
    exact (saved_completion reserved t fresh H labels).2 i
  simp only [hs] at h
  rw [mean_prod (fun H labels => observe (complete t (splice reserved H labels)) labels),
    mean_prod (fun (H : I → A) (_ : reserved → A) =>
      observe (complete t H) (fun i => complete t H i))] at h
  simpa only [mean_const] using h

/-- A causal source program depending on the saved labels inherits the same
joint law, including its entire ordinary query log. A ghost-to-source read
association is still needed; this theorem does not erase installation reads.
On the right p depends on oracle-derived labels: obtaining those labels as
source data requires charged reads. This is not yet a lazy KS algorithm. -/
theorem program_law [Fintype I] [Fintype A] [Nonempty A]
    (reserved : Finset I) (t : Table I A)
    (fresh : ∀ i ∈ reserved, t i = none)
    (p : (reserved → A) → Program I A O)
    (observe : (reserved → A) → View I A O → ℚ) :
    mean (fun H => mean (fun labels =>
      observe labels (eval (complete t (splice reserved H labels)) (p labels)))) =
    mean (fun H => let labels := fun i : reserved => complete t H i
      observe labels (eval (complete t H) (p labels))) :=
  completion_law reserved t fresh (fun H labels => observe labels (eval H (p labels)))

/-- At an arbitrary chronological cut choose the reserved set from the actual
prefix. Cache conflicts take an explicit failure arm, never an overwrite.
Both sides keep the same prior-table law and joint ghost-label observation.
This does NOT permit choosing reserved addresses after seeing those labels. -/
theorem stopped_cut_law [Fintype I] [Fintype A] [Nonempty A]
    (pre : Program I A O) (t : Table I A)
    (reserve : View I A O → Finset I)
    (observe : (r : View I A O) → (I → A) → (reserve r → A) → ℚ)
    (failure : View I A O → ℚ) :
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, AspisRR.LazyContext.finalTable t r.1 i = none then
        mean (fun H => mean (fun labels => observe r
          (complete (AspisRR.LazyContext.finalTable t r.1)
            (splice (reserve r) H labels)) labels))
      else failure r) =
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, AspisRR.LazyContext.finalTable t r.1 i = none then
        mean (fun H => observe r (complete (AspisRR.LazyContext.finalTable t r.1) H)
          (fun i => complete (AspisRR.LazyContext.finalTable t r.1) H i))
      else failure r) := by
  apply congrArg (lazyMean pre t)
  funext r
  split <;> rename_i hf
  · exact completion_law (reserve r) (AspisRR.LazyContext.finalTable t r.1) hf (observe r)
  · rfl

#check @stopped_cut_law
#print axioms stopped_cut_law
#check @saved_completion
#print axioms saved_completion
#check @completion_law
#print axioms completion_law
#check @program_law
#print axioms program_law
#print axioms swap
end AspisRR.GhostTable
end
