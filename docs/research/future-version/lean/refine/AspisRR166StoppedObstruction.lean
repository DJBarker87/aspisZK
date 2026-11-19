import AspisRR166AdaptiveLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round166
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

variable {I A O : Type} [DecidableEq I]

/-- The current syntactic certificate cannot skip a cached left read. -/
theorem fresh_cached_right (D : I → I → (A ≃ A) → Prop) (i : I)
    (p : A → Program I A O) (q : Program I A O) (t u : Table I A) (a : A)
    (cached : t i = some a) (coverage : FreshCoverage D (.ask i p) q t u) :
    u i = some a := by
  cases coverage with
  | retained i b p q t u input left right next =>
    have eq : b = a := Option.some.inj (left.symm.trans cached)
    simpa only [eq] using right
  | fresh i j e p q t u input left right next =>
    rw [cached] at left
    cases left

theorem stopped_cached_right (D : I → I → (A ≃ A) → Prop) (i : I)
    (p : A → Program I A (Option O)) (q : Program I A (Option O))
    (t u : Table I A) (a : A) (cached : t i = some a)
    (coverage : Round132.StoppedCoverage D (.ask i p) q t u) : u i = some a := by
  cases coverage with
  | covered p q t u h => exact fresh_cached_right D i _ q t u a cached h
  | retained i b p q t u input left right next =>
    have eq : b = a := Option.some.inj (left.symm.trans cached)
    simpa only [eq] using right
  | fresh i j e p q t u input left right next =>
    rw [cached] at left
    cases left

/-- Even a completely discarded honest answer cannot use this reference
certificate across every installed label. Public output is constant here.
This refutes the universal certificate construction, not statistical hiding
and not the terminal-arm target on the complete END premise class. -/
theorem installed_read_no_stopped_reference (i : Bytes)
    (D : Bytes → Bytes → (State ≃ State) → Prop)
    (q : Program Bytes State (Option Unit)) (u : Table Bytes State) :
    ¬ (∀ label : State, Round132.StoppedCoverage D
      (.ask i (fun _ => .done (some ()))) q (put emptyTable i label) u) := by
  intro coverage
  have atZero := stopped_cached_right D i (fun _ => .done (some ())) q
    (put emptyTable i 0) u 0 (by simp [put]) (coverage 0)
  have atOne := stopped_cached_right D i (fun _ => .done (some ())) q
    (put emptyTable i (fun _ => 1)) u (fun _ => 1) (by simp [put]) (coverage (fun _ => 1))
  have eq : (0 : State) = (fun _ => 1) := Option.some.inj (atZero.symm.trans atOne)
  have cell := congrFun eq 0
  norm_num at cell

/-- The same example really has label-independent public output. Therefore
absence of the above certificate alone is not a failure of a hiding law. -/
theorem discarded_read_public_law (i : Bytes) (label : State) :
    lazyMean (.ask i (fun _ : State => .done (some ()))) (put emptyTable i label)
      (fun r => if r.2 = some () then (1:ℚ) else 0) = 1 := by
  simp [lazyMean,put]

#print axioms fresh_cached_right
#print axioms stopped_cached_right
#print axioms installed_read_no_stopped_reference
#print axioms discarded_read_public_law
end AspisRR.Round166
end
