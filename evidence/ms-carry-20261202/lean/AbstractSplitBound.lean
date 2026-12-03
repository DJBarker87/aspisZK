import AbstractCutBound

/-! Averaging a per-slice bound over an outer law and an outer uniform
average. All Fintype instances are implicit arguments, taken from the goal;
the inner bound may be stated at any other instance of the same type. -/
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.FiniteLaw
open HonestCall PTOP.PrivacyGame PTOP.PrivacyGame.Chain
set_option autoImplicit false

theorem average_inst {X : Type} (i1 i2 : Fintype X) (f : X → ℚ) :
    @average X i1 f = @average X i2 f := by
  rw [Subsingleton.elim i1 i2]

theorem split_bound {O : Type} {X Y : O → Type} {iX : ∀ o, Fintype (X o)} {iY : ∀ o, Fintype (Y o)}
    (iY' : ∀ o, Fintype (Y o)) (Lo : Law O) (fR fS bR bS : ∀ o, X o → Y o → ℚ) (L : ℚ)
    (hne : ∀ o, Nonempty (X o))
    (inner : ∀ o x, |@average (Y o) (iY' o) (fR o x) - @average (Y o) (iY' o) (fS o x)| ≤
      L + @average (Y o) (iY' o) (bR o x) + 2 * @average (Y o) (iY' o) (bS o x)) :
    |expectation Lo (fun o => @average (X o) (iX o) (fun x => @average (Y o) (iY o) (fR o x))) -
      expectation Lo (fun o => @average (X o) (iX o) (fun x => @average (Y o) (iY o) (fS o x)))| ≤
      L + expectation Lo (fun o => @average (X o) (iX o) (fun x => @average (Y o) (iY o) (bR o x))) +
        2 * expectation Lo (fun o => @average (X o) (iX o) (fun x => @average (Y o) (iY o) (bS o x))) := by
  have inner' : ∀ o x, |@average (Y o) (iY o) (fR o x) - @average (Y o) (iY o) (fS o x)| ≤
      L + @average (Y o) (iY o) (bR o x) + 2 * @average (Y o) (iY o) (bS o x) := by
    intro o x
    rw [average_inst (iY o) (iY' o), average_inst (iY o) (iY' o), average_inst (iY o) (iY' o),
      average_inst (iY o) (iY' o)]
    exact inner o x
  have mid : ∀ o, |@average (X o) (iX o) (fun x => @average (Y o) (iY o) (fR o x)) -
      @average (X o) (iX o) (fun x => @average (Y o) (iY o) (fS o x))| ≤
      L + @average (X o) (iX o) (fun x => @average (Y o) (iY o) (bR o x)) +
        2 * @average (X o) (iX o) (fun x => @average (Y o) (iY o) (bS o x)) := by
    intro o
    haveI := hne o
    rw [← average_sub]
    refine le_trans (average_abs_le _ _ (inner' o)) ?_
    rw [average_add, average_add, average_smul, average_const]
  rw [← expectation_sub]
  refine le_trans (expectation_abs_le _ _ _ mid) ?_
  rw [expectation_add, expectation_add, expectation_smul, expectation_const]

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.split_bound
