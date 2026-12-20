import F2NightDenseNormalization

/-! Meter the continuation after dense elimination, including normalization refusal. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly CompPoly.DenseMatrix CompPoly.GuruswamiSudan
open AspisR1.GSConcreteInterpolation

inductive InterpolationOp where
  | matrixCell | freeColumnCandidate | basisCell | pivotComparison
  | normalizeZeroTest | division | monomial
  | elimination (op : EliminationOp)
deriving DecidableEq

abbrev InterpolationWork := InterpolationOp → Nat

def InterpolationOp.pick (op : InterpolationOp) (matrixCells : Nat)
    (kernel : DenseWitnessWork) (norm : NormalizationWork) : Nat :=
  match op with
  | .matrixCell => matrixCells
  | .freeColumnCandidate => kernel.freeColumnCandidates
  | .basisCell => kernel.basisCells
  | .pivotComparison => kernel.pivotComparisonCap
  | .normalizeZeroTest => norm.zeroTests
  | .division => norm.divisions
  | .monomial => norm.monomialVisits
  | .elimination step => kernel.elimination step

def InterpolationOp.cap (op : InterpolationOp) (rows cols : Nat) : Nat :=
  match op with
  | .matrixCell => rows * cols
  | .freeColumnCandidate => cols
  | .basisCell => cols * cols
  | .pivotComparison => (cols + cols * cols) * (cols + 1)
  | .normalizeZeroTest => cols + 1
  | .division | .monomial => cols
  | .elimination step => (cols + 1) * step.stepCap rows cols

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]

def finishMetered (basis : Array CBivariate.Monomial) (cells : Nat)
    (kernel : Option (Array K) × DenseWitnessWork) :
    Option (CBivariate K) × InterpolationWork :=
  match kernel.1 with
  | none => (none, fun op => op.pick cells kernel.2 noNormalization)
  | some v =>
    let normalized := normalizeMetered basis v
    (normalized.1, fun op => op.pick cells kernel.2 normalized.2)

omit [LawfulBEq K] [DecidableEq K] in
private theorem pivotCount_le (fuel rows cols col row : Nat) (data : Array K) (pivots : Array Nat) :
    (rrefLoopData fuel rows cols col row data pivots).2.size ≤ pivots.size + fuel := by
  induction fuel generalizing col row data pivots with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [rrefLoopData]
    split
    · cases findPivotRowData rows cols row col data with
      | none =>
        exact (ih _ _ _ _).trans (Nat.add_le_add_left (Nat.le_add_right fuel 1) _)
      | some pivotRow =>
        have h := ih (col + 1) (row + 1)
          (normalizeAndEliminateData rows cols row col (swapRowsData cols pivotRow row data)) (pivots.push col)
        simpa only [Array.size_push, Nat.add_right_comm, Nat.add_assoc] using h
    · exact Nat.le_add_right _ _

omit [LawfulBEq K] [DecidableEq K] in
private theorem witnessMetered_pivot_le (M : DenseMatrix K) :
    (witnessMetered M).2.pivotCount ≤ M.cols + 1 := by
  cases M with
  | mk rows cols data =>
    change (rrefMeteredLoop (cols + 1) rows cols 0 0 data #[]).1.2.size ≤ cols + 1
    rw [(rrefMeteredLoop_spec (cols + 1) rows cols 0 0 data #[]).1]
    simpa only [Array.size_empty, Nat.zero_add] using pivotCount_le (cols + 1) rows cols 0 0 data #[]

private theorem initialMetered_normalization (M : DenseMatrix K)
    (basis : Array CBivariate.Monomial) (v : Array K)
    (h : (witnessMetered M).1 = some v) (hb : basis.size = M.cols) :
    let norm := (normalizeMetered basis v).2
    norm.zeroTests ≤ M.cols + 1 ∧ norm.divisions ≤ M.cols ∧ norm.monomialVisits ≤ M.cols := by
  rw [(witnessMetered_spec M).1] at h
  have hw : v.size = M.cols := (denseLinearKernelContext K).witness_width h
  obtain ⟨_, hz, hd, hm⟩ := normalizeMetered_spec basis v
  exact ⟨by simpa only [hw] using hz, by simpa only [hw] using hd, hm.trans_eq hb⟩

attribute [local irreducible] witnessMetered normalizeMetered

theorem finishMetered_result (basis : Array CBivariate.Monomial) (cells : Nat)
    (kernel : Option (Array K) × DenseWitnessWork) :
    (finishMetered basis cells kernel).1 = kernel.1.bind
      (normalizeInterpolationPolynomialOnBasis? basis) := by
  unfold finishMetered
  cases kernel.1 with
  | none => rfl
  | some v => exact (normalizeMetered_spec basis v).1

theorem finishMetered_dense (basis : Array CBivariate.Monomial) (M : DenseMatrix K) :
    (finishMetered basis M.data.size (witnessMetered M)).1 =
      (normalizeInterpolationPolynomialOnBasis? basis =<<
        (denseLinearKernelContext K).homogeneousWitness M) := by
  have hw : (witnessMetered M).1 = (denseLinearKernelContext K).homogeneousWitness M :=
    (witnessMetered_spec M).1
  exact (finishMetered_result basis M.data.size (witnessMetered M)).trans
    (congrArg (fun o : Option (Array K) => normalizeInterpolationPolynomialOnBasis? basis =<< o) hw)

attribute [local irreducible] finishMetered normalizeInterpolationPolynomialOnBasis?

private theorem InterpolationOp.pick_le (op : InterpolationOp) (rows cols cells : Nat)
    (w : DenseWitnessWork) (n : NormalizationWork)
    (hcells : cells = rows * cols)
    (he : ∀ step, w.elimination step ≤ (cols + 1) * step.stepCap rows cols)
    (hf : w.freeColumnCandidates = cols) (hb : w.basisCells ≤ cols * cols)
    (hp : w.pivotCount ≤ cols + 1)
    (hn : n.zeroTests ≤ cols + 1 ∧ n.divisions ≤ cols ∧ n.monomialVisits ≤ cols) :
    op.pick cells w n ≤ op.cap rows cols := by
  cases op
  · exact hcells.le
  · exact hf.le
  · exact hb
  · exact Nat.mul_le_mul (Nat.add_le_add hf.le hb) hp
  · exact hn.1
  · exact hn.2.1
  · exact hn.2.2
  · exact he _

theorem finishMetered_bounds (basis : Array CBivariate.Monomial) (M : DenseMatrix K)
    (hbasis : basis.size = M.cols) (hdata : M.data.size = M.rows * M.cols) (op : InterpolationOp) :
    (finishMetered basis M.data.size (witnessMetered M)).2 op ≤ op.cap M.rows M.cols := by
  let kernel := witnessMetered M
  obtain ⟨_, he, hf, hb⟩ := witnessMetered_spec M
  have hp := witnessMetered_pivot_le M
  have hbound (norm : NormalizationWork)
      (hn : norm.zeroTests ≤ M.cols + 1 ∧ norm.divisions ≤ M.cols ∧ norm.monomialVisits ≤ M.cols) :
      op.pick M.data.size kernel.2 norm ≤ op.cap M.rows M.cols :=
    op.pick_le _ _ _ _ _ hdata he hf hb hp hn
  unfold finishMetered
  cases h : kernel.1 with
  | none => exact hbound noNormalization ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | some v => exact hbound _ (initialMetered_normalization M basis v h hbasis)

def meterDenseMatrix (basis : Array CBivariate.Monomial) (M : DenseMatrix K) :
    Option (CBivariate K) × InterpolationWork :=
  finishMetered basis M.data.size (witnessMetered M)

theorem meterDenseMatrix_spec (basis : Array CBivariate.Monomial) (M : DenseMatrix K)
    (hcols : basis.size = M.cols) (hcells : M.data.size = M.rows * M.cols) :
    (meterDenseMatrix basis M).1 =
      (normalizeInterpolationPolynomialOnBasis? basis =<< (denseLinearKernelContext K).homogeneousWitness M) ∧
      ∀ op, (meterDenseMatrix basis M).2 op ≤ op.cap M.rows M.cols :=
  ⟨finishMetered_dense basis M, finishMetered_bounds basis M hcols hcells⟩

#print axioms finishMetered_result
#print axioms finishMetered_dense
#print axioms finishMetered_bounds
#print axioms meterDenseMatrix_spec

end AspisE2E.F2Night
