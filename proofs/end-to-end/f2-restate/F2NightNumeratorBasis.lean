import InitialForwardEncoderBaseV9
import AspisFormal.CircleNaturalBasis

/-! Field arithmetic in the message-dependent natural-basis fold. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly AspisCircleTensorBinding
open AspisWide.InitialForwardEncoderBaseV9 AspisWide.NaturalBasisComputable

variable {K : Type} [Field K] [BEq K] [LawfulBEq K] [DecidableEq K]
  [NeZero (2 : K)] [Algebra (ZMod AspisCircleGroupOrder.P) K]

/-- Each convolution step maps a scalar product, shifts, then uses padded addition. -/
def rawMulWork (p q : CPolynomial.Raw K) :
    CPolynomial.Raw K × Nat × Nat :=
  p.zipIdx.foldl (fun acc (a, i) =>
    let next := acc.1.addRaw ((q.smul a).mulPowX i)
    (next, acc.2.1 + q.size, acc.2.2 + next.size)) (#[], 0, 0)

omit [BEq K] [LawfulBEq K] [DecidableEq K] [NeZero (2 : K)]
  [Algebra (ZMod AspisCircleGroupOrder.P) K] in
private theorem rawMulWork_fold_value (q : CPolynomial.Raw K)
    (xs : List (K × Nat)) (init : CPolynomial.Raw K × Nat × Nat) :
    (xs.foldl (fun acc (a, i) =>
      let next := acc.1.addRaw ((q.smul a).mulPowX i)
      (next, acc.2.1 + q.size, acc.2.2 + next.size)) init).1 =
      xs.foldl (fun acc (a, i) => acc.addRaw ((q.smul a).mulPowX i)) init.1 := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [List.foldl_cons, ih]

omit [BEq K] [LawfulBEq K] [DecidableEq K] [NeZero (2 : K)]
  [Algebra (ZMod AspisCircleGroupOrder.P) K] in
theorem rawMulWork_value (p q : CPolynomial.Raw K) :
    (rawMulWork p q).1 = p.mulRaw q := by
  simp only [rawMulWork, CPolynomial.Raw.mulRaw, Array.foldl_zipIdx_eq_foldl_toList_zipIdx,
    rawMulWork_fold_value]

omit [NeZero (2 : K)] [Algebra (ZMod AspisCircleGroupOrder.P) K] in
theorem rawMulWork_const (c : K) (q : CPolynomial.Raw K) :
    (rawMulWork (CPolynomial.C c).val q).2 = if c = 0 then (0, 0) else (q.size, q.size) := by
  by_cases hz : c = 0
  · simp only [hz, ite_true]
    have h : (CPolynomial.C (0 : K) : CPolynomial K) = 0 :=
      CPolynomial.ringEquiv.injective (by simp [CPolynomial.toPoly_zero])
    rw [h]
    rfl
  · simp only [hz, ite_false]
    have hc : (CPolynomial.C c).val = (#[c] : CPolynomial.Raw K) :=
      CPolynomial.Raw.Trim.push_trim #[] c hz
    rw [hc]
    simp only [rawMulWork, Array.foldl_zipIdx_eq_foldl_toList_zipIdx]
    change (0 + q.size, 0 + (CPolynomial.Raw.addRaw (#[] : CPolynomial.Raw K)
      ((q.smul c).mulPowX 0)).size) = (q.size, q.size)
    rw [CPolynomial.Raw.add_size]
    simp [CPolynomial.Raw.mulPowX, CPolynomial.Raw.smul]

omit [BEq K] [LawfulBEq K] [DecidableEq K] [NeZero (2 : K)]
  [Algebra (ZMod AspisCircleGroupOrder.P) K] in
private theorem coeffSize_le (p : CPolynomial K) : p.val.size ≤ p.natDegree + 1 := by
  unfold CPolynomial.natDegree
  cases p.val.size with
  | zero => exact Nat.zero_le _
  | succ n => exact Nat.le_refl _

omit [Algebra (ZMod AspisCircleGroupOrder.P) K] in
private theorem basisSize_le (i : Nat) :
    (cNaturalLinePoly (K := K) i).val.size ≤ i + 1 := by
  have hd : (cNaturalLinePoly (K := K) i).natDegree = i := by
    rw [CPolynomial.natDegree_toPoly, cNaturalLinePoly_toPoly]
    exact naturalLinePoly_natDegree (K := K) i
  simpa only [hd] using coeffSize_le (cNaturalLinePoly (K := K) i)

/-- Replay the exact encodeBasis fold with a supplied basis.
Basis generation and trim zero tests are separate charges. -/
def basisFoldWork (basis : Nat → CPolynomial K) :
    (n : Nat) → (Fin (n + 1) → K) → CPolynomial K × Nat × Nat
  | 0, c =>
    let run := rawMulWork (CPolynomial.C (c 0)).val (basis 0).val
    (CPolynomial.ofArray run.1, run.2)
  | n + 1, c =>
    let prev := basisFoldWork basis n (fun i => c i.castSucc)
    let run := rawMulWork (CPolynomial.C (c (Fin.last (n + 1)))).val (basis (n + 1)).val
    let term := CPolynomial.ofArray run.1
    (prev.1 + term, prev.2.1 + run.2.1,
      prev.2.2 + run.2.2 + max prev.1.val.size term.val.size)

private theorem rawMulWork_poly (c : K) (p : CPolynomial K) :
    CPolynomial.ofArray (rawMulWork (CPolynomial.C c).val p.val).1 = CPolynomial.C c * p := by
  apply CPolynomial.ext
  rw [rawMulWork_value]
  rfl

omit [DecidableEq K] [NeZero (2 : K)] [Algebra (ZMod AspisCircleGroupOrder.P) K] in
theorem basisFoldWork_congr (basis other : Nat → CPolynomial K)
    (n : Nat) (c : Fin (n + 1) → K) (h : ∀ i, i ≤ n → basis i = other i) :
    basisFoldWork basis n c = basisFoldWork other n c := by
  induction n with
  | zero => simp only [basisFoldWork, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    simp only [basisFoldWork, h (n + 1) (Nat.le_refl _),
      ih _ (fun i hi => h i (Nat.le.step hi))]

theorem basisFoldWork_value (n : Nat) (c : Fin (n + 1) → K) :
    (basisFoldWork (cNaturalLinePoly (K := K)) n c).1 = encodeBasis n c := by
  induction n with
  | zero => simp only [basisFoldWork, encodeBasis, rawMulWork_poly]
  | succ n ih => simp only [basisFoldWork, encodeBasis, rawMulWork_poly, ih]

omit [Algebra (ZMod AspisCircleGroupOrder.P) K] in
private theorem basisTerm_size (c : K) (i : Nat) :
    (CPolynomial.C c * cNaturalLinePoly (K := K) i).val.size ≤ i + 1 := by
  have hd : (CPolynomial.C c * cNaturalLinePoly (K := K) i).natDegree ≤ i := by
    rw [CPolynomial.natDegree_toPoly, CPolynomial.toPoly_mul, CPolynomial.C_toPoly,
      cNaturalLinePoly_toPoly]
    exact (Polynomial.natDegree_C_mul_le c _).trans_eq (naturalLinePoly_natDegree i)
  exact (coeffSize_le _).trans (Nat.add_le_add_right hd 1)

theorem basisFoldWork_le (n : Nat) (c : Fin (n + 1) → K) :
    let out := basisFoldWork (cNaturalLinePoly (K := K)) n c
    out.1.val.size ≤ n + 1 ∧
      2 * out.2.1 ≤ (n + 1) * (n + 2) ∧ out.2.2 + 1 ≤ (n + 1) * (n + 2) := by
  induction n with
  | zero =>
    simp only [basisFoldWork, rawMulWork_poly, rawMulWork_const]
    have hs := basisSize_le (K := K) 0
    refine ⟨basisTerm_size _ _, ?_⟩
    split <;> simp_all
  | succ n ih =>
    let prev := basisFoldWork (cNaturalLinePoly (K := K)) n (fun i => c i.castSucc)
    let term := CPolynomial.C (c (Fin.last (n + 1))) * cNaturalLinePoly (K := K) (n + 1)
    obtain ⟨hprev, hp, ha⟩ := ih (fun i => c i.castSucc)
    change prev.1.val.size ≤ n + 1 at hprev
    change 2 * prev.2.1 ≤ (n + 1) * (n + 2) at hp
    change prev.2.2 + 1 ≤ (n + 1) * (n + 2) at ha
    have ht : term.val.size ≤ n + 2 := basisTerm_size _ _
    have hsum : max prev.1.val.size term.val.size ≤ n + 2 :=
      max_le (Nat.le.step hprev) ht
    have hadd : (prev.1 + term).val.size ≤ n + 2 := by
      change (prev.1.val.addRaw term.val).trim.size ≤ n + 2
      refine (CPolynomial.Raw.Trim.size_le_size _).trans ?_
      rw [CPolynomial.Raw.add_size]
      exact hsum
    have hs := basisSize_le (K := K) (n + 1)
    simp only [basisFoldWork, rawMulWork_poly, rawMulWork_const]
    refine ⟨hadd, ?_⟩
    rw [show (n + 1 + 1) * (n + 1 + 2) =
      (n + 1) * (n + 2) + 2 * (n + 2) by ring]
    change 2 * (prev.2.1 + (if c (Fin.last (n + 1)) = 0 then (0, 0)
      else (_, _)).1) ≤ _ ∧
      prev.2.2 + (if c (Fin.last (n + 1)) = 0 then (0, 0) else (_, _)).2 +
        max prev.1.val.size term.val.size + 1 ≤ _
    split <;> simp only <;> omega

/-- This array depends only on the field and fixed width, so both parity lanes
can read the same materialized entries. -/
def initialBasisTable : Array (CPolynomial K) :=
  Array.ofFn (fun i : Fin 512 => cNaturalLinePoly (K := K) i.val)

omit [DecidableEq K] [NeZero (2 : K)] [Algebra (ZMod AspisCircleGroupOrder.P) K] in
theorem initialBasisTable_getD (i : Nat) (hi : i < 512) :
    (initialBasisTable (K := K)).getD i 0 = cNaturalLinePoly (K := K) i := by
  simp [initialBasisTable, Array.getD_eq_getD_getElem?, hi]

theorem initialBasisFoldWork (c : Fin 512 → K) :
    let out := basisFoldWork (fun i => (initialBasisTable (K := K)).getD i 0) 511 c
    out.1 = encodeBasis 511 c ∧ out.2.1 ≤ 131328 ∧ out.2.2 ≤ 262655 := by
  rw [basisFoldWork_congr _ (cNaturalLinePoly (K := K)) _ _
    (fun i hi => initialBasisTable_getD i (by omega))]
  have h := basisFoldWork_le 511 c
  exact ⟨basisFoldWork_value 511 c, by omega, by omega⟩

#print axioms rawMulWork_value
#print axioms rawMulWork_const
#print axioms basisFoldWork_congr
#print axioms basisFoldWork_value
#print axioms basisFoldWork_le
#print axioms initialBasisFoldWork

end AspisE2E.F2Night
