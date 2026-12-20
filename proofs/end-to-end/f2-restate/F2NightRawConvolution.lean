import F2NightNumeratorBasis

/-! Width bounds for the raw, padded coefficient convolution. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly

variable {K : Type} [Field K]

private theorem rawMulWork_fold_bounds (q : CPolynomial.Raw K)
    (xs : List (K × Nat)) (init : CPolynomial.Raw K × Nat × Nat)
    (width : Nat) (hinit : init.1.size ≤ width)
    (hwidth : ∀ x ∈ xs, x.2 + q.size ≤ width) :
    let out := xs.foldl (fun acc (a, i) =>
      let next := acc.1.addRaw ((q.smul a).mulPowX i)
      (next, acc.2.1 + q.size, acc.2.2 + next.size)) init
    out.1.size ≤ width ∧ out.2.1 = init.2.1 + xs.length * q.size ∧
      out.2.2 ≤ init.2.2 + xs.length * width := by
  induction xs generalizing init with
  | nil => simpa using hinit
  | cons x rest ih =>
    rcases x with ⟨a, i⟩
    let next := init.1.addRaw ((q.smul a).mulPowX i)
    have hn : next.size ≤ width := by
      change (init.1.addRaw ((q.smul a).mulPowX i)).size ≤ width
      rw [CPolynomial.Raw.add_size]
      apply max_le hinit
      simpa [CPolynomial.Raw.mulPowX, CPolynomial.Raw.smul] using
        hwidth (a, i) (List.mem_cons_self)
    obtain ⟨hs, hp, ha⟩ := ih (next, init.2.1 + q.size, init.2.2 + next.size)
      hn (fun x hx => hwidth x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    change _ = init.2.1 + q.size + rest.length * q.size at hp
    change _ ≤ init.2.2 + next.size + rest.length * width at ha
    exact ⟨hs, hp.trans (by ac_rfl), ha.trans (by omega)⟩

/-- Every stored left coefficient incurs a full scalar map over the right
array, even if it is zero. The padded accumulator never exceeds the
largest shifted width. This includes the case of an empty right array. -/
theorem rawMulWork_width (p q : CPolynomial.Raw K) :
    let width := p.size + q.size - 1
    let out := rawMulWork p q
    out.1.size ≤ width ∧ out.2.1 = p.size * q.size ∧
      out.2.2 ≤ p.size * width := by
  simp only [rawMulWork, Array.foldl_zipIdx_eq_foldl_toList_zipIdx]
  have hi : ∀ x ∈ p.toList.zipIdx, x.2 + q.size ≤ p.size + q.size - 1 := by
    intro x hx
    have h := List.snd_lt_of_mem_zipIdx hx
    simp only [Array.length_toList] at h
    omega
  simpa using rawMulWork_fold_bounds q (p.toList.zipIdx) (#[], 0, 0)
    (p.size + q.size - 1) (Nat.zero_le _) hi

section Canonical

variable [BEq K] [LawfulBEq K]

/-- Meter the exact canonical product, charging the field operations of
raw convolution and leaving the final trim's zero tests separate. -/
def polynomialMulWork (p q : CPolynomial K) : CPolynomial K × Nat × Nat :=
  let out := rawMulWork p.val q.val
  (CPolynomial.ofArray out.1, out.2)

theorem polynomialMulWork_value (p q : CPolynomial K) :
    (polynomialMulWork p q).1 = p * q := by
  apply CPolynomial.ext
  change (rawMulWork p.val q.val).1.trim = (p.val.mulRaw q.val).trim
  rw [rawMulWork_value]

theorem polynomialMulWork_counts (p q : CPolynomial K) :
    (polynomialMulWork p q).2.1 = p.val.size * q.val.size ∧
    (polynomialMulWork p q).2.2 ≤ p.val.size * (p.val.size + q.val.size - 1) :=
  ⟨(rawMulWork_width p.val q.val).2.1, (rawMulWork_width p.val q.val).2.2⟩

theorem polynomialMulWork_size (p q : CPolynomial K) :
    (p * q).val.size ≤ p.val.size + q.val.size - 1 := by
  rw [← polynomialMulWork_value]
  exact (CPolynomial.Raw.Trim.size_le_size _).trans (rawMulWork_width p.val q.val).1

end Canonical

#print axioms rawMulWork_width
#print axioms polynomialMulWork_value
#print axioms polynomialMulWork_counts
#print axioms polynomialMulWork_size

end AspisE2E.F2Night
