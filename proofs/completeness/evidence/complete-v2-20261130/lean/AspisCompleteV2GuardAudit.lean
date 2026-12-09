import AspisCompleteV2GuardEarly2

/-! C3 audit: the trace guard has eight circle-point limbs in addition to the
sixteen alpha limbs, and its lazy branch compares ranks rather than requiring
full rank. These statements expose the existing definitions; no source bridge
or refusal probability is inferred. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.CompleteV2Guard
open FieldInstance54 PTOP.GuardModel

section Shapes
variable {F : Type} [Field F] {n r : ℕ}
    (order : _root_.Equiv (Fin (4*r)) (Fin n → Bool)) (first : Fin 56 → Fin (4*r))
    (inact : Finset (Fin n → Bool)) (alpha : Fin n → F)
    (shift : Fin 2 → List F → List F) (zx zy : Fin 2 → F)

theorem functionals_kind5 : PTOP.LateRows.functionals order first inact alpha shift zx zy 5 =
    (PTOP.LateRows.circleL (zx 0) (zy 0)).comp (PTOP.LateRows.coefficient order).toLinearMap := rfl

theorem functionals_kind6 : PTOP.LateRows.functionals order first inact alpha shift zx zy 6 =
    (PTOP.LateRows.circleL (zx 1) (zy 1)).comp (PTOP.LateRows.coefficient order).toLinearMap := rfl
end Shapes

/-- The fifth raw functional evaluates at the first circle point. -/
theorem weightAt_circle0 {Ch : Type} (c : Public Ch) (row : Fin 10 → Bool) :
    weightAt c 5 row = PTOP.LateRows.circleL (c.zx 0) (c.zy 0)
      (PTOP.LateRows.coefficient c.order (Pi.single row 1)) := by
  rw [weightAt_def, functionals_kind5, LinearMap.comp_apply]
  rfl

/-- The sixth raw functional evaluates at the second circle point. -/
theorem weightAt_circle1 {Ch : Type} (c : Public Ch) (row : Fin 10 → Bool) :
    weightAt c 6 row = PTOP.LateRows.circleL (c.zx 1) (c.zy 1)
      (PTOP.LateRows.coefficient c.order (Pi.single row 1)) := by
  rw [weightAt_def, functionals_kind6, LinearMap.comp_apply]
  rfl

/-- The lazy equal-rank branch is sufficient even without an assertion of full rank. -/
theorem covered_of_equal_private_rank {Ch : Type} (c : Public Ch) (n : ℕ) (hn : n ≤ 112)
    (h : ∀ lane : Fin 16,
      (PTOP.EndLink.searchColumns ((eligibleRows lane).map
        (fun r (k : Fin n) => balancedRaw c 1023 r (Fin.castLE hn k)))).rank =
      (PTOP.EndLink.searchColumns (privateRows.map
        (fun r (k : Fin n) => balancedRaw c 1023 r (Fin.castLE hn k)))).rank) :
    covered c n hn := fun lane => Or.inr (h lane)

#print axioms functionals_kind5
#print axioms functionals_kind6
#print axioms weightAt_circle0
#print axioms weightAt_circle1
#print axioms covered_of_equal_private_rank
end AspisRefine.CompleteV2Guard
