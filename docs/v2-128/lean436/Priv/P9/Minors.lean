import Priv.P9.Upper

noncomputable section
namespace V2.ZK.Concrete.Dependence
open Sound LinearMap Module
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
attribute [local irreducible] column W L
variable (p : Points)

theorem helperUpper : (helperMatrix p).rank ≤ 209 :=
  ((unrestricted p).rank_submatrix_le id
    (fun i : Fin 817 => ⟨column inactive i,(column_spec inactive i).1⟩)).trans
      (unrestrictedUpper p)

theorem maskUpper : (maskW p).rank ≤ 91 := by
  let S := range (maskW p).mulVecLin
  have zero : S ≤ ker (proj (4 : Fin 92) : (Fin 92 → F) →ₗ[F] F) := by
    unfold S
    rw [Matrix.range_mulVecLin,Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact zeroWeight p j
  let t : S →ₗ[F] (Fin 91 → F) :=
    LinearMap.pi fun i => (proj ((4 : Fin 92).succAbove i)).domRestrict S
  have inj : Function.Injective t := by
    intro x y e
    apply Subtype.ext
    funext i
    by_cases h : i = 4
    · subst i
      exact (show x.val 4 = 0 from zero x.property).trans
        (show y.val 4 = 0 from zero y.property).symm
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    exact congrFun e j
  have dim := Submodule.finrank_le (range t)
  rw [finrank_range_of_inj inj,finrank_pi,Fintype.card_fin] at dim
  exact dim

def Minor {n m : ℕ} {K : Type} [Field K] (A : Matrix (Fin n) (Fin m) K) (r : ℕ) :=
  ∃ (rows : Fin r → Fin n) (cols : Fin r → Fin m), (A.submatrix rows cols).det ≠ 0

theorem lower {n m r : ℕ} {K : Type} [Field K] (A : Matrix (Fin n) (Fin m) K)
    (nz : Minor A r) : r ≤ A.rank := by
  obtain ⟨i,j,h⟩ := nz
  apply le_trans _ (A.rank_submatrix_le i j)
  rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr h)),Fintype.card_fin]

theorem exactRanks (t : Minor (traceMatrix p) 119) (h : Minor (helperMatrix p) 209)
    (d : Minor (maskW p) 91) :
    (traceMatrix p).rank = 119 ∧ (helperMatrix p).rank = 209 ∧ (maskW p).rank = 91 :=
  ⟨le_antisymm (traceMatrix p).rank_le_height (lower _ t),
    le_antisymm (helperUpper p) (lower _ h),le_antisymm (maskUpper p) (lower _ d)⟩

#print axioms helperUpper
#print axioms maskUpper
#print axioms lower
#print axioms exactRanks
end V2.ZK.Concrete.Dependence
