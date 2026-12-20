import P8.Affine

noncomputable section
namespace V2.Sound.IOP.Payment
open Polynomial Finset
open scoped Classical V2.Sound.Concrete

def node28 (i : Fin 28) : F := i.val

theorem distinct28 : Function.Injective node28 := by
  intro i j eq
  have lt (i j : Fin 28) (h : node28 i = node28 j) : j.val ≤ i.val := by
    by_contra! a
    apply characteristic (j.val-i.val) (by omega) (by omega)
    rw [Nat.cast_sub a.le]
    exact sub_eq_zero.mpr h.symm
  exact Fin.ext (le_antisymm (lt j i eq.symm) (lt i j eq))

variable (r : Point)
def samples (i : Fin 10) : (Point → F) →ₗ[F] (Fin 28 → F) where
  toFun g k := remainingSum g (i.val+1) (Function.update r i (node28 k))
  map_add' f g := by funext k; simp only [remainingSum,Pi.add_apply,sum_add_distrib,add_div]
  map_smul' a g := by
    funext k
    simp only [remainingSum,Pi.smul_apply,smul_eq_mul,← mul_sum,mul_div_assoc, RingHom.id_apply]

def roundAt (j : Fin 270) : Fin 10 := ⟨j.val/27,by omega⟩

def coefficients : (Point → F) →ₗ[F] (Fin 270 → F) :=
  LinearMap.pi fun j : Fin 270 => (lcoeff F (j.val%27+1)).comp
    ((Lagrange.interpolate univ node28).comp (samples r (roundAt j)))

theorem recovers {f : Point → F} (h : Individual f) (j : Fin 270) :
    coefficients r f j =
      (partialPoly h (roundAt j) (prefixAt (roundAt j) r)).val.coeff (j.val%27+1) := by
  let p := partialPoly h (roundAt j) (prefixAt (roundAt j) r)
  have deg : p.val.degree < ↑(univ : Finset (Fin 28)).card := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le p.property
  have eq := Lagrange.eq_interpolate_of_eval_eq (samples r (roundAt j) f)
    (distinct28.injOn (s := ↑(univ : Finset (Fin 28)))) deg
    (fun k _ => partialEval h (roundAt j) r (node28 k))
  change ((Lagrange.interpolate univ node28) _).coeff _ = p.val.coeff _
  rw [eq]

variable (s : Statement) (z : Challenges F) (θ : F) (y : Point) (μ : F)
def response (a : Point → Opening) :
    (Point → F × F) →ₗ[F] (Fin 270 → F) :=
  (coefficients r).comp (LinearMap.pi fun x : Point =>
    (changeAt s z θ y μ x (a x)).comp (LinearMap.proj x))

theorem affineCoefficients (a b : Point → Opening) (h : ∀ x, fixedBase (a x) (b x)) (η : F) :
    coefficients r (fun x => terminalAt s z θ y μ η x (b x)) =
      coefficients r (fun x => terminalAt s z θ y μ η x (a x)) +
      coefficients r (fun x => b x 3 29-a x 3 29) +
      η • response r s z θ y μ a (fun x => diff (a x) (b x)) := by
  rw [response,LinearMap.comp_apply,← map_smul,← map_add,← map_add]
  apply congrArg (coefficients r)
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply]
  exact terminalDiff s z θ y μ x (h x) η

#print axioms distinct28
#print axioms recovers
#print axioms affineCoefficients
end V2.Sound.IOP.Payment
