import AspisHonestSumcheck
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots

/-! Symbolic coefficient descent for the forward sumcheck constructor.
Closure of the underlying function on a subfield is an algebraic helper
precondition, independent of verifier acceptance. No field is enumerated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestCoefficientDescent
attribute [local instance] Classical.propDecidable Classical.typeDecidableEq
open Polynomial R0P.Sumcheck
variable {K : Type} [Field K] [Fintype K]

/-- Values on the subfield determine a polynomial below its cardinality. -/
theorem coefficients_mem (S : Subfield K) [Fintype S] (p : K[X])
    (small : p.natDegree < Fintype.card S)
    (values : ∀ x : S, p.eval x.val ∈ S) : ∀ j, p.coeff j ∈ S := by
  intro j
  have hr : p.coeff j ∈ Set.range (algebraMap S K) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed (p.coeff j)).mpr
    intro sigma
    have he : p.map sigma.toRingHom = p := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (ι := S) (f := fun x : S => (x : K)) Subtype.val_injective
      · intro x
        have hx := sigma.commutes x
        have hv := sigma.commutes (⟨p.eval x.val, values x⟩ : S)
        change sigma.toRingHom x.val = x.val at hx
        change sigma.toRingHom (p.eval x.val) = p.eval x.val at hv
        have heval := eval_map_apply sigma.toRingHom (p := p) x.val
        rw [hx] at heval
        exact heval.trans hv
      · exact (max_le (natDegree_map_le) le_rfl).trans_lt small
    have hc := congrArg (fun q : K[X] => q.coeff j) he
    rw [coeff_map] at hc
    exact hc
  obtain ⟨x, hx⟩ := hr
  rw [← hx]
  exact x.property

theorem bsum_mem (S : Subfield K) (n : Nat) (G : (Fin n → K) → K)
    (closed : ∀ v, (∀ i, v i ∈ S) → G v ∈ S) : bsum n G ∈ S := by
  induction n with
  | zero => exact closed _ (fun i => i.elim0)
  | succ n ih =>
    apply S.add_mem
    · apply ih
      intro v hv
      apply closed
      exact Fin.forall_fin_succ.mpr ⟨S.zero_mem, hv⟩
    · apply ih
      intro v hv
      apply closed
      exact Fin.forall_fin_succ.mpr ⟨S.one_mem, hv⟩

theorem polys_degree (d n : Nat) (G : (Fin n → K) → K)
    (hd : IndDeg d n G) (alpha : Fin n → K) (i : Fin n) :
    (HonestSumcheck.polys d n G hd alpha i).natDegree ≤ d := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · exact HonestSumcheck.roundPoly_degree d n G hd
    · exact ih _ (hd.2 (alpha 0)) (Fin.tail alpha) j

/-- Every coefficient descends, including after each earlier low-field challenge.
The degree/cardinality bound replaces concrete evaluation of field elements. -/
theorem polys_coeff_mem (S : Subfield K) [Fintype S] (d n : Nat)
    (small : d < Fintype.card S) (G : (Fin n → K) → K)
    (hd : IndDeg d n G)
    (closed : ∀ v, (∀ i, v i ∈ S) → G v ∈ S)
    (alpha : Fin n → K) (ha : ∀ i, alpha i ∈ S) :
    ∀ i j, (HonestSumcheck.polys d n G hd alpha i).coeff j ∈ S := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · apply coefficients_mem S _ ((HonestSumcheck.roundPoly_degree d n G hd).trans_lt small)
      intro x
      rw [HonestSumcheck.roundPoly_eval]
      apply bsum_mem
      intro v hv
      apply closed
      exact Fin.forall_fin_succ.mpr ⟨x.property, hv⟩
    · exact ih _ (hd.2 (alpha 0))
        (fun v hv => closed _ (Fin.forall_fin_succ.mpr ⟨ha 0, hv⟩))
        (Fin.tail alpha) (fun i => ha i.succ) i

#print axioms coefficients_mem
#print axioms bsum_mem
#print axioms polys_degree
#print axioms polys_coeff_mem
end AspisRefine.HonestCoefficientDescent
