import I3StdMapPointwise
import I3ValueMapReadback
import I3MorePolynomialOperations

/-! NAMED DRAFT: the newly reached partial31 map specialization.
The source primitive is opaque. Neither this premise nor the generic map row
is discharged/adopted here; the polynomial theorem retains the exact premise. -/
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- NAMED DRAFT, not an adopted or proved library implementation law. -/
def StdArrayMapPartialScaleS7 : Prop :=
  ∀ (selector : aspis_core.field.QM31) (input out : Array aspis_core.field.QM31 31#usize),
    core.array.Array.map
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
      input selector = ok out →
    ∀ i : Fin 31, aspis_core.field.QM31.mul selector input[i.val]! = ok out[i.val]!

theorem partial_scale_of_genericS7 (row : StdArrayMapPointwise19) :
    StdArrayMapPartialScaleS7 := by
  intro selector input out success i
  exact row
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
    input selector (fun q => aspis_core.field.QM31.mul selector q)
    (by intro a; rfl) out success i

theorem partial_scale_polynomialS7 (row : StdArrayMapPartialScaleS7)
    (selector : aspis_core.field.QM31) (input out : Array aspis_core.field.QM31 31#usize)
    (cs : CanonQM31 selector) (ci : ∀ q ∈ input.val, CanonQM31 q)
    (s : Polynomial QM31Exact) (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (es : absQM31 selector = s.eval x)
    (ep : ∀ j, j < 31 → (p j).eval x = absQM31 input[j]!)
    (success : core.array.Array.map
      aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes.closure_1.Insts.CoreOpsFunctionFnMutTupleQM31QM31
      input selector = ok out) :
    (∀ q ∈ out.val, CanonQM31 q) ∧ ∀ j, j < 31 →
      (s*p j).eval x = absQM31 out[j]! := by
  have cells (i : Fin 31) : CanonQM31 out[i.val]! ∧
      (s*p i.val).eval x = absQM31 out[i.val]! := by
    have c : CanonQM31 input[i.val]! := by
      simpa only [Array.getElem!_Nat_eq] using list_get_preserves CanonQM31 input.val ci i.val
        (by rw [input.property]; exact i.isLt)
    obtain ⟨co,eo⟩ := qm31_mul_polynomial selector input[i.val]! out[i.val]! cs c
      s (p i.val) x es (ep i.val i.isLt).symm (row selector input out success i)
    exact ⟨co,eo.symm⟩
  exact ⟨array_all_from_read out CanonQM31 (fun i => (cells i).1),
    fun j hj => (cells ⟨j,hj⟩).2⟩

#print axioms partial_scale_of_genericS7
#print axioms partial_scale_polynomialS7
end I3
