import AspisHonestOpeningRows
import AspisHonestSelectedSerialized

/-! Bind the functional challenge slice to the constructed semantic prefix.
Only rows 15--24 matter for these rows. Earlier semantic challenges remain
arbitrary; the low prefix below is a weight-construction device, not a new
oracle-answer prescription. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestOpeningAlpha
open AspisR1 AspisWideTower SemanticCoefficientCodec
attribute [local instance] Classical.propDecidable

theorem alpha_ofFn {K : Type} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod AspisCircleGroupOrder.P) K]
    (ch : Fin 25 → K) (j : Fin 10) :
    SelectedOpeningFunctionals.alpha (List.ofFn ch) j = ch ⟨15+j.val, by omega⟩ := by
  unfold SelectedOpeningFunctionals.alpha
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    dite_eq_left (show 15+j.val < 25 by omega), Option.getD_some]

def lowPrefix (a : Fin 10 → LowWide) : Fin 25 → LowWide := fun i =>
  if h : 15 ≤ i.val then a ⟨i.val-15, by omega⟩ else ⟨0, rfl⟩

theorem low_alpha (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha ((List.ofFn (lowPrefix a)).map Subtype.val) =
      fun j => (a j).val := by
  funext j
  rw [List.map_ofFn, alpha_ofFn]
  change (lowPrefix a ⟨15+j.val, by omega⟩).val = (a j).val
  unfold lowPrefix
  rw [dite_eq_left (show 15 ≤ 15+j.val by omega)]
  congr 2
  apply Fin.ext
  change 15+j.val-15 = j.val
  omega

theorem actual_alpha (lam chi : WideExact) (zc : Fin 10 → WideExact) (a : Fin 10 → LowWide) :
    SelectedOpeningFunctionals.alpha
      (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a)) = fun j => (a j).val := by
  funext j
  rw [alpha_ofFn, HonestSelectedSerialized.alpha_challenges]

theorem functionals_actual (lam chi : WideExact) (zc : Fin 10 → WideExact)
    (a : Fin 10 → LowWide) (z0 z1 : WideExact) :
    HonestOpeningClaims.F (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.functionals
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) ∧
    HonestOpeningClaims.F0 (HonestOpeningRows.rows (List.ofFn (lowPrefix a)) z0 z1) =
      SelectedOpeningFunctionals.rawBase
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) := by
  have hf := HonestOpeningRows.functionals_read (List.ofFn (lowPrefix a)) z0 z1
  have hr : SelectedOpeningFunctionals.rows ((List.ofFn (lowPrefix a)).map Subtype.val)
      (HonestOpeningRows.circles z0 z1) =
      SelectedOpeningFunctionals.rows
        (List.ofFn (HonestSelectedSerialized.challenges lam chi zc a))
        (HonestOpeningRows.circles z0 z1) := by
    unfold SelectedOpeningFunctionals.rows
    rw [low_alpha, actual_alpha]
  constructor
  · exact hf.1.trans (congrArg (RawFunctionalWeights.rawFunctionals (RingHom.id WideExact)) hr)
  · exact hf.2.trans (congrArg (RawFunctionalWeights.rawBaseFunctional (RingHom.id WideExact)) hr)

#print axioms alpha_ofFn
#print axioms low_alpha
#print axioms actual_alpha
#print axioms functionals_actual
end AspisRefine.HonestOpeningAlpha
