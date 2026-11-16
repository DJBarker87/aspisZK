import AspisWeightsStatementPoints

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisRefine.Relation
noncomputable section

abbrev WeightsFactorArray := Array (Array (Array aspis_core.field.QM31 4#usize) 5#usize) 5#usize
abbrev WeightsFactorModel := Fin 5 → Fin 5 → Fin 4 → QM31Exact

def weightsFactorAbs (f : WeightsFactorArray) : WeightsFactorModel :=
  fun k d m => absQM31 (arrayAt (arrayAt (arrayAt f k) d) m)

def weightsFactorCanon (f : WeightsFactorArray) : Prop :=
  ∀ k d m, CanonQM31 (arrayAt (arrayAt (arrayAt f k) d) m)

def weightsSetFactor (f : WeightsFactorArray) (k d : Usize) (hk : k.val < 5)
    (v : Array aspis_core.field.QM31 4#usize) : WeightsFactorArray :=
  Aeneas.Std.Array.set f k (Aeneas.Std.Array.set (arrayAt f ⟨k.val,hk⟩) d v)

/-- Nested source write preserves all other cells and their canonicality. -/
theorem weights_set_factor_canon (f : WeightsFactorArray) (hf : weightsFactorCanon f)
    (k d : Usize) (hk : k.val < 5) (v : Array aspis_core.field.QM31 4#usize)
    (hv : ∀ m, CanonQM31 (arrayAt v m)) : weightsFactorCanon (weightsSetFactor f k d hk v) := by
  intro a b m
  simp only [weightsSetFactor,arrayAt_set]
  split
  · simp only [arrayAt_set]
    split <;> first | exact hv m | exact hf _ _ _
  · exact hf _ _ _

/-- Exact abstraction of a nested source write as two ordinary function updates. -/
theorem weights_set_factor_abs (f : WeightsFactorArray)
    (k d : Usize) (hk : k.val < 5) (hd : d.val < 5)
    (v : Array aspis_core.field.QM31 4#usize) :
    weightsFactorAbs (weightsSetFactor f k d hk v) =
      Function.update (weightsFactorAbs f) ⟨k.val,hk⟩
        (Function.update (weightsFactorAbs f ⟨k.val,hk⟩) ⟨d.val,hd⟩
          (fun m => absQM31 (arrayAt v m))) := by
  funext a b m
  by_cases ha : a = ⟨k.val,hk⟩
  · subst a
    by_cases hb : b = ⟨d.val,hd⟩
    · subst b
      simp [weightsFactorAbs,weightsSetFactor,arrayAt_set]
    · have hb' : b.val ≠ d.val := fun h => hb (Fin.ext h)
      simp [weightsFactorAbs,weightsSetFactor,arrayAt_set,hb,hb']
  · have ha' : a.val ≠ k.val := fun h => ha (Fin.ext h)
    simp [weightsFactorAbs,weightsSetFactor,arrayAt_set,ha,ha']

/-- The pinned source TAU and the existing model permutation agree. -/
theorem weights_tau_model (d : Fin 5) :
    (arrayAt transport.TAU d).val = (AspisR1.d18Tau d).val := by
  fin_cases d <;> simp [arrayAt,transport.TAU,AspisR1.d18Tau]

#print axioms weights_set_factor_canon
#print axioms weights_set_factor_abs
#print axioms weights_tau_model
end
end AspisRefine
