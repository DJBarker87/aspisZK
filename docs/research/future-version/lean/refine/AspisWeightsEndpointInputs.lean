import AspisWeightsConstructedMle
import AspisJoinInterface

set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation AspisFuture.StageD
noncomputable section

/-- Canonical six-coordinate source vector as wide model coordinates. -/
def weightsR (r : Array aspis_core.field.QM31 6#usize) (j : Fin 6) : WideExact :=
  algebraMap QM31Exact WideExact (absQM31 (arrayAt r j))

/-- The model reader uses the same lower-field embedding as the source abstraction. -/
theorem weights_reader_embedding : AspisR1.LiteralOpeningView.eK = algebraMap QM31Exact WideExact := rfl

/-- Coordinate normalization is proved at the index, keeping the full MLE opaque. -/
theorem weights_r_index (r : Array aspis_core.field.QM31 6#usize)
    (i : Fin 6) (j : Fin (6#usize).val) (hij : i.val = j.val) :
    weightsR r i = AspisR1.LiteralOpeningView.eK (absQM31 (arrayAt r j)) := by
  rw [weights_reader_embedding]
  unfold weightsR
  apply congrArg (fun q => algebraMap QM31Exact WideExact (absQM31 q))
  exact congrArg (arrayAt r) (Fin.ext hij)

/-- Exact preconditions on the equality-table outputs consumed by Weights.
These are retained caller obligations, not a proved equality_tables refinement. -/
def WeightsTableInputs (r : Array aspis_core.field.QM31 6#usize)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) : Prop :=
  (∀ j, CanonQM31 (arrayAt eq j)) ∧
  (∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m)) ∧
  (∀ j : Fin 64, algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j)) =
    eqw (RingHom.id WideExact) [weightsR r 0,weightsR r 1,weightsR r 2,weightsR r 3,weightsR r 4,weightsR r 5] j.val) ∧
  (∀ d m, algebraMap QM31Exact WideExact (absQM31 (arrayAt (arrayAt digits d) m)) =
    weightsDigitWeights (weightsR r 0) (weightsR r 1) (weightsR r 2) (weightsR r 3) (weightsR r 4) (weightsR r 5) d m)

theorem weights_array_two_eta {α : Type} (v : Array α 2#usize) :
    v = Array.make 2#usize [arrayAt v ⟨0,by scalar_tac⟩,arrayAt v ⟨1,by scalar_tac⟩] := by
  have hn : v.val.length = 2 := v.property
  generalize hl : v.val = l at hn
  cases l with
  | nil => simp at hn
  | cons a l =>
    cases l with
    | nil => simp at hn
    | cons b l =>
      cases l with
      | nil =>
        apply (Array.eq_iff _ _).mpr
        simp [arrayAt,hl]
      | cons c l => simp at hn

/-- The actual range-to-two operation returns the entire two-entry alpha array. -/
theorem weights_alpha_prefix (a : Array aspis_core.field.wide_exact.WideExact 2#usize) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice aspis_core.field.wide_exact.WideExact)) a {«end» := 2#usize} =
      .ok (Array.to_slice a) := by
  have hn : a.val.length = 2 := a.property
  have ht : List.take 2 a.val = a.val := List.take_of_length_le (by omega)
  simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice,Slice.length,hn,List.slice,ht]

/-- List form needed by the shared endpoint and the six-coordinate reader bridge. -/
theorem weights_r_list (r : Array aspis_core.field.QM31 6#usize) :
    r.val.map absQM31 = [absQM31 (arrayAt r ⟨0,by scalar_tac⟩),absQM31 (arrayAt r ⟨1,by scalar_tac⟩),
      absQM31 (arrayAt r ⟨2,by scalar_tac⟩),absQM31 (arrayAt r ⟨3,by scalar_tac⟩),
      absQM31 (arrayAt r ⟨4,by scalar_tac⟩),absQM31 (arrayAt r ⟨5,by scalar_tac⟩)] := by
  have hn : r.val.length = 6 := r.property
  apply List.ext_getElem
  · simp [hn]
  · intro i hi hj
    have hil : i < 6 := by simpa [hn] using hi
    interval_cases i <;> simp [arrayAt]

#print axioms weights_reader_embedding
#print axioms weights_r_index
#print axioms weights_array_two_eta
#print axioms weights_alpha_prefix
#print axioms weights_r_list
end
end AspisRefine
