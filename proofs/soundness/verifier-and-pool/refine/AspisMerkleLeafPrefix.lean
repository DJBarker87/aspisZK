import AspisMerkleLeafInsert

/-! Join the literal emitted insertion suffix to the model accumulator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.SourceDuplexStep

theorem stateOf_injective : Function.Injective stateOf := by
  intro a b h
  rw [Array.eq_iff]
  apply List.ext_getElem
  · simp [a.property, b.property]
  · intro n ha hb
    have hn : n < 32 := by simpa using ha
    have hv := congrFun h ⟨n, hn⟩
    apply UScalar.eq_of_val_eq
    exact congrArg Fin.val hv

theorem stateOf_bytesOf (s : State) : stateOf (bytesOf s) = s := by
  funext i
  simp only [stateOf, bytesOf, Array.from_val, List.getElem_ofFn, Transcript.byte_roundtrip]

theorem livePrefix_succ (idx : LeafIndices) (vals : LeafValues) (n : Nat)
    (bound : n < 22) :
    livePrefix idx vals (n+1) = livePrefix idx vals n ++
      [(idx.val[n]!.val, stateOf vals.val[n]!)] := by
  unfold livePrefix
  rw [List.take_succ_eq_append_getElem (by simpa using bound : n < idx.val.length),
    List.take_succ_eq_append_getElem (by simpa using bound : n < vals.val.length)]
  rw [List.zip_append]
  · simp [getElem!_pos, idx.property, vals.property, bound]
  · simp [idx.property, vals.property]

theorem livePrefix_reverse (idx : LeafIndices) (vals : LeafValues) (n : Nat)
    (positive : 0 < n) (bound : n ≤ 22) :
    (livePrefix idx vals n).reverse =
      (idx.val[n-1]!.val, stateOf vals.val[n-1]!) ::
        (livePrefix idx vals (n-1)).reverse := by
  have hn : n = (n-1)+1 := by omega
  conv_lhs => rw [hn, livePrefix_succ idx vals (n-1) (by omega)]
  simp

/-- The source post-hash step is exactly the model's duplicate transition. -/
theorem leafInsertFlow_model (iter : LeafIter) (idx : LeafIndices) (vals : LeafValues)
    (d : Usize) (index : U32) (leaf : DigestBytes) (bound : d.val < 22) :
    leafInsertFlow iter idx vals d index leaf ⦃ out =>
      match out with
      | .done r => r = .Err aspis_r1_cost_probe.verifier.Error.Merkle ∧
          leafAccStep index.val (stateOf leaf) (livePrefix idx vals d.val) = none
      | .cont (iter', idx', vals', d') => iter' = iter ∧ d'.val ≤ 22 ∧
          leafAccStep index.val (stateOf leaf) (livePrefix idx vals d.val) =
            some (livePrefix idx' vals' d'.val) ⦄ := by
  apply spec_mono (leafInsertFlow_exact iter idx vals d index leaf bound)
  intro out hout
  rw [hout]
  have inc : (Usize.wrapping_add d 1#usize).val = d.val+1 := by
    rw [Usize.wrapping_add_val_eq]
    change (d.val+1) % UScalar.size .Usize = _
    apply Nat.mod_eq_of_lt
    have hs : 22 < UScalar.size .Usize := by simpa using (22#usize).hSize
    omega
  by_cases hz : d.val = 0
  · simp only [hz, ↓reduceIte, appendLeaf, inc, hz]
    rw [livePrefix_append idx vals 0 index leaf (by decide)]
    simp [leafAccStep, livePrefix]
  · have hr := livePrefix_reverse idx vals d.val (by omega) (by omega)
    have hi : idx.val[d.val-1]! = index ↔ idx.val[d.val-1]!.val = index.val :=
      ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    have hv : stateOf leaf = stateOf vals.val[d.val-1]! ↔ vals.val[d.val-1]! = leaf := by
      constructor
      · intro h; exact (stateOf_injective h).symm
      · intro h; rw [h]
    simp only [hz, ↓reduceIte]
    by_cases he : idx.val[d.val-1]! = index
    · by_cases hd : vals.val[d.val-1]! = leaf
      · simp only [he, hd, ↓reduceIte]
        simp only [leafAccStep, hr, hi.mp he, hd, ↓reduceIte]
        exact ⟨by trivial, by omega, by trivial⟩
      · simp only [he, hd, ↓reduceIte]
        simp only [leafAccStep, hr, hi.mp he, ↓reduceIte, hv, hd]
        exact ⟨by trivial, by trivial⟩
    · have hin : index.val ≠ idx.val[d.val-1]!.val := by
        intro h; exact he (hi.mpr h.symm)
      simp only [he, ↓reduceIte, appendLeaf, inc]
      rw [livePrefix_append idx vals d.val index leaf bound]
      simp only [leafAccStep, hr, hin, ↓reduceIte]
      exact ⟨by trivial, by omega, by trivial⟩

#print axioms stateOf_injective
#print axioms stateOf_bytesOf
#print axioms livePrefix_succ
#print axioms livePrefix_reverse
#print axioms leafInsertFlow_model
end AspisRefine.Merkle
end
