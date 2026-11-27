import AspisDigValidatedCell

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisR1 Relation

 theorem validated_values_loop_refines (N : Usize) (hn : N.val ≤ 116)
    (bytes : Slice U8) (hlen : N.val*32 ≤ bytes.val.length)
    (raw : Fin N.val → aspis_core.field.QM31)
    (hraw : ∀ j, validatedCell (fieldChunk bytes j.val) = .ok (raw j))
    (n : Nat) (i : Usize) (hi : i.val+n = N.val)
    (out : Array aspis_core.field.QM31 N)
    (hout : ∀ j, j.val < i.val → arrayAt out j = raw j) :
    ∃ final, r1_wire.validated_values_loop bytes out i = .ok final ∧
      ∀ j, arrayAt final j = raw j := by
  induction n generalizing i out with
  | zero =>
    refine ⟨out,?_,?_⟩
    · unfold r1_wire.validated_values_loop
      rw [loop]
      simp [r1_wire.validated_values_loop.body,show ¬ i < N by scalar_tac]
    · intro j
      exact hout j (by have := j.isLt; omega)
  | succ n ih =>
    have hil : i < N := by scalar_tac
    have hib : i.val < N.val := by scalar_tac
    have hin : (Usize.wrapping_add i 1#usize).val = i.val+1 := by
      simpa using Parser.usize_wrapping_add_val_small i 1#usize (by scalar_tac)
    have hs : 8192 < UScalar.size .Usize := by
      simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
      cases System.Platform.numBits_eq <;> simp_all
    have hm : (Usize.wrapping_mul 32#usize i).val = 32*i.val := by
      rw [Usize.wrapping_mul_val_eq]
      simp only [show (32#usize).val = 32 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have he : (Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 32#usize).val = 32*i.val+32 := by
      rw [Usize.wrapping_add_val_eq,hm]
      simp only [show (32#usize).val = 32 from rfl]
      exact Nat.mod_eq_of_lt (by omega)
    have hslice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        bytes {start := Usize.wrapping_mul 32#usize i, «end» := Usize.wrapping_add (Usize.wrapping_mul 32#usize i) 32#usize} =
        .ok (fieldChunk bytes i.val) := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
        UScalar.le_equiv,hm,he,Slice.length]
      simp only [show 32*i.val ≤ 32*i.val+32 by omega,
        show 32*i.val+32 ≤ bytes.val.length by omega,true_and,ite_true]
      congr 1
      apply Slice.ext
      simp [List.slice,fieldChunk,Nat.add_sub_cancel_left]
    let next := Aeneas.Std.Array.set out i (raw ⟨i.val,hib⟩)
    have hnext : ∀ j, j.val < (Usize.wrapping_add i 1#usize).val → arrayAt next j = raw j := by
      intro j hj
      dsimp only [next]
      rw [arrayAt_set]
      split
      · rename_i e
        congr 1
        exact Fin.ext e.symm
      · apply hout
        rw [hin] at hj
        omega
    obtain ⟨final,hfinal,ef⟩ := ih (Usize.wrapping_add i 1#usize) (by omega) next hnext
    refine ⟨final,?_,ef⟩
    unfold r1_wire.validated_values_loop at hfinal ⊢
    rw [loop]
    simp only [r1_wire.validated_values_loop.body,hil,ite_true,lift,bind_ok,hslice]
    have run : (do let z ← validatedCell (fieldChunk bytes i.val)
                   let a ← Array.update out i z
                   loop (fun ((out1,value1) : Array aspis_core.field.QM31 N × Usize) =>
                     r1_wire.validated_values_loop.body bytes out1 value1)
                     (a,Usize.wrapping_add i 1#usize)) = Result.ok final := by
      rw [hraw ⟨i.val,hib⟩,bind_ok,array_update_at out i hib,bind_ok]
      exact hfinal
    simpa only [validatedCell,Aeneas.Std.bind_assoc,bind_ok,
      r1_wire.validated_values_loop.body,lift] using run

 theorem validated_values_low (N : Usize) (hn : N.val ≤ 116) (bytes : Slice U8)
    (xs : Fin N.val → SemanticCoefficientCodec.LowWide)
    (hxs : SelectedFieldSequenceCodec.decodeLow N.val (codecModelBytes bytes) = some xs) :
    ∃ out, r1_wire.validated_values N bytes = .ok out ∧
      ∀ j, CanonQM31 (arrayAt out j) ∧
        algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
          (absQM31 (arrayAt out j)) = (xs j).val := by
  obtain ⟨hl,hc⟩ := (SelectedFieldSequenceCodec.decodeLow_eq_some_iff _ xs).mp hxs
  have cells (j : Fin N.val) : ∃ z, validatedCell (fieldChunk bytes j.val) = .ok z ∧
      CanonQM31 z ∧ algebraMap AspisV8R15.ExactTowerBase.QM31Exact AspisWideTower.WideExact
        (absQM31 z) = (xs j).val := by
    apply validated_cell_low
    simpa only [codecModelBytes,fieldChunk,Slice.from_val,List.map_take,List.map_drop] using hc j
  let raw := fun j => Classical.choose (cells j)
  obtain ⟨out,ho,eo⟩ := validated_values_loop_refines N hn bytes
    (by simpa only [codecModelBytes,List.length_map] using hl.ge) raw
    (fun j => (Classical.choose_spec (cells j)).1) N.val 0#usize (by scalar_tac)
    (Array.repeat N aspis_core.field.QM31.ZERO) (by intro j hj; scalar_tac)
  refine ⟨out,ho,?_⟩
  intro j
  rw [eo]
  exact (Classical.choose_spec (cells j)).2

#print axioms validated_values_loop_refines
#print axioms validated_values_low
end AspisRefine.Messages
end
