import EndpointRead9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
theorem physical_aux_source12 (platform : I1.PlatformWord64) pt (c r k : Usize) b x
    (hlen : pt.blocks.val.length = 57) (hc : c.val < 16)
    (hr : 1008 ≤ r.val) (ha : r.val < 1024) (hk : k.val = c.val*1024+r.val)
    (h : physicalSource pt k b = ok x) :
    b = false ∧ x = pt.aux[(r.val-1008)*16+c.val]! := by
  cases b with
  | true =>
    have hblock := physical_true_source pt c r k x (by omega) hk h
    have bound := (block_source_read platform pt c r x hc hblock).1
    rw [hlen] at bound
    omega
  | false =>
    refine ⟨rfl,?_⟩
    unfold physicalSource at h
    simp only [Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨c',hc',h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r',hr',h⟩ := I1.bind_returns _ _ _ h
    have vc := div_read k 1024#usize c' (by simp) hc'
    have vr := rem_read k 1024#usize r' (by simp) hr'
    change c'.val = k.val / 1024 at vc
    change r'.val = k.val % 1024 at vr
    have ec : c' = c := UScalar.eq_of_val_eq (by rw [vc,hk]; omega)
    have er : r' = r := UScalar.eq_of_val_eq (by rw [vr,hk]; omega)
    subst c'; subst r'
    have read := copy_cell_aux_read pt c r x
      (by simpa [C1_COLS,UScalar.lt_equiv] using hc)
      (by simp only [PATH_ROW0,UScalar.lt_equiv]; change ¬r.val < 912; omega)
      (by simp only [AUX_ROW0,UScalar.lt_equiv]; change ¬r.val < 1008; omega) h
    change x = pt.aux[(Usize.wrapping_add (Usize.wrapping_mul
      (Usize.wrapping_sub r AUX_ROW0) 16#usize) c).val]! at read
    have vs := wrap_sub_small platform r AUX_ROW0
      (by simpa [AUX_ROW0] using hr)
    have vm := wrap_mul_small platform (Usize.wrapping_sub r AUX_ROW0) 16#usize
      (by rw [vs]; simp [AUX_ROW0]; omega)
    have va := wrap_add_small platform
      (Usize.wrapping_mul (Usize.wrapping_sub r AUX_ROW0) 16#usize) c
      (by rw [vm,vs]; simp [AUX_ROW0]; omega)
    rw [va,vm,vs] at read
    simpa only [AUX_ROW0, show (16#usize).val = 16 from rfl, show (1008#usize).val = 1008 from rfl] using read


theorem aux_bank_word12 (platform : I1.PlatformWord64) (c : I1.Compilation) w p pt
    (hs : NativeStorage w p c.trace.stable.c1 c.trace.late c.semantic_c1.c1)
    (hpt : parts w p = ok pt) col row (hc : col < 16) (hr : 1008 ≤ row) (ha : row < 1024)
    (hprotected : PartialWriterCellsS7Core.Protected col row := by
      unfold PartialWriterCellsS7Core.Protected; omega) :
    bankWord9 c col row = pt.aux[(row-1008)*16+col]! := by
  have cv := usizen9_val col (by omega)
  have rv := usizen9_val row (by omega)
  have kv := usizen9_val (col*1024+row) (by omega)
  obtain ⟨pt',b,x,hp,hb,hx,read⟩ := native_registry_read platform w p _ _ _ hs
    (usizen9 col) (usizen9 row) (usizen9 (col*1024+row))
    (by rw [cv]; exact hc) (by rw [rv]; exact ha) (by rw [kv,cv,rv])
    (by simpa only [cv,rv] using hprotected)
  have eq : pt' = pt := Result.ok_injective (hp.symm.trans hpt)
  subst pt'
  have len := (parts_read platform w p pt hpt).1
  have val := (physical_aux_source12 platform pt (usizen9 col) (usizen9 row) (usizen9 (col*1024+row)) b x
    len (by rw [cv]; exact hc) (by rw [rv]; exact hr) (by rw [rv]; exact ha)
    (by rw [kv,cv,rv]) hx).2
  simpa only [bankWord9,cv,rv] using read.trans val

#print axioms physical_aux_source12
#print axioms aux_bank_word12
end I2
