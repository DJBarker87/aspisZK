import BlockSource7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem physical_true_source pt (c r k : Usize) x
    (hr : r.val < 1024) (hk : k.val = c.val*1024+r.val)
    (h : physicalSource pt k true = ok x) : blockSource pt c r = ok x := by
  unfold physicalSource at h
  simp only [↓reduceIte] at h
  obtain ⟨r',hr',h⟩ := I1.bind_returns _ _ _ h
  have vr := rem_read k 1024#usize r' (by simp) hr'
  change r'.val = k.val % 1024 at vr
  have er : r' = r := UScalar.eq_of_val_eq (by rw [vr,hk]; omega)
  subst r'
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨j,hj,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨c',hc',h⟩ := I1.bind_returns _ _ _ h
  have vc := div_read k 1024#usize c' (by simp) hc'
  change c'.val = k.val / 1024 at vc
  have ec : c' = c := UScalar.eq_of_val_eq (by rw [vc,hk]; omega)
  subst c'
  simpa only [blockSource,hi,ha,hj,bind_ok] using h

theorem physical_path_source (platform : I1.PlatformWord64) pt (c r k : Usize) b x
    (hlen : pt.blocks.val.length = 57) (hc : c.val < 16)
    (hr : 912 ≤ r.val) (ha : r.val < 1008) (hk : k.val = c.val*1024+r.val)
    (h : physicalSource pt k b = ok x) :
    b = false ∧ x = pt.path[(r.val-912)*16+c.val]! := by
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
    have read := copy_cell_path_read pt c r x
      (by simpa [C1_COLS,UScalar.lt_equiv] using hc)
      (by simpa [PATH_ROW0,UScalar.lt_equiv] using hr)
      (by simpa [AUX_ROW0,UScalar.lt_equiv] using ha) h
    change x = pt.path[(Usize.wrapping_add (Usize.wrapping_mul
      (Usize.wrapping_sub r PATH_ROW0) 16#usize) c).val]! at read
    have vs := wrap_sub_small platform r PATH_ROW0
      (by simpa [PATH_ROW0] using hr)
    have vm := wrap_mul_small platform (Usize.wrapping_sub r PATH_ROW0) 16#usize
      (by rw [vs]; simp [PATH_ROW0]; omega)
    have va := wrap_add_small platform
      (Usize.wrapping_mul (Usize.wrapping_sub r PATH_ROW0) 16#usize) c
      (by rw [vm,vs]; simp [PATH_ROW0]; omega)
    rw [va,vm,vs] at read
    simpa only [PATH_ROW0, show (16#usize).val = 16 from rfl, show (912#usize).val = 912 from rfl] using read

/-- Both selectors yield the same ordinary block read; no half-open range row. -/
theorem native_registry_block_read (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) (c r k : Usize)
    (hc : c.val < 16) (hr : r.val < 912) (hk : k.val = c.val*1024+r.val) :
    ∃ pt, parts w p = ok pt ∧
      (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) =
        (pt.blocks.val[r.val/16]!)[(r.val%16)*16+c.val]! := by
  obtain ⟨pt,b,x,hpt,hb,hx,read⟩ := native_registry_read platform w p sb lb mb h c r k hc (by omega) hk
    (PartialWriterCellsS7Core.before_aux_protected c.val r.val (by omega))
  exact ⟨pt,hpt,read.trans (block_source_read platform pt c r x hc
    (physical_block_source pt c r k b x hc hr hk hx)).2⟩

theorem native_registry_path_read (platform : I1.PlatformWord64) w p sb lb mb
    (h : NativeStorage w p sb lb mb) (c r k : Usize)
    (hc : c.val < 16) (hr : 912 ≤ r.val) (ha : r.val < 1008)
    (hk : k.val = c.val*1024+r.val) :
    ∃ pt, parts w p = ok pt ∧
      (((bankByKind sb lb (registryBankKind r.val))[c.val]!).val[r.val]!) =
        pt.path[(r.val-912)*16+c.val]! := by
  obtain ⟨pt,b,x,hpt,hb,hx,read⟩ := native_registry_read platform w p sb lb mb h c r k hc (by omega) hk
    (PartialWriterCellsS7Core.before_aux_protected c.val r.val (by omega))
  have hlen := (parts_read platform w p pt hpt).1
  exact ⟨pt,hpt,read.trans (physical_path_source platform pt c r k b x hlen hc hr ha hk hx).2⟩

#print axioms physical_path_source
#print axioms native_registry_block_read
#print axioms native_registry_path_read
end I2
