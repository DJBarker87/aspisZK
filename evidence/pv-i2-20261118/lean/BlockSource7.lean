import SourceAddress7
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

def blockSource (pt : Parts) (c r : Usize) : Result U32 := do
  let i ← r / 16#usize
  let a ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
    (Array U32 256#usize)) pt.blocks i
  let j ← r % 16#usize
  Array.index_usize a (Usize.wrapping_add (Usize.wrapping_mul j 16#usize) c)

theorem block_source_read (platform : I1.PlatformWord64) pt c r x
    (hc : c.val < 16) (h : blockSource pt c r = ok x) :
    r.val / 16 < pt.blocks.val.length ∧
    x = (pt.blocks.val[r.val/16]!)[(r.val%16)*16+c.val]! := by
  unfold blockSource at h
  obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨j,hj,h⟩ := I1.bind_returns _ _ _ h
  have vi := div_read r 16#usize i (by simp) hi
  have vj := rem_read r 16#usize j (by simp) hj
  change i.val = r.val / 16 at vi
  change j.val = r.val % 16 at vj
  have ar := vec_index_read pt.blocks i a ha
  have vm := wrap_mul_small platform j 16#usize (by rw [vj]; simp; omega)
  have va := wrap_add_small platform (Usize.wrapping_mul j 16#usize) c
    (by rw [vm,vj]; simp; omega)
  refine ⟨by simpa [vi] using ar.1, ?_⟩
  simpa only [va,vm,vj,vi,ar.2, show (16#usize).val = 16 from rfl] using index_read _ _ _ h

theorem physical_block_source (pt : Parts) (c r k : Usize) b x
    (hc : c.val < 16) (hr : r.val < 912) (hk : k.val = c.val*1024+r.val)
    (h : physicalSource pt k b = ok x) : blockSource pt c r = ok x := by
  have cols (q : Usize) (hq : k / 1024#usize = ok q) : q = c := by
    apply UScalar.eq_of_val_eq
    have v := div_read k 1024#usize q (by simp) hq
    change q.val = k.val / 1024 at v
    rw [v,hk]; omega
  have rows (q : Usize) (hq : k % 1024#usize = ok q) : q = r := by
    apply UScalar.eq_of_val_eq
    have v := rem_read k 1024#usize q (by simp) hq
    change q.val = k.val % 1024 at v
    rw [v,hk]; omega
  unfold physicalSource at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at h
    obtain ⟨c',hc',h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨r',hr',h⟩ := I1.bind_returns _ _ _ h
    have ec := cols c' hc'; have er := rows r' hr'
    subst c'; subst r'
    simpa only [copy_cell, show c < C1_COLS from (by simpa [C1_COLS, UScalar.lt_equiv] using hc),
      show r < PATH_ROW0 from (by simpa [PATH_ROW0, UScalar.lt_equiv] using hr), ↓reduceIte,lift,bind_ok,blockSource] using h
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r',hr',h⟩ := I1.bind_returns _ _ _ h
    have er := rows r' hr'; subst r'
    obtain ⟨i,hi,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨j,hj,h⟩ := I1.bind_returns _ _ _ h
    obtain ⟨c',hc',h⟩ := I1.bind_returns _ _ _ h
    have ec := cols c' hc'; subst c'
    simpa only [blockSource,hi,ha,hj,bind_ok] using h

#print axioms block_source_read
#print axioms physical_block_source
end I2
