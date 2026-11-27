import AspisSemanticPublicBytes
import AspisSemanticSelectors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

theorem fieldBytes_length (xs : List aspis_core.field.M31) :
    (fieldBytes xs).length = 4 * xs.length := by
  induction xs with
  | nil => simp [fieldBytes]
  | cons x xs ih =>
    have h := (core.num.U32.to_le_bytes x).property
    simp only [fieldBytes, List.flatMap_cons, List.length_append] at *
    change _ + _ = _
    change (core.num.U32.to_le_bytes x).val.length = 4 at h
    simp only [List.length_cons]
    omega

theorem array_index_at {α : Type} {n : Usize} (a : Array α n) (i : Usize)
    (h : i.val < n.val) :
    Array.index_usize a i = .ok (arrayAt a ⟨i.val, h⟩) := by
  have hi : i.val < a.val.length := by have := a.property; omega
  simp only [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  rfl

abbrev FrontierArray := Array (Array aspis_core.field.M31 8#usize) 20#usize

def frontierByteList (f : FrontierArray) : List U8 :=
  fieldBytes (arrayAt f ⟨0, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨1, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨2, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨3, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨4, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨5, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨6, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨7, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨8, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨9, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨10, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨11, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨12, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨13, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨14, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨15, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨16, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨17, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨18, by decide⟩).val ++
  fieldBytes (arrayAt f ⟨19, by decide⟩).val

theorem public_frontier_bytes (out : alloc.vec.Vec U8) (f : FrontierArray)
    (hc : ∀ i, ∀ x ∈ (arrayAt f i).val, CanonM31 x)
    (hb : out.val.length + 640 ≤ Usize.max) :
    ∃ out', r0.Public.public_bytes.frontier out f = .ok (.Ok (), out') ∧
      out'.val = out.val ++ frontierByteList f := by
  have hl0 : (arrayAt f ⟨0, by decide⟩).val.length = 8 := (arrayAt f ⟨0, by decide⟩).property
  obtain ⟨o1, he0, hv0⟩ := public_fields_bytes out
    (Array.to_slice (arrayAt f ⟨0, by decide⟩)) (by simpa using hc ⟨0, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl0]
      omega)
  have hn1 : o1.val.length = out.val.length + 32 := by
    rw [hv0, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl0]
  have hl1 : (arrayAt f ⟨1, by decide⟩).val.length = 8 := (arrayAt f ⟨1, by decide⟩).property
  obtain ⟨o2, he1, hv1⟩ := public_fields_bytes o1
    (Array.to_slice (arrayAt f ⟨1, by decide⟩)) (by simpa using hc ⟨1, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl1]
      omega)
  have hn2 : o2.val.length = o1.val.length + 32 := by
    rw [hv1, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl1]
  have hl2 : (arrayAt f ⟨2, by decide⟩).val.length = 8 := (arrayAt f ⟨2, by decide⟩).property
  obtain ⟨o3, he2, hv2⟩ := public_fields_bytes o2
    (Array.to_slice (arrayAt f ⟨2, by decide⟩)) (by simpa using hc ⟨2, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl2]
      omega)
  have hn3 : o3.val.length = o2.val.length + 32 := by
    rw [hv2, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl2]
  have hl3 : (arrayAt f ⟨3, by decide⟩).val.length = 8 := (arrayAt f ⟨3, by decide⟩).property
  obtain ⟨o4, he3, hv3⟩ := public_fields_bytes o3
    (Array.to_slice (arrayAt f ⟨3, by decide⟩)) (by simpa using hc ⟨3, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl3]
      omega)
  have hn4 : o4.val.length = o3.val.length + 32 := by
    rw [hv3, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl3]
  have hl4 : (arrayAt f ⟨4, by decide⟩).val.length = 8 := (arrayAt f ⟨4, by decide⟩).property
  obtain ⟨o5, he4, hv4⟩ := public_fields_bytes o4
    (Array.to_slice (arrayAt f ⟨4, by decide⟩)) (by simpa using hc ⟨4, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl4]
      omega)
  have hn5 : o5.val.length = o4.val.length + 32 := by
    rw [hv4, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl4]
  have hl5 : (arrayAt f ⟨5, by decide⟩).val.length = 8 := (arrayAt f ⟨5, by decide⟩).property
  obtain ⟨o6, he5, hv5⟩ := public_fields_bytes o5
    (Array.to_slice (arrayAt f ⟨5, by decide⟩)) (by simpa using hc ⟨5, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl5]
      omega)
  have hn6 : o6.val.length = o5.val.length + 32 := by
    rw [hv5, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl5]
  have hl6 : (arrayAt f ⟨6, by decide⟩).val.length = 8 := (arrayAt f ⟨6, by decide⟩).property
  obtain ⟨o7, he6, hv6⟩ := public_fields_bytes o6
    (Array.to_slice (arrayAt f ⟨6, by decide⟩)) (by simpa using hc ⟨6, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl6]
      omega)
  have hn7 : o7.val.length = o6.val.length + 32 := by
    rw [hv6, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl6]
  have hl7 : (arrayAt f ⟨7, by decide⟩).val.length = 8 := (arrayAt f ⟨7, by decide⟩).property
  obtain ⟨o8, he7, hv7⟩ := public_fields_bytes o7
    (Array.to_slice (arrayAt f ⟨7, by decide⟩)) (by simpa using hc ⟨7, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl7]
      omega)
  have hn8 : o8.val.length = o7.val.length + 32 := by
    rw [hv7, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl7]
  have hl8 : (arrayAt f ⟨8, by decide⟩).val.length = 8 := (arrayAt f ⟨8, by decide⟩).property
  obtain ⟨o9, he8, hv8⟩ := public_fields_bytes o8
    (Array.to_slice (arrayAt f ⟨8, by decide⟩)) (by simpa using hc ⟨8, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl8]
      omega)
  have hn9 : o9.val.length = o8.val.length + 32 := by
    rw [hv8, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl8]
  have hl9 : (arrayAt f ⟨9, by decide⟩).val.length = 8 := (arrayAt f ⟨9, by decide⟩).property
  obtain ⟨o10, he9, hv9⟩ := public_fields_bytes o9
    (Array.to_slice (arrayAt f ⟨9, by decide⟩)) (by simpa using hc ⟨9, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl9]
      omega)
  have hn10 : o10.val.length = o9.val.length + 32 := by
    rw [hv9, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl9]
  have hl10 : (arrayAt f ⟨10, by decide⟩).val.length = 8 := (arrayAt f ⟨10, by decide⟩).property
  obtain ⟨o11, he10, hv10⟩ := public_fields_bytes o10
    (Array.to_slice (arrayAt f ⟨10, by decide⟩)) (by simpa using hc ⟨10, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl10]
      omega)
  have hn11 : o11.val.length = o10.val.length + 32 := by
    rw [hv10, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl10]
  have hl11 : (arrayAt f ⟨11, by decide⟩).val.length = 8 := (arrayAt f ⟨11, by decide⟩).property
  obtain ⟨o12, he11, hv11⟩ := public_fields_bytes o11
    (Array.to_slice (arrayAt f ⟨11, by decide⟩)) (by simpa using hc ⟨11, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl11]
      omega)
  have hn12 : o12.val.length = o11.val.length + 32 := by
    rw [hv11, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl11]
  have hl12 : (arrayAt f ⟨12, by decide⟩).val.length = 8 := (arrayAt f ⟨12, by decide⟩).property
  obtain ⟨o13, he12, hv12⟩ := public_fields_bytes o12
    (Array.to_slice (arrayAt f ⟨12, by decide⟩)) (by simpa using hc ⟨12, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl12]
      omega)
  have hn13 : o13.val.length = o12.val.length + 32 := by
    rw [hv12, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl12]
  have hl13 : (arrayAt f ⟨13, by decide⟩).val.length = 8 := (arrayAt f ⟨13, by decide⟩).property
  obtain ⟨o14, he13, hv13⟩ := public_fields_bytes o13
    (Array.to_slice (arrayAt f ⟨13, by decide⟩)) (by simpa using hc ⟨13, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl13]
      omega)
  have hn14 : o14.val.length = o13.val.length + 32 := by
    rw [hv13, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl13]
  have hl14 : (arrayAt f ⟨14, by decide⟩).val.length = 8 := (arrayAt f ⟨14, by decide⟩).property
  obtain ⟨o15, he14, hv14⟩ := public_fields_bytes o14
    (Array.to_slice (arrayAt f ⟨14, by decide⟩)) (by simpa using hc ⟨14, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl14]
      omega)
  have hn15 : o15.val.length = o14.val.length + 32 := by
    rw [hv14, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl14]
  have hl15 : (arrayAt f ⟨15, by decide⟩).val.length = 8 := (arrayAt f ⟨15, by decide⟩).property
  obtain ⟨o16, he15, hv15⟩ := public_fields_bytes o15
    (Array.to_slice (arrayAt f ⟨15, by decide⟩)) (by simpa using hc ⟨15, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl15]
      omega)
  have hn16 : o16.val.length = o15.val.length + 32 := by
    rw [hv15, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl15]
  have hl16 : (arrayAt f ⟨16, by decide⟩).val.length = 8 := (arrayAt f ⟨16, by decide⟩).property
  obtain ⟨o17, he16, hv16⟩ := public_fields_bytes o16
    (Array.to_slice (arrayAt f ⟨16, by decide⟩)) (by simpa using hc ⟨16, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl16]
      omega)
  have hn17 : o17.val.length = o16.val.length + 32 := by
    rw [hv16, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl16]
  have hl17 : (arrayAt f ⟨17, by decide⟩).val.length = 8 := (arrayAt f ⟨17, by decide⟩).property
  obtain ⟨o18, he17, hv17⟩ := public_fields_bytes o17
    (Array.to_slice (arrayAt f ⟨17, by decide⟩)) (by simpa using hc ⟨17, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl17]
      omega)
  have hn18 : o18.val.length = o17.val.length + 32 := by
    rw [hv17, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl17]
  have hl18 : (arrayAt f ⟨18, by decide⟩).val.length = 8 := (arrayAt f ⟨18, by decide⟩).property
  obtain ⟨o19, he18, hv18⟩ := public_fields_bytes o18
    (Array.to_slice (arrayAt f ⟨18, by decide⟩)) (by simpa using hc ⟨18, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl18]
      omega)
  have hn19 : o19.val.length = o18.val.length + 32 := by
    rw [hv18, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl18]
  have hl19 : (arrayAt f ⟨19, by decide⟩).val.length = 8 := (arrayAt f ⟨19, by decide⟩).property
  obtain ⟨o20, he19, hv19⟩ := public_fields_bytes o19
    (Array.to_slice (arrayAt f ⟨19, by decide⟩)) (by simpa using hc ⟨19, by decide⟩) (by
      simp only [Array.to_slice, Slice.from_val, hl19]
      omega)
  have hn20 : o20.val.length = o19.val.length + 32 := by
    rw [hv19, List.length_append, fieldBytes_length]
    simp [Array.to_slice, hl19]
  have idx0 : Array.index_usize f 0#usize = .ok (arrayAt f ⟨0, by decide⟩) := by
    simpa using array_index_at f 0#usize (by decide)
  have idx1 : Array.index_usize f 1#usize = .ok (arrayAt f ⟨1, by decide⟩) := by
    simpa using array_index_at f 1#usize (by decide)
  have idx2 : Array.index_usize f 2#usize = .ok (arrayAt f ⟨2, by decide⟩) := by
    simpa using array_index_at f 2#usize (by decide)
  have idx3 : Array.index_usize f 3#usize = .ok (arrayAt f ⟨3, by decide⟩) := by
    simpa using array_index_at f 3#usize (by decide)
  have idx4 : Array.index_usize f 4#usize = .ok (arrayAt f ⟨4, by decide⟩) := by
    simpa using array_index_at f 4#usize (by decide)
  have idx5 : Array.index_usize f 5#usize = .ok (arrayAt f ⟨5, by decide⟩) := by
    simpa using array_index_at f 5#usize (by decide)
  have idx6 : Array.index_usize f 6#usize = .ok (arrayAt f ⟨6, by decide⟩) := by
    simpa using array_index_at f 6#usize (by decide)
  have idx7 : Array.index_usize f 7#usize = .ok (arrayAt f ⟨7, by decide⟩) := by
    simpa using array_index_at f 7#usize (by decide)
  have idx8 : Array.index_usize f 8#usize = .ok (arrayAt f ⟨8, by decide⟩) := by
    simpa using array_index_at f 8#usize (by decide)
  have idx9 : Array.index_usize f 9#usize = .ok (arrayAt f ⟨9, by decide⟩) := by
    simpa using array_index_at f 9#usize (by decide)
  have idx10 : Array.index_usize f 10#usize = .ok (arrayAt f ⟨10, by decide⟩) := by
    simpa using array_index_at f 10#usize (by decide)
  have idx11 : Array.index_usize f 11#usize = .ok (arrayAt f ⟨11, by decide⟩) := by
    simpa using array_index_at f 11#usize (by decide)
  have idx12 : Array.index_usize f 12#usize = .ok (arrayAt f ⟨12, by decide⟩) := by
    simpa using array_index_at f 12#usize (by decide)
  have idx13 : Array.index_usize f 13#usize = .ok (arrayAt f ⟨13, by decide⟩) := by
    simpa using array_index_at f 13#usize (by decide)
  have idx14 : Array.index_usize f 14#usize = .ok (arrayAt f ⟨14, by decide⟩) := by
    simpa using array_index_at f 14#usize (by decide)
  have idx15 : Array.index_usize f 15#usize = .ok (arrayAt f ⟨15, by decide⟩) := by
    simpa using array_index_at f 15#usize (by decide)
  have idx16 : Array.index_usize f 16#usize = .ok (arrayAt f ⟨16, by decide⟩) := by
    simpa using array_index_at f 16#usize (by decide)
  have idx17 : Array.index_usize f 17#usize = .ok (arrayAt f ⟨17, by decide⟩) := by
    simpa using array_index_at f 17#usize (by decide)
  have idx18 : Array.index_usize f 18#usize = .ok (arrayAt f ⟨18, by decide⟩) := by
    simpa using array_index_at f 18#usize (by decide)
  have idx19 : Array.index_usize f 19#usize = .ok (arrayAt f ⟨19, by decide⟩) := by
    simpa using array_index_at f 19#usize (by decide)
  refine ⟨o20, ?_, ?_⟩
  · unfold r0.Public.public_bytes.frontier
    rw [idx0]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he0]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx1]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he1]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx2]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he2]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx3]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he3]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx4]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he4]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx5]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he5]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx6]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he6]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx7]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he7]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx8]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he8]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx9]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he9]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx10]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he10]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx11]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he11]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx12]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he12]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx13]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he13]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx14]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he14]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx15]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he15]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx16]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he16]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx17]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he17]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx18]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he18]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]
    rw [idx19]
    simp (config := { zetaHave := true }) only [Aeneas.Std.lift, bind_ok, bind_tc_ok]
    rw [he19]
    simp (config := { zetaHave := true }) only [bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.uncurry]

  · simp only [hv19, hv18, hv17, hv16, hv15, hv14, hv13, hv12, hv11, hv10, hv9, hv8, hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0, Array.to_slice,
      Slice.from_val, frontierByteList, List.append_assoc]

#print axioms fieldBytes_length
#print axioms array_index_at
#print axioms public_frontier_bytes
end AspisRefine.Semantic
