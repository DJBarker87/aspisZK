import AuxWriter
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem path_cur_array_return (platform : PlatformWord64) (c : path_arrays.closure) (out : Array (Array U32 8#usize) 24#usize)
    (h : core.array.from_fn 24#usize path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 c = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply std_from_fn_preserves _ _ _ _ CanonArray (fun _ => True) _ _ trivial ?_ h
  rintro ⟨w, p⟩ i x c' _ hh
  simp only [path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
    path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
  obtain ⟨a, ha, hh⟩ := bind_returns _ _ _ hh
  have ca := tree_cur_return platform _ _ _ _ ha
  cases Result.ok_injective hh
  exact ⟨ca, trivial⟩

def CanonPathPairs (c : path_arrays.closure_2) : Prop :=
  ∀ d ∈ c.val, CanonArray d.1 ∧ CanonArray d.2

theorem path_pairs_array_return (c : path_arrays.closure_1) out
    (hc : (∀ d ∈ c.1.val, CanonArray d) ∧ (∀ d ∈ c.2.sibs.val, CanonArray d))
    (h : core.array.from_fn 24#usize path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328 c = ok out) :
    CanonPathPairs out := by
  apply std_from_fn_preserves _ _ _ _ (fun d : Array U32 8#usize × Array U32 8#usize => CanonArray d.1 ∧ CanonArray d.2)
    (fun c : path_arrays.closure_1 => (∀ d ∈ c.1.val, CanonArray d) ∧ (∀ d ∈ c.2.sibs.val, CanonArray d))
    _ _ hc ?_ h
  rintro ⟨a, w⟩ i x c' ⟨ha, hw⟩ hh
  simp only [path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328,
    path_arrays.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePairArrayU328ArrayU328.call_mut] at hh
  obtain ⟨a1, h1, hh⟩ := bind_returns _ _ _ hh
  have c1 := array_index_preserves CanonArray _ ha _ _ h1
  obtain ⟨a2, h2, hh⟩ := bind_returns _ _ _ hh
  have c2 := array_index_preserves CanonArray _ hw _ _ h2
  obtain ⟨b, _, hh⟩ := bind_returns _ _ _ hh
  obtain ⟨⟨l, r⟩, hp, hh⟩ := bind_returns _ _ _ hh
  have cp := ordered_return _ _ _ _ _ c1 c2 hp
  cases Result.ok_injective hh
  exact ⟨cp, ha, hw⟩

theorem path_left_array_return (c : path_arrays.closure_2) (out : Array (Array U32 8#usize) 24#usize) (hc : CanonPathPairs c)
    (h : core.array.from_fn 24#usize path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 c = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply std_from_fn_preserves _ _ _ _ CanonArray CanonPathPairs _ _ hc ?_ h
  intro c i x c' hc hh
  simp only [path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
    path_arrays.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
  obtain ⟨⟨l, r⟩, hp, hh⟩ := bind_returns _ _ _ hh
  have cp := array_index_preserves (fun d : Array U32 8#usize × Array U32 8#usize => CanonArray d.1 ∧ CanonArray d.2) _ hc _ _ hp
  cases Result.ok_injective hh
  exact ⟨cp.1, hc⟩

theorem path_right_array_return (c : path_arrays.closure_3) (out : Array (Array U32 8#usize) 24#usize) (hc : CanonPathPairs c)
    (h : core.array.from_fn 24#usize path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 c = ok out) :
    ∀ d ∈ out.val, CanonArray d := by
  apply std_from_fn_preserves _ _ _ _ CanonArray CanonPathPairs _ _ hc ?_ h
  intro c i x c' hc hh
  simp only [path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
    path_arrays.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
  obtain ⟨⟨l, r⟩, hp, hh⟩ := bind_returns _ _ _ hh
  have cp := array_index_preserves (fun d : Array U32 8#usize × Array U32 8#usize => CanonArray d.1 ∧ CanonArray d.2) _ hc _ _ hp
  cases Result.ok_injective hh
  exact ⟨cp.2, hc⟩

theorem path_arrays_closed : PathArraysClosure := by
  intro platform w p cur left right hc h
  have hs := hc.2.2.2.2.2.2.1
  unfold path_arrays at h
  obtain ⟨a, ha, h⟩ := bind_returns _ _ _ h
  have ca := path_cur_array_return platform _ _ ha
  obtain ⟨lr, hlr, h⟩ := bind_returns _ _ _ h
  have clr := path_pairs_array_return _ _ ⟨ca, hs⟩ hlr
  obtain ⟨l, hl, h⟩ := bind_returns _ _ _ h
  have cl := path_left_array_return _ _ clr hl
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  have cr := path_right_array_return _ _ clr hr
  cases Result.ok_injective h
  exact ⟨ca, cl, cr⟩

#print axioms path_arrays_closed
end I1
