import AspisBlitzRustConvW4Coefficients
import AspisFirstBaseTight

set_option autoImplicit false
namespace AspisBlitzRustConvW4
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisV8R15.ExactTowerBase

/-- Tight base producer succeeds on the forward proof's scan/coefficient
representation domain, under the explicitly proposed allocation-success row. -/
theorem base_lanes_success (N : Nat) (success : TryReserveExactSucceedsUpTo N)
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (bound : 3328 ≤ N)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp))) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle = .ok (.Ok out) := by
  obtain ⟨raw,hraw,lr⟩ := filled_success N success reserve .u64 core.marker.CopyU64
    416#usize 0#u64 (by rfl) (by change 3328 ≤ N; exact bound)
  change alloc.vec.Vec U64 at raw
  change raw.val.length = 416 at lr
  have eraw := first_heap_filled_u64 reserve 416#usize 0#u64 raw hraw
  let init : Array U64 416#usize := Array.from raw.val (by simpa using lr)
  have iz (a : Fin 26) (b c : Fin 4) : firstBaseAt init a b c = 0#u64 := by
    have hb := first_base_index_bound a b c
    have hraw' : firstBaseIndex a b c < raw.val.length := by rw [lr]; exact hb
    have h := congrArg (fun xs : List U64 => xs[firstBaseIndex a b c]?) eraw
    simp only [List.getElem?_replicate,UScalar.ofNatCore_val_eq,if_pos hb] at h
    rw [List.getElem?_eq_getElem hraw'] at h
    simpa only [firstBaseAt,init,Array.from_val] using Option.some.inj h
  obtain ⟨mid,hacc,_,_⟩ := first_base_accumulate_refines init openings circle hlen hcircle scan cc (by
    intro a b c
    rw [iz a b c]
    decide)
  obtain ⟨seed,hseed,lseed⟩ := filled_success N success reserve .qm31x4
    (Array.Insts.CoreMarkerCopy 4#usize aspis_core.field.QM31.Insts.CoreMarkerCopy)
    26#usize (Array.repeat 4#usize aspis_core.field.QM31.ZERO) (qm31_array_clone 4#usize _)
    (by change 1664 ≤ N; omega)
  change alloc.vec.Vec (Array aspis_core.field.QM31 4#usize) at seed
  change seed.val.length = 26 at lseed
  have eb := first_base_storage_back raw lr mid
  obtain ⟨result,ho,_,_⟩ := first_base_output_refines mid (firstBaseVec mid) seed
    (by simp only [firstBaseVec,alloc.vec.Vec.from_val]) lseed
  have mul : Usize.wrapping_mul 26#usize 16#usize = 416#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · rfl
    · decide
  have hs : raw.slice.len = 416#usize := by
    apply UScalar.val_eq_imp
    change raw.val.length = 416
    exact lr
  refine ⟨result,?_⟩
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight
  simp only [mul,bind_lift]
  refine (first_bind_return _ _ _).2 ⟨.Ok raw,hraw,?_⟩
  simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice,
    core.slice.index.SliceIndexRangeFullSlice.index_mut,bind_tc_eq,pure_tc_eq,
    core.array.TryFromMutArraySlice.try_from,hs,_root_.dite_true]
  change Aeneas.Std.bind (aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate init openings circle) _ = _
  rw [hacc]
  simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  refine (first_bind_return _ _ _).2 ⟨.Ok seed,hseed,?_⟩
  simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.map_err]
  change Aeneas.Std.bind
    (aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
      ⟨0#usize,26#usize⟩ (⟨firstBaseMutBack raw (.Ok mid)⟩ : alloc.vec.Vec U64) seed) _ = _
  rw [eb,ho]
  simp only [bind_ok]

#check base_lanes_success
#print axioms base_lanes_success
end AspisBlitzRustConvW4
