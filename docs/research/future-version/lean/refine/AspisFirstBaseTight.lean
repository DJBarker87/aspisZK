import AspisFirstBaseAccumulate
import AspisFirstBaseOutput
import AspisFirstBaseStorage

open scoped BigOperators
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Successful tight-base allocation/accumulation/output join. The allocator
contract preserves contents; actual successful source return supplies success.
The physical-sum statement covers every output coordinate. -/
theorem first_base_tight_refines
    (reserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (openings : Slice U8) (circle : Slice (Array aspis_core.field.QM31 4#usize))
    (out : alloc.vec.Vec (Array aspis_core.field.QM31 4#usize))
    (hlen : 17952 ≤ openings.val.length) (hcircle : 22 ≤ circle.val.length)
    (scan : ∀ j : Fin 22, FirstBaseScan (firstQuery480 openings j (first_base_window_bound openings hlen j)))
    (cc : ∀ j : Fin 22, ∀ k : Fin 4, CanonQM31 ((circle.val[j.val]'(Nat.lt_of_lt_of_le j.isLt hcircle)).val[k.val]'(by simp)))
    (accepted : aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight openings circle = Result.ok (.Ok out)) :
    out.val.length = 26 ∧ ∀ a : Fin 26, ∀ b : Fin 4,
      CanonQM31 (firstBaseOutputAt out a b) ∧
      absQM31 (firstBaseOutputAt out a b) =
        (⟨⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 0,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 1⟩,
           ⟨∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 2,
             ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b 3⟩⟩ : QM31Exact) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight at accepted
  have mul : Usize.wrapping_mul 26#usize 16#usize = 416#usize := by
    apply UScalar.val_eq_imp
    rw [geometry_small_mul]
    · simp only [UScalar.ofNatCore_val_eq]
    · simpa only [UScalar.ofNatCore_val_eq] using (by decide : 26*16 < 4294967296)
  simp only [mul,bind_lift] at accepted
  obtain ⟨r,hr,accepted⟩ := (first_bind_return _ _ _).mp accepted
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
  | Ok raw =>
    have eraw := first_heap_filled_u64 reserve 416#usize 0#u64 raw hr
    have lr : raw.val.length = 416 := by
      have h := congrArg List.length eraw
      simpa only [List.length_replicate,UScalar.ofNatCore_val_eq] using h
    let init : Array U64 416#usize := Array.from raw.val (by simpa using lr)
    have iz (a : Fin 26) (b c : Fin 4) : firstBaseAt init a b c = 0#u64 := by
      have hb := first_base_index_bound a b c
      have hraw : firstBaseIndex a b c < raw.val.length := by rw [lr]; exact hb
      have h := congrArg (fun xs : List U64 => xs[firstBaseIndex a b c]?) eraw
      simp only [List.getElem?_replicate,UScalar.ofNatCore_val_eq,if_pos hb] at h
      rw [List.getElem?_eq_getElem hraw] at h
      simpa only [firstBaseAt,init,Array.from_val] using Option.some.inj h
    obtain ⟨mid,hacc,hbound,hvalues⟩ := first_base_accumulate_refines init openings circle hlen hcircle scan cc (by
      intro a b c
      rw [iz a b c]
      decide)
    have hs : raw.slice.len = 416#usize := by
      apply UScalar.val_eq_imp
      change raw.val.length = 416
      exact lr
    simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
      alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice,
      core.slice.index.SliceIndexRangeFullSlice.index_mut,bind_tc_eq,pure_tc_eq,
      core.array.TryFromMutArraySlice.try_from,hs,_root_.dite_true] at accepted
    change Aeneas.Std.bind (aspis_r1_cost_probe.verifier.candidate.one_tx.base_accumulate init openings circle) _ = _ at accepted
    rw [hacc] at accepted
    simp! only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
    obtain ⟨rseed,hseed,accepted⟩ := (first_bind_return _ _ _).mp accepted
    cases rseed with
    | Err e =>
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at accepted
    | Ok seed =>
      have lseed := first_heap_filled_length reserve _ _ _ seed hseed
      change seed.val.length = 26 at lseed
      have eb := first_base_storage_back raw lr mid
      simp! only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at accepted
      change Aeneas.Std.bind
        (aspis_r1_cost_probe.verifier.candidate.one_tx.base_lanes_tight_loop0
          ⟨0#usize,26#usize⟩ (⟨firstBaseMutBack raw (.Ok mid)⟩ : alloc.vec.Vec U64) seed) _ =
          Result.ok (core.result.Result.Ok out) at accepted
      rw [eb] at accepted
      obtain ⟨result,ho,lresult,stored⟩ := first_base_output_refines mid (firstBaseVec mid) seed (by simp [firstBaseVec]) lseed
      simp only [ho,bind_ok,Result.ok.injEq,core.result.Result.Ok.injEq] at accepted
      subst out
      refine ⟨lresult,?_⟩
      intro a b
      refine ⟨(stored a b).1,?_⟩
      rw [(stored a b).2]
      have hv (c : Fin 4) : ((firstBaseAt mid a b c).val : M31Exact) =
          ∑ j ∈ Finset.range 22, firstBaseTerm openings circle hlen hcircle j a b c := by
        simpa only [iz a b c,UScalar.ofNatCore_val_eq,Nat.cast_zero,zero_add] using hvalues a b c
      unfold firstBaseValue
      rw [hv 0,hv 1,hv 2,hv 3]

#print axioms first_base_tight_refines
end AspisRefine
