import ScanCanonical
import LeafBytes
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

theorem opening_size : OPENING_BYTES = Result.ok 928#usize := by
  simp only [OPENING_BYTES,first_len,second_len,folded_len,bind_ok,
    usize_add_result 512#usize 160#usize 672#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 672#usize 32#usize 704#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 704#usize 32#usize 736#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 736#usize 160#usize 896#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 896#usize 32#usize 928#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem semantic_size : SEMANTIC_BYTES = Result.ok 8024#usize := by
  simp only [SEMANTIC_BYTES,SEMANTIC_PREFIX_BYTES,SEM_ROUND_COEFFS,F_BYTES,COLS,bind_ok,
    usize_mul_result 28#usize 5#usize 140#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 32#usize 140#usize 172#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 172#usize 32#usize 204#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 204#usize 20#usize 224#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 27#usize 20#usize 540#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 10#usize 540#usize 5400#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 224#usize 5400#usize 5624#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 4#usize 30#usize 120#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 120#usize 20#usize 2400#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 5624#usize 2400#usize 8024#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem ood_start : OFF_OOD = Result.ok 8040#usize := by
  simp only [OFF_OOD,OFF_SEMANTIC,OFF_HEADER,HEADER_BYTES,semantic_size,bind_ok,
    usize_add_result 0#usize 16#usize 16#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 16#usize 8024#usize 8040#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem round_size : ROUND_BYTES = Result.ok 240#usize := by
  rw [ROUND_BYTES,FOLD_ROUND_COEFFS,G_BYTES]
  exact usize_mul_result _ _ _ rfl

theorem folded_start : OFF_FOLDED_ROOT = Result.ok 10120#usize := by
  simp only [OFF_FOLDED_ROOT,OFF_ROUND0,OFF_INACTIVE,INACTIVE_BYTES,OOD_ENDPOINTS_BYTES,
    OOD_POINTS,COLS,F_BYTES,ood_start,round_size,bind_ok,
    usize_mul_result 3#usize 30#usize 90#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 90#usize 20#usize 1800#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 8040#usize 1800#usize 9840#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 9840#usize 40#usize 9880#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 9880#usize 240#usize 10120#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem round1_start : OFF_ROUND1 = Result.ok 10152#usize := by
  rw [OFF_ROUND1,folded_start,bind_ok,FOLDED_ROOT_BYTES]
  exact usize_add_result _ _ _ rfl

theorem openings_start : OFF_OPENINGS = Result.ok 12952#usize := by
  simp only [OFF_OPENINGS,OFF_FINAL,round1_start,round_size,FINAL_BYTES,G_BYTES,bind_ok,
    usize_add_result 10152#usize 240#usize 10392#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_mul_result 64#usize 40#usize 2560#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 10392#usize 2560#usize 12952#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem nodes_start : OFF_NODES = Result.ok 32440#usize := by
  simp only [OFF_NODES,openings_start,OPENINGS_BYTES,opening_size,QUERIES,bind_ok,
    usize_mul_result 21#usize 928#usize 19488#usize (by simp only [UScalar.ofNatCore_val_eq]),
    usize_add_result 12952#usize 19488#usize 32440#usize (by simp only [UScalar.ofNatCore_val_eq])]

theorem region (b : Slice U8) (i j : Usize) (n : ℕ) (eq : j.val = i.val+n)
    (bound : j.val ≤ b.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := i, «end» := j } = Result.ok s ∧
      s.val.length = n ∧ bytes s.val = slice (bytes b.val) i.val n := by
  obtain ⟨s,e,h⟩ := leaf_slice b i j (by omega) bound
  rw [show j.val - i.val = n by omega] at h
  refine ⟨s,e,?_,h⟩
  rw [← bytes_length,h,slice,List.length_take,List.length_drop,min_eq_left (by rw [bytes_length]; omega)]

#print axioms opening_size
#print axioms semantic_size
#print axioms ood_start
#print axioms round_size
#print axioms folded_start
#print axioms round1_start
#print axioms openings_start
#print axioms nodes_start
#print axioms region
end
end V2.Refine
