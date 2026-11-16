import AspisParserScalar
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe

theorem compact_semantic_values : compact.SEMANTIC_COMPACT_VALUES = .ok 426#usize := by
  simp only [compact.SEMANTIC_COMPACT_VALUES, bind_ok]
  rw [usize_mul_result 10#usize 28#usize 280#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 1#usize 280#usize 281#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 87#usize 29#usize 116#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 281#usize 116#usize 397#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 397#usize 29#usize 426#usize (by decide)]

theorem logical_semantic_bytes : compact.LOGICAL_SEMANTIC = .ok 13831#usize := by
  simp only [compact.LOGICAL_SEMANTIC, verifier.SEMANTIC_BYTES, bind_ok]
  rw [usize_mul_result 29#usize 32#usize 928#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 12903#usize 928#usize 13831#usize (by decide)]

theorem compact_semantic_bytes : compact.COMPACT_SEMANTIC = .ok 7015#usize := by
  simp only [compact.COMPACT_SEMANTIC, compact_semantic_values, logical_semantic_bytes, bind_ok]
  rw [usize_mul_result 16#usize 426#usize 6816#usize (by decide)]
  simp only [bind_ok]
  rw [usize_sub_result 13831#usize 6816#usize 7015#usize (by decide) (by decide)]

theorem offset_y1 : compact.OFF_Y1 = .ok 7031#usize := by
  simp only [compact.OFF_Y1, compact_semantic_bytes, compact.OFF_SEMANTIC, bind_ok]
  rw [usize_add_result 16#usize 7015#usize 7031#usize (by decide)]

theorem offset_inactive : compact.OFF_INACTIVE = .ok 7495#usize := by
  simp only [compact.OFF_INACTIVE, offset_y1, compact.COMPACT_Y1, bind_ok]
  rw [usize_mul_result 29#usize 16#usize 464#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 7031#usize 464#usize 7495#usize (by decide)]

theorem offset_round0 : compact.OFF_ROUND0 = .ok 7527#usize := by
  simp only [compact.OFF_ROUND0, offset_inactive, bind_ok]
  rw [usize_add_result 7495#usize 32#usize 7527#usize (by decide)]

theorem offset_folded_root : compact.OFF_FOLDED_ROOT = .ok 7751#usize := by
  simp only [compact.OFF_FOLDED_ROOT, offset_round0, bind_ok]
  rw [usize_add_result 7527#usize 224#usize 7751#usize (by decide)]

theorem offset_round1 : compact.OFF_ROUND1 = .ok 7783#usize := by
  simp only [compact.OFF_ROUND1, offset_folded_root, bind_ok]
  rw [usize_add_result 7751#usize 32#usize 7783#usize (by decide)]

theorem offset_final : compact.OFF_FINAL = .ok 8007#usize := by
  simp only [compact.OFF_FINAL, offset_round1, bind_ok]
  rw [usize_add_result 7783#usize 224#usize 8007#usize (by decide)]

theorem offset_openings : compact.OFF_OPENINGS = .ok 10055#usize := by
  simp only [compact.OFF_OPENINGS, compact.FINAL_LEN, offset_final, bind_ok]
  rw [usize_mul_result 64#usize 32#usize 2048#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 8007#usize 2048#usize 10055#usize (by decide)]

theorem opening_bytes : compact.OPENING = .ok 832#usize := by
  simp only [compact.OPENING, bind_ok]
  rw [usize_add_result 480#usize 128#usize 608#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 608#usize 32#usize 640#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 640#usize 32#usize 672#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 672#usize 128#usize 800#usize (by decide)]
  simp only [bind_ok]
  rw [usize_add_result 800#usize 32#usize 832#usize (by decide)]

#print axioms compact_semantic_values
#print axioms logical_semantic_bytes
#print axioms compact_semantic_bytes
#print axioms offset_y1
#print axioms offset_inactive
#print axioms offset_round0
#print axioms offset_folded_root
#print axioms offset_round1
#print axioms offset_final
#print axioms offset_openings
#print axioms opening_bytes
end AspisRefine.Parser
