import AspisPinnedSegmentReads
import AspisPinnedTree1Data
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortFrozenOrder
open PinnedCertificates
attribute [local instance] Classical.propDecidable
def tree1Piece0 : Bytes := tree1Word000 ++ tree1Word001 ++ tree1Word002 ++ tree1Word003 ++ List.replicate 0 0
theorem tree1Piece0_read : slice proofBytes 37831 128 = tree1Piece0 := by
  rw [← slice_slice proofBytes 37223 1024 608 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece1 : Bytes := tree1Word004 ++ tree1Word005 ++ tree1Word006 ++ tree1Word007 ++ List.replicate 0 0
theorem tree1Piece1_read : slice proofBytes 37959 128 = tree1Piece1 := by
  rw [← slice_slice proofBytes 37223 1024 736 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece2 : Bytes := tree1Word008 ++ tree1Word009 ++ tree1Word010 ++ tree1Word011 ++ List.replicate 0 0
theorem tree1Piece2_read : slice proofBytes 38087 128 = tree1Piece2 := by
  rw [← slice_slice proofBytes 37223 1024 864 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece3 : Bytes := tree1Word012 ++ List.replicate 0 0
theorem tree1Piece3_read : slice proofBytes 38215 32 = tree1Piece3 := by
  rw [← slice_slice proofBytes 37223 1024 992 32 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece4 : Bytes := tree1Word013 ++ tree1Word014 ++ tree1Word015 ++ List.replicate 0 0
theorem tree1Piece4_read : slice proofBytes 38247 96 = tree1Piece4 := by
  rw [← slice_slice proofBytes 38247 1024 0 96 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece5 : Bytes := tree1Word016 ++ tree1Word017 ++ tree1Word018 ++ tree1Word019 ++ List.replicate 0 0
theorem tree1Piece5_read : slice proofBytes 38343 128 = tree1Piece5 := by
  rw [← slice_slice proofBytes 38247 1024 96 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece6 : Bytes := tree1Word020 ++ tree1Word021 ++ tree1Word022 ++ tree1Word023 ++ List.replicate 0 0
theorem tree1Piece6_read : slice proofBytes 38471 128 = tree1Piece6 := by
  rw [← slice_slice proofBytes 38247 1024 224 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece7 : Bytes := tree1Word024 ++ tree1Word025 ++ tree1Word026 ++ tree1Word027 ++ List.replicate 0 0
theorem tree1Piece7_read : slice proofBytes 38599 128 = tree1Piece7 := by
  rw [← slice_slice proofBytes 38247 1024 352 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece8 : Bytes := tree1Word028 ++ tree1Word029 ++ tree1Word030 ++ tree1Word031 ++ List.replicate 0 0
theorem tree1Piece8_read : slice proofBytes 38727 128 = tree1Piece8 := by
  rw [← slice_slice proofBytes 38247 1024 480 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece9 : Bytes := tree1Word032 ++ tree1Word033 ++ tree1Word034 ++ tree1Word035 ++ List.replicate 0 0
theorem tree1Piece9_read : slice proofBytes 38855 128 = tree1Piece9 := by
  rw [← slice_slice proofBytes 38247 1024 608 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece10 : Bytes := tree1Word036 ++ tree1Word037 ++ tree1Word038 ++ tree1Word039 ++ List.replicate 0 0
theorem tree1Piece10_read : slice proofBytes 38983 128 = tree1Piece10 := by
  rw [← slice_slice proofBytes 38247 1024 736 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece11 : Bytes := tree1Word040 ++ tree1Word041 ++ tree1Word042 ++ tree1Word043 ++ List.replicate 0 0
theorem tree1Piece11_read : slice proofBytes 39111 128 = tree1Piece11 := by
  rw [← slice_slice proofBytes 38247 1024 864 128 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece12 : Bytes := tree1Word044 ++ List.replicate 0 0
theorem tree1Piece12_read : slice proofBytes 39239 32 = tree1Piece12 := by
  rw [← slice_slice proofBytes 38247 1024 992 32 (by omega), segmentRead061]
  simp only [slice, segment061, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece13 : Bytes := tree1Word045 ++ tree1Word046 ++ tree1Word047 ++ List.replicate 0 0
theorem tree1Piece13_read : slice proofBytes 39271 96 = tree1Piece13 := by
  rw [← slice_slice proofBytes 39271 1024 0 96 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece14 : Bytes := tree1Word048 ++ tree1Word049 ++ tree1Word050 ++ tree1Word051 ++ List.replicate 0 0
theorem tree1Piece14_read : slice proofBytes 39367 128 = tree1Piece14 := by
  rw [← slice_slice proofBytes 39271 1024 96 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece15 : Bytes := tree1Word052 ++ tree1Word053 ++ tree1Word054 ++ tree1Word055 ++ List.replicate 0 0
theorem tree1Piece15_read : slice proofBytes 39495 128 = tree1Piece15 := by
  rw [← slice_slice proofBytes 39271 1024 224 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece16 : Bytes := tree1Word056 ++ tree1Word057 ++ tree1Word058 ++ tree1Word059 ++ List.replicate 0 0
theorem tree1Piece16_read : slice proofBytes 39623 128 = tree1Piece16 := by
  rw [← slice_slice proofBytes 39271 1024 352 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece17 : Bytes := tree1Word060 ++ tree1Word061 ++ tree1Word062 ++ tree1Word063 ++ List.replicate 0 0
theorem tree1Piece17_read : slice proofBytes 39751 128 = tree1Piece17 := by
  rw [← slice_slice proofBytes 39271 1024 480 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece18 : Bytes := tree1Word064 ++ tree1Word065 ++ tree1Word066 ++ tree1Word067 ++ List.replicate 0 0
theorem tree1Piece18_read : slice proofBytes 39879 128 = tree1Piece18 := by
  rw [← slice_slice proofBytes 39271 1024 608 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece19 : Bytes := tree1Word068 ++ tree1Word069 ++ tree1Word070 ++ tree1Word071 ++ List.replicate 0 0
theorem tree1Piece19_read : slice proofBytes 40007 128 = tree1Piece19 := by
  rw [← slice_slice proofBytes 39271 1024 736 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece20 : Bytes := tree1Word072 ++ tree1Word073 ++ tree1Word074 ++ tree1Word075 ++ List.replicate 0 0
theorem tree1Piece20_read : slice proofBytes 40135 128 = tree1Piece20 := by
  rw [← slice_slice proofBytes 39271 1024 864 128 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece21 : Bytes := tree1Word076 ++ List.replicate 0 0
theorem tree1Piece21_read : slice proofBytes 40263 32 = tree1Piece21 := by
  rw [← slice_slice proofBytes 39271 1024 992 32 (by omega), segmentRead062]
  simp only [slice, segment062, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece22 : Bytes := tree1Word077 ++ tree1Word078 ++ tree1Word079 ++ List.replicate 0 0
theorem tree1Piece22_read : slice proofBytes 40295 96 = tree1Piece22 := by
  rw [← slice_slice proofBytes 40295 1024 0 96 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece23 : Bytes := tree1Word080 ++ tree1Word081 ++ tree1Word082 ++ tree1Word083 ++ List.replicate 0 0
theorem tree1Piece23_read : slice proofBytes 40391 128 = tree1Piece23 := by
  rw [← slice_slice proofBytes 40295 1024 96 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece24 : Bytes := tree1Word084 ++ tree1Word085 ++ tree1Word086 ++ tree1Word087 ++ List.replicate 0 0
theorem tree1Piece24_read : slice proofBytes 40519 128 = tree1Piece24 := by
  rw [← slice_slice proofBytes 40295 1024 224 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece25 : Bytes := tree1Word088 ++ tree1Word089 ++ tree1Word090 ++ tree1Word091 ++ List.replicate 0 0
theorem tree1Piece25_read : slice proofBytes 40647 128 = tree1Piece25 := by
  rw [← slice_slice proofBytes 40295 1024 352 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece26 : Bytes := tree1Word092 ++ tree1Word093 ++ tree1Word094 ++ tree1Word095 ++ List.replicate 0 0
theorem tree1Piece26_read : slice proofBytes 40775 128 = tree1Piece26 := by
  rw [← slice_slice proofBytes 40295 1024 480 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece27 : Bytes := tree1Word096 ++ tree1Word097 ++ tree1Word098 ++ tree1Word099 ++ List.replicate 0 0
theorem tree1Piece27_read : slice proofBytes 40903 128 = tree1Piece27 := by
  rw [← slice_slice proofBytes 40295 1024 608 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece28 : Bytes := tree1Word100 ++ tree1Word101 ++ tree1Word102 ++ tree1Word103 ++ List.replicate 0 0
theorem tree1Piece28_read : slice proofBytes 41031 128 = tree1Piece28 := by
  rw [← slice_slice proofBytes 40295 1024 736 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece29 : Bytes := tree1Word104 ++ tree1Word105 ++ tree1Word106 ++ tree1Word107 ++ List.replicate 0 0
theorem tree1Piece29_read : slice proofBytes 41159 128 = tree1Piece29 := by
  rw [← slice_slice proofBytes 40295 1024 864 128 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece30 : Bytes := tree1Word108 ++ List.replicate 0 0
theorem tree1Piece30_read : slice proofBytes 41287 32 = tree1Piece30 := by
  rw [← slice_slice proofBytes 40295 1024 992 32 (by omega), segmentRead063]
  simp only [slice, segment063, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece31 : Bytes := tree1Word109 ++ tree1Word110 ++ tree1Word111 ++ List.replicate 0 0
theorem tree1Piece31_read : slice proofBytes 41319 96 = tree1Piece31 := by
  rw [← slice_slice proofBytes 41319 1024 0 96 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece32 : Bytes := tree1Word112 ++ tree1Word113 ++ tree1Word114 ++ tree1Word115 ++ List.replicate 0 0
theorem tree1Piece32_read : slice proofBytes 41415 128 = tree1Piece32 := by
  rw [← slice_slice proofBytes 41319 1024 96 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece33 : Bytes := tree1Word116 ++ tree1Word117 ++ tree1Word118 ++ tree1Word119 ++ List.replicate 0 0
theorem tree1Piece33_read : slice proofBytes 41543 128 = tree1Piece33 := by
  rw [← slice_slice proofBytes 41319 1024 224 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece34 : Bytes := tree1Word120 ++ tree1Word121 ++ tree1Word122 ++ tree1Word123 ++ List.replicate 0 0
theorem tree1Piece34_read : slice proofBytes 41671 128 = tree1Piece34 := by
  rw [← slice_slice proofBytes 41319 1024 352 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece35 : Bytes := tree1Word124 ++ tree1Word125 ++ tree1Word126 ++ tree1Word127 ++ List.replicate 0 0
theorem tree1Piece35_read : slice proofBytes 41799 128 = tree1Piece35 := by
  rw [← slice_slice proofBytes 41319 1024 480 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece36 : Bytes := tree1Word128 ++ tree1Word129 ++ tree1Word130 ++ tree1Word131 ++ List.replicate 0 0
theorem tree1Piece36_read : slice proofBytes 41927 128 = tree1Piece36 := by
  rw [← slice_slice proofBytes 41319 1024 608 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece37 : Bytes := tree1Word132 ++ tree1Word133 ++ tree1Word134 ++ tree1Word135 ++ List.replicate 0 0
theorem tree1Piece37_read : slice proofBytes 42055 128 = tree1Piece37 := by
  rw [← slice_slice proofBytes 41319 1024 736 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece38 : Bytes := tree1Word136 ++ tree1Word137 ++ tree1Word138 ++ tree1Word139 ++ List.replicate 0 0
theorem tree1Piece38_read : slice proofBytes 42183 128 = tree1Piece38 := by
  rw [← slice_slice proofBytes 41319 1024 864 128 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece39 : Bytes := tree1Word140 ++ List.replicate 0 0
theorem tree1Piece39_read : slice proofBytes 42311 32 = tree1Piece39 := by
  rw [← slice_slice proofBytes 41319 1024 992 32 (by omega), segmentRead064]
  simp only [slice, segment064, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece40 : Bytes := tree1Word141 ++ tree1Word142 ++ tree1Word143 ++ List.replicate 0 0
theorem tree1Piece40_read : slice proofBytes 42343 96 = tree1Piece40 := by
  rw [← slice_slice proofBytes 42343 1024 0 96 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece41 : Bytes := tree1Word144 ++ tree1Word145 ++ tree1Word146 ++ tree1Word147 ++ List.replicate 0 0
theorem tree1Piece41_read : slice proofBytes 42439 128 = tree1Piece41 := by
  rw [← slice_slice proofBytes 42343 1024 96 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece42 : Bytes := tree1Word148 ++ tree1Word149 ++ tree1Word150 ++ tree1Word151 ++ List.replicate 0 0
theorem tree1Piece42_read : slice proofBytes 42567 128 = tree1Piece42 := by
  rw [← slice_slice proofBytes 42343 1024 224 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece43 : Bytes := tree1Word152 ++ tree1Word153 ++ tree1Word154 ++ tree1Word155 ++ List.replicate 0 0
theorem tree1Piece43_read : slice proofBytes 42695 128 = tree1Piece43 := by
  rw [← slice_slice proofBytes 42343 1024 352 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece44 : Bytes := tree1Word156 ++ tree1Word157 ++ tree1Word158 ++ tree1Word159 ++ List.replicate 0 0
theorem tree1Piece44_read : slice proofBytes 42823 128 = tree1Piece44 := by
  rw [← slice_slice proofBytes 42343 1024 480 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece45 : Bytes := tree1Word160 ++ tree1Word161 ++ tree1Word162 ++ tree1Word163 ++ List.replicate 0 0
theorem tree1Piece45_read : slice proofBytes 42951 128 = tree1Piece45 := by
  rw [← slice_slice proofBytes 42343 1024 608 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece46 : Bytes := tree1Word164 ++ tree1Word165 ++ tree1Word166 ++ tree1Word167 ++ List.replicate 0 0
theorem tree1Piece46_read : slice proofBytes 43079 128 = tree1Piece46 := by
  rw [← slice_slice proofBytes 42343 1024 736 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece47 : Bytes := tree1Word168 ++ tree1Word169 ++ tree1Word170 ++ tree1Word171 ++ List.replicate 0 0
theorem tree1Piece47_read : slice proofBytes 43207 128 = tree1Piece47 := by
  rw [← slice_slice proofBytes 42343 1024 864 128 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece48 : Bytes := tree1Word172 ++ List.replicate 0 0
theorem tree1Piece48_read : slice proofBytes 43335 32 = tree1Piece48 := by
  rw [← slice_slice proofBytes 42343 1024 992 32 (by omega), segmentRead065]
  simp only [slice, segment065, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece49 : Bytes := tree1Word173 ++ tree1Word174 ++ tree1Word175 ++ List.replicate 0 0
theorem tree1Piece49_read : slice proofBytes 43367 96 = tree1Piece49 := by
  rw [← slice_slice proofBytes 43367 1024 0 96 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece50 : Bytes := tree1Word176 ++ tree1Word177 ++ tree1Word178 ++ tree1Word179 ++ List.replicate 0 0
theorem tree1Piece50_read : slice proofBytes 43463 128 = tree1Piece50 := by
  rw [← slice_slice proofBytes 43367 1024 96 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece51 : Bytes := tree1Word180 ++ tree1Word181 ++ tree1Word182 ++ tree1Word183 ++ List.replicate 0 0
theorem tree1Piece51_read : slice proofBytes 43591 128 = tree1Piece51 := by
  rw [← slice_slice proofBytes 43367 1024 224 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece52 : Bytes := tree1Word184 ++ tree1Word185 ++ tree1Word186 ++ tree1Word187 ++ List.replicate 0 0
theorem tree1Piece52_read : slice proofBytes 43719 128 = tree1Piece52 := by
  rw [← slice_slice proofBytes 43367 1024 352 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece53 : Bytes := tree1Word188 ++ tree1Word189 ++ tree1Word190 ++ tree1Word191 ++ List.replicate 0 0
theorem tree1Piece53_read : slice proofBytes 43847 128 = tree1Piece53 := by
  rw [← slice_slice proofBytes 43367 1024 480 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece54 : Bytes := tree1Word192 ++ tree1Word193 ++ tree1Word194 ++ tree1Word195 ++ List.replicate 0 0
theorem tree1Piece54_read : slice proofBytes 43975 128 = tree1Piece54 := by
  rw [← slice_slice proofBytes 43367 1024 608 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece55 : Bytes := tree1Word196 ++ tree1Word197 ++ tree1Word198 ++ tree1Word199 ++ List.replicate 0 0
theorem tree1Piece55_read : slice proofBytes 44103 128 = tree1Piece55 := by
  rw [← slice_slice proofBytes 43367 1024 736 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece56 : Bytes := tree1Word200 ++ tree1Word201 ++ tree1Word202 ++ tree1Word203 ++ List.replicate 0 0
theorem tree1Piece56_read : slice proofBytes 44231 128 = tree1Piece56 := by
  rw [← slice_slice proofBytes 43367 1024 864 128 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece57 : Bytes := tree1Word204 ++ List.replicate 0 0
theorem tree1Piece57_read : slice proofBytes 44359 32 = tree1Piece57 := by
  rw [← slice_slice proofBytes 43367 1024 992 32 (by omega), segmentRead066]
  simp only [slice, segment066, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece58 : Bytes := tree1Word205 ++ tree1Word206 ++ tree1Word207 ++ List.replicate 0 0
theorem tree1Piece58_read : slice proofBytes 44391 96 = tree1Piece58 := by
  rw [← slice_slice proofBytes 44391 1024 0 96 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece59 : Bytes := tree1Word208 ++ tree1Word209 ++ tree1Word210 ++ tree1Word211 ++ List.replicate 0 0
theorem tree1Piece59_read : slice proofBytes 44487 128 = tree1Piece59 := by
  rw [← slice_slice proofBytes 44391 1024 96 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece60 : Bytes := tree1Word212 ++ tree1Word213 ++ tree1Word214 ++ tree1Word215 ++ List.replicate 0 0
theorem tree1Piece60_read : slice proofBytes 44615 128 = tree1Piece60 := by
  rw [← slice_slice proofBytes 44391 1024 224 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece61 : Bytes := tree1Word216 ++ tree1Word217 ++ tree1Word218 ++ tree1Word219 ++ List.replicate 0 0
theorem tree1Piece61_read : slice proofBytes 44743 128 = tree1Piece61 := by
  rw [← slice_slice proofBytes 44391 1024 352 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece62 : Bytes := tree1Word220 ++ tree1Word221 ++ tree1Word222 ++ tree1Word223 ++ List.replicate 0 0
theorem tree1Piece62_read : slice proofBytes 44871 128 = tree1Piece62 := by
  rw [← slice_slice proofBytes 44391 1024 480 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece63 : Bytes := tree1Word224 ++ tree1Word225 ++ tree1Word226 ++ tree1Word227 ++ List.replicate 0 0
theorem tree1Piece63_read : slice proofBytes 44999 128 = tree1Piece63 := by
  rw [← slice_slice proofBytes 44391 1024 608 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece64 : Bytes := tree1Word228 ++ tree1Word229 ++ tree1Word230 ++ tree1Word231 ++ List.replicate 0 0
theorem tree1Piece64_read : slice proofBytes 45127 128 = tree1Piece64 := by
  rw [← slice_slice proofBytes 44391 1024 736 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece65 : Bytes := tree1Word232 ++ tree1Word233 ++ tree1Word234 ++ tree1Word235 ++ List.replicate 0 0
theorem tree1Piece65_read : slice proofBytes 45255 128 = tree1Piece65 := by
  rw [← slice_slice proofBytes 44391 1024 864 128 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece66 : Bytes := tree1Word236 ++ List.replicate 0 0
theorem tree1Piece66_read : slice proofBytes 45383 32 = tree1Piece66 := by
  rw [← slice_slice proofBytes 44391 1024 992 32 (by omega), segmentRead067]
  simp only [slice, segment067, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece67 : Bytes := tree1Word237 ++ tree1Word238 ++ tree1Word239 ++ List.replicate 0 0
theorem tree1Piece67_read : slice proofBytes 45415 96 = tree1Piece67 := by
  rw [← slice_slice proofBytes 45415 1024 0 96 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece68 : Bytes := tree1Word240 ++ tree1Word241 ++ tree1Word242 ++ tree1Word243 ++ List.replicate 0 0
theorem tree1Piece68_read : slice proofBytes 45511 128 = tree1Piece68 := by
  rw [← slice_slice proofBytes 45415 1024 96 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece69 : Bytes := tree1Word244 ++ tree1Word245 ++ tree1Word246 ++ tree1Word247 ++ List.replicate 0 0
theorem tree1Piece69_read : slice proofBytes 45639 128 = tree1Piece69 := by
  rw [← slice_slice proofBytes 45415 1024 224 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece70 : Bytes := tree1Word248 ++ tree1Word249 ++ tree1Word250 ++ tree1Word251 ++ List.replicate 0 0
theorem tree1Piece70_read : slice proofBytes 45767 128 = tree1Piece70 := by
  rw [← slice_slice proofBytes 45415 1024 352 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece71 : Bytes := tree1Word252 ++ tree1Word253 ++ tree1Word254 ++ tree1Word255 ++ List.replicate 0 0
theorem tree1Piece71_read : slice proofBytes 45895 128 = tree1Piece71 := by
  rw [← slice_slice proofBytes 45415 1024 480 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece72 : Bytes := tree1Word256 ++ tree1Word257 ++ tree1Word258 ++ tree1Word259 ++ List.replicate 0 0
theorem tree1Piece72_read : slice proofBytes 46023 128 = tree1Piece72 := by
  rw [← slice_slice proofBytes 45415 1024 608 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece73 : Bytes := tree1Word260 ++ tree1Word261 ++ tree1Word262 ++ tree1Word263 ++ List.replicate 0 0
theorem tree1Piece73_read : slice proofBytes 46151 128 = tree1Piece73 := by
  rw [← slice_slice proofBytes 45415 1024 736 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece74 : Bytes := tree1Word264 ++ tree1Word265 ++ tree1Word266 ++ tree1Word267 ++ List.replicate 0 0
theorem tree1Piece74_read : slice proofBytes 46279 128 = tree1Piece74 := by
  rw [← slice_slice proofBytes 45415 1024 864 128 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece75 : Bytes := tree1Word268 ++ List.replicate 0 0
theorem tree1Piece75_read : slice proofBytes 46407 32 = tree1Piece75 := by
  rw [← slice_slice proofBytes 45415 1024 992 32 (by omega), segmentRead068]
  simp only [slice, segment068, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece76 : Bytes := tree1Word269 ++ tree1Word270 ++ tree1Word271 ++ List.replicate 0 0
theorem tree1Piece76_read : slice proofBytes 46439 96 = tree1Piece76 := by
  rw [← slice_slice proofBytes 46439 1024 0 96 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece77 : Bytes := tree1Word272 ++ tree1Word273 ++ tree1Word274 ++ tree1Word275 ++ List.replicate 0 0
theorem tree1Piece77_read : slice proofBytes 46535 128 = tree1Piece77 := by
  rw [← slice_slice proofBytes 46439 1024 96 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece78 : Bytes := tree1Word276 ++ tree1Word277 ++ tree1Word278 ++ tree1Word279 ++ List.replicate 0 0
theorem tree1Piece78_read : slice proofBytes 46663 128 = tree1Piece78 := by
  rw [← slice_slice proofBytes 46439 1024 224 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece79 : Bytes := tree1Word280 ++ tree1Word281 ++ tree1Word282 ++ tree1Word283 ++ List.replicate 0 0
theorem tree1Piece79_read : slice proofBytes 46791 128 = tree1Piece79 := by
  rw [← slice_slice proofBytes 46439 1024 352 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece80 : Bytes := tree1Word284 ++ tree1Word285 ++ List.replicate 64 0
theorem tree1Piece80_read : slice proofBytes 46919 128 = tree1Piece80 := by
  rw [← slice_slice proofBytes 46439 1024 480 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece81 : Bytes := List.replicate 128 0
theorem tree1Piece81_read : slice proofBytes 47047 128 = tree1Piece81 := by
  rw [← slice_slice proofBytes 46439 1024 608 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree1Piece82 : Bytes := List.replicate 128 0
theorem tree1Piece82_read : slice proofBytes 47175 128 = tree1Piece82 := by
  rw [← slice_slice proofBytes 46439 1024 736 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
attribute [local irreducible] tree1Word000 tree1Word001 tree1Word002 tree1Word003 tree1Word004 tree1Word005 tree1Word006 tree1Word007 tree1Word008 tree1Word009 tree1Word010 tree1Word011 tree1Word012 tree1Word013 tree1Word014 tree1Word015 tree1Word016 tree1Word017 tree1Word018 tree1Word019 tree1Word020 tree1Word021 tree1Word022 tree1Word023 tree1Word024 tree1Word025 tree1Word026 tree1Word027 tree1Word028 tree1Word029 tree1Word030 tree1Word031 tree1Word032 tree1Word033 tree1Word034 tree1Word035 tree1Word036 tree1Word037 tree1Word038 tree1Word039 tree1Word040 tree1Word041 tree1Word042 tree1Word043 tree1Word044 tree1Word045 tree1Word046 tree1Word047 tree1Word048 tree1Word049 tree1Word050 tree1Word051 tree1Word052 tree1Word053 tree1Word054 tree1Word055 tree1Word056 tree1Word057 tree1Word058 tree1Word059 tree1Word060 tree1Word061 tree1Word062 tree1Word063 tree1Word064 tree1Word065 tree1Word066 tree1Word067 tree1Word068 tree1Word069 tree1Word070 tree1Word071 tree1Word072 tree1Word073 tree1Word074 tree1Word075 tree1Word076 tree1Word077 tree1Word078 tree1Word079 tree1Word080 tree1Word081 tree1Word082 tree1Word083 tree1Word084 tree1Word085 tree1Word086 tree1Word087 tree1Word088 tree1Word089 tree1Word090 tree1Word091 tree1Word092 tree1Word093 tree1Word094 tree1Word095 tree1Word096 tree1Word097 tree1Word098 tree1Word099 tree1Word100 tree1Word101 tree1Word102 tree1Word103 tree1Word104 tree1Word105 tree1Word106 tree1Word107 tree1Word108 tree1Word109 tree1Word110 tree1Word111 tree1Word112 tree1Word113 tree1Word114 tree1Word115 tree1Word116 tree1Word117 tree1Word118 tree1Word119 tree1Word120 tree1Word121 tree1Word122 tree1Word123 tree1Word124 tree1Word125 tree1Word126 tree1Word127 tree1Word128 tree1Word129 tree1Word130 tree1Word131 tree1Word132 tree1Word133 tree1Word134 tree1Word135 tree1Word136 tree1Word137 tree1Word138 tree1Word139 tree1Word140 tree1Word141 tree1Word142 tree1Word143 tree1Word144 tree1Word145 tree1Word146 tree1Word147 tree1Word148 tree1Word149 tree1Word150 tree1Word151 tree1Word152 tree1Word153 tree1Word154 tree1Word155 tree1Word156 tree1Word157 tree1Word158 tree1Word159 tree1Word160 tree1Word161 tree1Word162 tree1Word163 tree1Word164 tree1Word165 tree1Word166 tree1Word167 tree1Word168 tree1Word169 tree1Word170 tree1Word171 tree1Word172 tree1Word173 tree1Word174 tree1Word175 tree1Word176 tree1Word177 tree1Word178 tree1Word179 tree1Word180 tree1Word181 tree1Word182 tree1Word183 tree1Word184 tree1Word185 tree1Word186 tree1Word187 tree1Word188 tree1Word189 tree1Word190 tree1Word191 tree1Word192 tree1Word193 tree1Word194 tree1Word195 tree1Word196 tree1Word197 tree1Word198 tree1Word199 tree1Word200 tree1Word201 tree1Word202 tree1Word203 tree1Word204 tree1Word205 tree1Word206 tree1Word207 tree1Word208 tree1Word209 tree1Word210 tree1Word211 tree1Word212 tree1Word213 tree1Word214 tree1Word215 tree1Word216 tree1Word217 tree1Word218 tree1Word219 tree1Word220 tree1Word221 tree1Word222 tree1Word223 tree1Word224 tree1Word225 tree1Word226 tree1Word227 tree1Word228 tree1Word229 tree1Word230 tree1Word231 tree1Word232 tree1Word233 tree1Word234 tree1Word235 tree1Word236 tree1Word237 tree1Word238 tree1Word239 tree1Word240 tree1Word241 tree1Word242 tree1Word243 tree1Word244 tree1Word245 tree1Word246 tree1Word247 tree1Word248 tree1Word249 tree1Word250 tree1Word251 tree1Word252 tree1Word253 tree1Word254 tree1Word255 tree1Word256 tree1Word257 tree1Word258 tree1Word259 tree1Word260 tree1Word261 tree1Word262 tree1Word263 tree1Word264 tree1Word265 tree1Word266 tree1Word267 tree1Word268 tree1Word269 tree1Word270 tree1Word271 tree1Word272 tree1Word273 tree1Word274 tree1Word275 tree1Word276 tree1Word277 tree1Word278 tree1Word279 tree1Word280 tree1Word281 tree1Word282 tree1Word283 tree1Word284 tree1Word285 tree1Piece0 tree1Piece1 tree1Piece2 tree1Piece3 tree1Piece4 tree1Piece5 tree1Piece6 tree1Piece7 tree1Piece8 tree1Piece9 tree1Piece10 tree1Piece11 tree1Piece12 tree1Piece13 tree1Piece14 tree1Piece15 tree1Piece16 tree1Piece17 tree1Piece18 tree1Piece19 tree1Piece20 tree1Piece21 tree1Piece22 tree1Piece23 tree1Piece24 tree1Piece25 tree1Piece26 tree1Piece27 tree1Piece28 tree1Piece29 tree1Piece30 tree1Piece31 tree1Piece32 tree1Piece33 tree1Piece34 tree1Piece35 tree1Piece36 tree1Piece37 tree1Piece38 tree1Piece39 tree1Piece40 tree1Piece41 tree1Piece42 tree1Piece43 tree1Piece44 tree1Piece45 tree1Piece46 tree1Piece47 tree1Piece48 tree1Piece49 tree1Piece50 tree1Piece51 tree1Piece52 tree1Piece53 tree1Piece54 tree1Piece55 tree1Piece56 tree1Piece57 tree1Piece58 tree1Piece59 tree1Piece60 tree1Piece61 tree1Piece62 tree1Piece63 tree1Piece64 tree1Piece65 tree1Piece66 tree1Piece67 tree1Piece68 tree1Piece69 tree1Piece70 tree1Piece71 tree1Piece72 tree1Piece73 tree1Piece74 tree1Piece75 tree1Piece76 tree1Piece77 tree1Piece78 tree1Piece79 tree1Piece80 tree1Piece81 tree1Piece82
def tree1Padded000 : Bytes := tree1Tail000 ++ List.replicate 320 0
def tree1Padded004 : Bytes := tree1Tail004 ++ List.replicate 320 0
def tree1Padded008 : Bytes := tree1Tail008 ++ List.replicate 320 0
def tree1Padded012 : Bytes := tree1Tail012 ++ List.replicate 320 0
def tree1Padded013 : Bytes := tree1Tail013 ++ List.replicate 320 0
def tree1Padded016 : Bytes := tree1Tail016 ++ List.replicate 320 0
def tree1Padded020 : Bytes := tree1Tail020 ++ List.replicate 320 0
def tree1Padded024 : Bytes := tree1Tail024 ++ List.replicate 320 0
def tree1Padded028 : Bytes := tree1Tail028 ++ List.replicate 320 0
def tree1Padded032 : Bytes := tree1Tail032 ++ List.replicate 320 0
def tree1Padded036 : Bytes := tree1Tail036 ++ List.replicate 320 0
def tree1Padded040 : Bytes := tree1Tail040 ++ List.replicate 320 0
def tree1Padded044 : Bytes := tree1Tail044 ++ List.replicate 320 0
def tree1Padded045 : Bytes := tree1Tail045 ++ List.replicate 320 0
def tree1Padded048 : Bytes := tree1Tail048 ++ List.replicate 320 0
def tree1Padded052 : Bytes := tree1Tail052 ++ List.replicate 320 0
def tree1Padded056 : Bytes := tree1Tail056 ++ List.replicate 320 0
def tree1Padded060 : Bytes := tree1Tail060 ++ List.replicate 320 0
def tree1Padded064 : Bytes := tree1Tail064 ++ List.replicate 320 0
def tree1Padded068 : Bytes := tree1Tail068 ++ List.replicate 320 0
def tree1Padded072 : Bytes := tree1Tail072 ++ List.replicate 320 0
def tree1Padded076 : Bytes := tree1Tail076 ++ List.replicate 320 0
def tree1Padded077 : Bytes := tree1Tail077 ++ List.replicate 320 0
def tree1Padded080 : Bytes := tree1Tail080 ++ List.replicate 320 0
def tree1Padded084 : Bytes := tree1Tail084 ++ List.replicate 320 0
def tree1Padded088 : Bytes := tree1Tail088 ++ List.replicate 320 0
def tree1Padded092 : Bytes := tree1Tail092 ++ List.replicate 320 0
def tree1Padded096 : Bytes := tree1Tail096 ++ List.replicate 320 0
def tree1Padded100 : Bytes := tree1Tail100 ++ List.replicate 320 0
def tree1Padded104 : Bytes := tree1Tail104 ++ List.replicate 320 0
def tree1Padded108 : Bytes := tree1Tail108 ++ List.replicate 320 0
def tree1Padded109 : Bytes := tree1Tail109 ++ List.replicate 320 0
def tree1Padded112 : Bytes := tree1Tail112 ++ List.replicate 320 0
def tree1Padded116 : Bytes := tree1Tail116 ++ List.replicate 320 0
def tree1Padded120 : Bytes := tree1Tail120 ++ List.replicate 320 0
def tree1Padded124 : Bytes := tree1Tail124 ++ List.replicate 320 0
def tree1Padded128 : Bytes := tree1Tail128 ++ List.replicate 320 0
def tree1Padded132 : Bytes := tree1Tail132 ++ List.replicate 320 0
def tree1Padded136 : Bytes := tree1Tail136 ++ List.replicate 320 0
def tree1Padded140 : Bytes := tree1Tail140 ++ List.replicate 320 0
def tree1Padded141 : Bytes := tree1Tail141 ++ List.replicate 320 0
def tree1Padded144 : Bytes := tree1Tail144 ++ List.replicate 320 0
def tree1Padded148 : Bytes := tree1Tail148 ++ List.replicate 320 0
def tree1Padded152 : Bytes := tree1Tail152 ++ List.replicate 320 0
def tree1Padded156 : Bytes := tree1Tail156 ++ List.replicate 320 0
def tree1Padded160 : Bytes := tree1Tail160 ++ List.replicate 320 0
def tree1Padded164 : Bytes := tree1Tail164 ++ List.replicate 320 0
def tree1Padded168 : Bytes := tree1Tail168 ++ List.replicate 320 0
def tree1Padded172 : Bytes := tree1Tail172 ++ List.replicate 320 0
def tree1Padded173 : Bytes := tree1Tail173 ++ List.replicate 320 0
def tree1Padded176 : Bytes := tree1Tail176 ++ List.replicate 320 0
def tree1Padded180 : Bytes := tree1Tail180 ++ List.replicate 320 0
def tree1Padded184 : Bytes := tree1Tail184 ++ List.replicate 320 0
def tree1Padded188 : Bytes := tree1Tail188 ++ List.replicate 320 0
def tree1Padded192 : Bytes := tree1Tail192 ++ List.replicate 320 0
def tree1Padded196 : Bytes := tree1Tail196 ++ List.replicate 320 0
def tree1Padded200 : Bytes := tree1Tail200 ++ List.replicate 320 0
def tree1Padded204 : Bytes := tree1Tail204 ++ List.replicate 320 0
def tree1Padded205 : Bytes := tree1Tail205 ++ List.replicate 320 0
def tree1Padded208 : Bytes := tree1Tail208 ++ List.replicate 320 0
def tree1Padded212 : Bytes := tree1Tail212 ++ List.replicate 320 0
def tree1Padded216 : Bytes := tree1Tail216 ++ List.replicate 320 0
def tree1Padded220 : Bytes := tree1Tail220 ++ List.replicate 320 0
def tree1Padded224 : Bytes := tree1Tail224 ++ List.replicate 320 0
def tree1Padded228 : Bytes := tree1Tail228 ++ List.replicate 320 0
def tree1Padded232 : Bytes := tree1Tail232 ++ List.replicate 320 0
def tree1Padded236 : Bytes := tree1Tail236 ++ List.replicate 320 0
def tree1Padded237 : Bytes := tree1Tail237 ++ List.replicate 320 0
def tree1Padded240 : Bytes := tree1Tail240 ++ List.replicate 320 0
def tree1Padded244 : Bytes := tree1Tail244 ++ List.replicate 320 0
def tree1Padded248 : Bytes := tree1Tail248 ++ List.replicate 320 0
def tree1Padded252 : Bytes := tree1Tail252 ++ List.replicate 320 0
def tree1Padded256 : Bytes := tree1Tail256 ++ List.replicate 320 0
def tree1Padded260 : Bytes := tree1Tail260 ++ List.replicate 320 0
def tree1Padded264 : Bytes := tree1Tail264 ++ List.replicate 320 0
def tree1Padded268 : Bytes := tree1Tail268 ++ List.replicate 320 0
def tree1Padded269 : Bytes := tree1Tail269 ++ List.replicate 320 0
def tree1Padded272 : Bytes := tree1Tail272 ++ List.replicate 320 0
def tree1Padded276 : Bytes := tree1Tail276 ++ List.replicate 320 0
def tree1Padded280 : Bytes := tree1Tail280 ++ List.replicate 320 0
def tree1Padded284 : Bytes := tree1Tail284 ++ List.replicate 320 0
def tree1Padded288 : Bytes := List.replicate 256 0
def tree1Padded292 : Bytes := List.replicate 128 0
def tree1Padded296 : Bytes := List.replicate 0 0
theorem tree1PaddedStep0 : tree1Padded000 = tree1Piece0 ++ tree1Padded004 := by
  simp only [tree1Padded000, tree1Padded004, tree1Piece0, tree1Tail000, tree1Tail001, tree1Tail002, tree1Tail003, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep1 : tree1Padded004 = tree1Piece1 ++ tree1Padded008 := by
  simp only [tree1Padded004, tree1Padded008, tree1Piece1, tree1Tail004, tree1Tail005, tree1Tail006, tree1Tail007, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep2 : tree1Padded008 = tree1Piece2 ++ tree1Padded012 := by
  simp only [tree1Padded008, tree1Padded012, tree1Piece2, tree1Tail008, tree1Tail009, tree1Tail010, tree1Tail011, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep3 : tree1Padded012 = tree1Piece3 ++ tree1Padded013 := by
  simp only [tree1Padded012, tree1Padded013, tree1Piece3, tree1Tail012, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep4 : tree1Padded013 = tree1Piece4 ++ tree1Padded016 := by
  simp only [tree1Padded013, tree1Padded016, tree1Piece4, tree1Tail013, tree1Tail014, tree1Tail015, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep5 : tree1Padded016 = tree1Piece5 ++ tree1Padded020 := by
  simp only [tree1Padded016, tree1Padded020, tree1Piece5, tree1Tail016, tree1Tail017, tree1Tail018, tree1Tail019, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep6 : tree1Padded020 = tree1Piece6 ++ tree1Padded024 := by
  simp only [tree1Padded020, tree1Padded024, tree1Piece6, tree1Tail020, tree1Tail021, tree1Tail022, tree1Tail023, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep7 : tree1Padded024 = tree1Piece7 ++ tree1Padded028 := by
  simp only [tree1Padded024, tree1Padded028, tree1Piece7, tree1Tail024, tree1Tail025, tree1Tail026, tree1Tail027, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep8 : tree1Padded028 = tree1Piece8 ++ tree1Padded032 := by
  simp only [tree1Padded028, tree1Padded032, tree1Piece8, tree1Tail028, tree1Tail029, tree1Tail030, tree1Tail031, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep9 : tree1Padded032 = tree1Piece9 ++ tree1Padded036 := by
  simp only [tree1Padded032, tree1Padded036, tree1Piece9, tree1Tail032, tree1Tail033, tree1Tail034, tree1Tail035, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep10 : tree1Padded036 = tree1Piece10 ++ tree1Padded040 := by
  simp only [tree1Padded036, tree1Padded040, tree1Piece10, tree1Tail036, tree1Tail037, tree1Tail038, tree1Tail039, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep11 : tree1Padded040 = tree1Piece11 ++ tree1Padded044 := by
  simp only [tree1Padded040, tree1Padded044, tree1Piece11, tree1Tail040, tree1Tail041, tree1Tail042, tree1Tail043, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep12 : tree1Padded044 = tree1Piece12 ++ tree1Padded045 := by
  simp only [tree1Padded044, tree1Padded045, tree1Piece12, tree1Tail044, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep13 : tree1Padded045 = tree1Piece13 ++ tree1Padded048 := by
  simp only [tree1Padded045, tree1Padded048, tree1Piece13, tree1Tail045, tree1Tail046, tree1Tail047, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep14 : tree1Padded048 = tree1Piece14 ++ tree1Padded052 := by
  simp only [tree1Padded048, tree1Padded052, tree1Piece14, tree1Tail048, tree1Tail049, tree1Tail050, tree1Tail051, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep15 : tree1Padded052 = tree1Piece15 ++ tree1Padded056 := by
  simp only [tree1Padded052, tree1Padded056, tree1Piece15, tree1Tail052, tree1Tail053, tree1Tail054, tree1Tail055, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep16 : tree1Padded056 = tree1Piece16 ++ tree1Padded060 := by
  simp only [tree1Padded056, tree1Padded060, tree1Piece16, tree1Tail056, tree1Tail057, tree1Tail058, tree1Tail059, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep17 : tree1Padded060 = tree1Piece17 ++ tree1Padded064 := by
  simp only [tree1Padded060, tree1Padded064, tree1Piece17, tree1Tail060, tree1Tail061, tree1Tail062, tree1Tail063, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep18 : tree1Padded064 = tree1Piece18 ++ tree1Padded068 := by
  simp only [tree1Padded064, tree1Padded068, tree1Piece18, tree1Tail064, tree1Tail065, tree1Tail066, tree1Tail067, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep19 : tree1Padded068 = tree1Piece19 ++ tree1Padded072 := by
  simp only [tree1Padded068, tree1Padded072, tree1Piece19, tree1Tail068, tree1Tail069, tree1Tail070, tree1Tail071, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep20 : tree1Padded072 = tree1Piece20 ++ tree1Padded076 := by
  simp only [tree1Padded072, tree1Padded076, tree1Piece20, tree1Tail072, tree1Tail073, tree1Tail074, tree1Tail075, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep21 : tree1Padded076 = tree1Piece21 ++ tree1Padded077 := by
  simp only [tree1Padded076, tree1Padded077, tree1Piece21, tree1Tail076, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep22 : tree1Padded077 = tree1Piece22 ++ tree1Padded080 := by
  simp only [tree1Padded077, tree1Padded080, tree1Piece22, tree1Tail077, tree1Tail078, tree1Tail079, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep23 : tree1Padded080 = tree1Piece23 ++ tree1Padded084 := by
  simp only [tree1Padded080, tree1Padded084, tree1Piece23, tree1Tail080, tree1Tail081, tree1Tail082, tree1Tail083, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep24 : tree1Padded084 = tree1Piece24 ++ tree1Padded088 := by
  simp only [tree1Padded084, tree1Padded088, tree1Piece24, tree1Tail084, tree1Tail085, tree1Tail086, tree1Tail087, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep25 : tree1Padded088 = tree1Piece25 ++ tree1Padded092 := by
  simp only [tree1Padded088, tree1Padded092, tree1Piece25, tree1Tail088, tree1Tail089, tree1Tail090, tree1Tail091, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep26 : tree1Padded092 = tree1Piece26 ++ tree1Padded096 := by
  simp only [tree1Padded092, tree1Padded096, tree1Piece26, tree1Tail092, tree1Tail093, tree1Tail094, tree1Tail095, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep27 : tree1Padded096 = tree1Piece27 ++ tree1Padded100 := by
  simp only [tree1Padded096, tree1Padded100, tree1Piece27, tree1Tail096, tree1Tail097, tree1Tail098, tree1Tail099, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep28 : tree1Padded100 = tree1Piece28 ++ tree1Padded104 := by
  simp only [tree1Padded100, tree1Padded104, tree1Piece28, tree1Tail100, tree1Tail101, tree1Tail102, tree1Tail103, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep29 : tree1Padded104 = tree1Piece29 ++ tree1Padded108 := by
  simp only [tree1Padded104, tree1Padded108, tree1Piece29, tree1Tail104, tree1Tail105, tree1Tail106, tree1Tail107, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep30 : tree1Padded108 = tree1Piece30 ++ tree1Padded109 := by
  simp only [tree1Padded108, tree1Padded109, tree1Piece30, tree1Tail108, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep31 : tree1Padded109 = tree1Piece31 ++ tree1Padded112 := by
  simp only [tree1Padded109, tree1Padded112, tree1Piece31, tree1Tail109, tree1Tail110, tree1Tail111, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep32 : tree1Padded112 = tree1Piece32 ++ tree1Padded116 := by
  simp only [tree1Padded112, tree1Padded116, tree1Piece32, tree1Tail112, tree1Tail113, tree1Tail114, tree1Tail115, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep33 : tree1Padded116 = tree1Piece33 ++ tree1Padded120 := by
  simp only [tree1Padded116, tree1Padded120, tree1Piece33, tree1Tail116, tree1Tail117, tree1Tail118, tree1Tail119, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep34 : tree1Padded120 = tree1Piece34 ++ tree1Padded124 := by
  simp only [tree1Padded120, tree1Padded124, tree1Piece34, tree1Tail120, tree1Tail121, tree1Tail122, tree1Tail123, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep35 : tree1Padded124 = tree1Piece35 ++ tree1Padded128 := by
  simp only [tree1Padded124, tree1Padded128, tree1Piece35, tree1Tail124, tree1Tail125, tree1Tail126, tree1Tail127, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep36 : tree1Padded128 = tree1Piece36 ++ tree1Padded132 := by
  simp only [tree1Padded128, tree1Padded132, tree1Piece36, tree1Tail128, tree1Tail129, tree1Tail130, tree1Tail131, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep37 : tree1Padded132 = tree1Piece37 ++ tree1Padded136 := by
  simp only [tree1Padded132, tree1Padded136, tree1Piece37, tree1Tail132, tree1Tail133, tree1Tail134, tree1Tail135, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep38 : tree1Padded136 = tree1Piece38 ++ tree1Padded140 := by
  simp only [tree1Padded136, tree1Padded140, tree1Piece38, tree1Tail136, tree1Tail137, tree1Tail138, tree1Tail139, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep39 : tree1Padded140 = tree1Piece39 ++ tree1Padded141 := by
  simp only [tree1Padded140, tree1Padded141, tree1Piece39, tree1Tail140, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep40 : tree1Padded141 = tree1Piece40 ++ tree1Padded144 := by
  simp only [tree1Padded141, tree1Padded144, tree1Piece40, tree1Tail141, tree1Tail142, tree1Tail143, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep41 : tree1Padded144 = tree1Piece41 ++ tree1Padded148 := by
  simp only [tree1Padded144, tree1Padded148, tree1Piece41, tree1Tail144, tree1Tail145, tree1Tail146, tree1Tail147, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep42 : tree1Padded148 = tree1Piece42 ++ tree1Padded152 := by
  simp only [tree1Padded148, tree1Padded152, tree1Piece42, tree1Tail148, tree1Tail149, tree1Tail150, tree1Tail151, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep43 : tree1Padded152 = tree1Piece43 ++ tree1Padded156 := by
  simp only [tree1Padded152, tree1Padded156, tree1Piece43, tree1Tail152, tree1Tail153, tree1Tail154, tree1Tail155, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep44 : tree1Padded156 = tree1Piece44 ++ tree1Padded160 := by
  simp only [tree1Padded156, tree1Padded160, tree1Piece44, tree1Tail156, tree1Tail157, tree1Tail158, tree1Tail159, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep45 : tree1Padded160 = tree1Piece45 ++ tree1Padded164 := by
  simp only [tree1Padded160, tree1Padded164, tree1Piece45, tree1Tail160, tree1Tail161, tree1Tail162, tree1Tail163, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep46 : tree1Padded164 = tree1Piece46 ++ tree1Padded168 := by
  simp only [tree1Padded164, tree1Padded168, tree1Piece46, tree1Tail164, tree1Tail165, tree1Tail166, tree1Tail167, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep47 : tree1Padded168 = tree1Piece47 ++ tree1Padded172 := by
  simp only [tree1Padded168, tree1Padded172, tree1Piece47, tree1Tail168, tree1Tail169, tree1Tail170, tree1Tail171, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep48 : tree1Padded172 = tree1Piece48 ++ tree1Padded173 := by
  simp only [tree1Padded172, tree1Padded173, tree1Piece48, tree1Tail172, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep49 : tree1Padded173 = tree1Piece49 ++ tree1Padded176 := by
  simp only [tree1Padded173, tree1Padded176, tree1Piece49, tree1Tail173, tree1Tail174, tree1Tail175, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep50 : tree1Padded176 = tree1Piece50 ++ tree1Padded180 := by
  simp only [tree1Padded176, tree1Padded180, tree1Piece50, tree1Tail176, tree1Tail177, tree1Tail178, tree1Tail179, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep51 : tree1Padded180 = tree1Piece51 ++ tree1Padded184 := by
  simp only [tree1Padded180, tree1Padded184, tree1Piece51, tree1Tail180, tree1Tail181, tree1Tail182, tree1Tail183, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep52 : tree1Padded184 = tree1Piece52 ++ tree1Padded188 := by
  simp only [tree1Padded184, tree1Padded188, tree1Piece52, tree1Tail184, tree1Tail185, tree1Tail186, tree1Tail187, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep53 : tree1Padded188 = tree1Piece53 ++ tree1Padded192 := by
  simp only [tree1Padded188, tree1Padded192, tree1Piece53, tree1Tail188, tree1Tail189, tree1Tail190, tree1Tail191, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep54 : tree1Padded192 = tree1Piece54 ++ tree1Padded196 := by
  simp only [tree1Padded192, tree1Padded196, tree1Piece54, tree1Tail192, tree1Tail193, tree1Tail194, tree1Tail195, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep55 : tree1Padded196 = tree1Piece55 ++ tree1Padded200 := by
  simp only [tree1Padded196, tree1Padded200, tree1Piece55, tree1Tail196, tree1Tail197, tree1Tail198, tree1Tail199, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep56 : tree1Padded200 = tree1Piece56 ++ tree1Padded204 := by
  simp only [tree1Padded200, tree1Padded204, tree1Piece56, tree1Tail200, tree1Tail201, tree1Tail202, tree1Tail203, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep57 : tree1Padded204 = tree1Piece57 ++ tree1Padded205 := by
  simp only [tree1Padded204, tree1Padded205, tree1Piece57, tree1Tail204, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep58 : tree1Padded205 = tree1Piece58 ++ tree1Padded208 := by
  simp only [tree1Padded205, tree1Padded208, tree1Piece58, tree1Tail205, tree1Tail206, tree1Tail207, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep59 : tree1Padded208 = tree1Piece59 ++ tree1Padded212 := by
  simp only [tree1Padded208, tree1Padded212, tree1Piece59, tree1Tail208, tree1Tail209, tree1Tail210, tree1Tail211, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep60 : tree1Padded212 = tree1Piece60 ++ tree1Padded216 := by
  simp only [tree1Padded212, tree1Padded216, tree1Piece60, tree1Tail212, tree1Tail213, tree1Tail214, tree1Tail215, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep61 : tree1Padded216 = tree1Piece61 ++ tree1Padded220 := by
  simp only [tree1Padded216, tree1Padded220, tree1Piece61, tree1Tail216, tree1Tail217, tree1Tail218, tree1Tail219, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep62 : tree1Padded220 = tree1Piece62 ++ tree1Padded224 := by
  simp only [tree1Padded220, tree1Padded224, tree1Piece62, tree1Tail220, tree1Tail221, tree1Tail222, tree1Tail223, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep63 : tree1Padded224 = tree1Piece63 ++ tree1Padded228 := by
  simp only [tree1Padded224, tree1Padded228, tree1Piece63, tree1Tail224, tree1Tail225, tree1Tail226, tree1Tail227, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep64 : tree1Padded228 = tree1Piece64 ++ tree1Padded232 := by
  simp only [tree1Padded228, tree1Padded232, tree1Piece64, tree1Tail228, tree1Tail229, tree1Tail230, tree1Tail231, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep65 : tree1Padded232 = tree1Piece65 ++ tree1Padded236 := by
  simp only [tree1Padded232, tree1Padded236, tree1Piece65, tree1Tail232, tree1Tail233, tree1Tail234, tree1Tail235, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep66 : tree1Padded236 = tree1Piece66 ++ tree1Padded237 := by
  simp only [tree1Padded236, tree1Padded237, tree1Piece66, tree1Tail236, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep67 : tree1Padded237 = tree1Piece67 ++ tree1Padded240 := by
  simp only [tree1Padded237, tree1Padded240, tree1Piece67, tree1Tail237, tree1Tail238, tree1Tail239, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep68 : tree1Padded240 = tree1Piece68 ++ tree1Padded244 := by
  simp only [tree1Padded240, tree1Padded244, tree1Piece68, tree1Tail240, tree1Tail241, tree1Tail242, tree1Tail243, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep69 : tree1Padded244 = tree1Piece69 ++ tree1Padded248 := by
  simp only [tree1Padded244, tree1Padded248, tree1Piece69, tree1Tail244, tree1Tail245, tree1Tail246, tree1Tail247, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep70 : tree1Padded248 = tree1Piece70 ++ tree1Padded252 := by
  simp only [tree1Padded248, tree1Padded252, tree1Piece70, tree1Tail248, tree1Tail249, tree1Tail250, tree1Tail251, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep71 : tree1Padded252 = tree1Piece71 ++ tree1Padded256 := by
  simp only [tree1Padded252, tree1Padded256, tree1Piece71, tree1Tail252, tree1Tail253, tree1Tail254, tree1Tail255, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep72 : tree1Padded256 = tree1Piece72 ++ tree1Padded260 := by
  simp only [tree1Padded256, tree1Padded260, tree1Piece72, tree1Tail256, tree1Tail257, tree1Tail258, tree1Tail259, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep73 : tree1Padded260 = tree1Piece73 ++ tree1Padded264 := by
  simp only [tree1Padded260, tree1Padded264, tree1Piece73, tree1Tail260, tree1Tail261, tree1Tail262, tree1Tail263, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep74 : tree1Padded264 = tree1Piece74 ++ tree1Padded268 := by
  simp only [tree1Padded264, tree1Padded268, tree1Piece74, tree1Tail264, tree1Tail265, tree1Tail266, tree1Tail267, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep75 : tree1Padded268 = tree1Piece75 ++ tree1Padded269 := by
  simp only [tree1Padded268, tree1Padded269, tree1Piece75, tree1Tail268, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep76 : tree1Padded269 = tree1Piece76 ++ tree1Padded272 := by
  simp only [tree1Padded269, tree1Padded272, tree1Piece76, tree1Tail269, tree1Tail270, tree1Tail271, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep77 : tree1Padded272 = tree1Piece77 ++ tree1Padded276 := by
  simp only [tree1Padded272, tree1Padded276, tree1Piece77, tree1Tail272, tree1Tail273, tree1Tail274, tree1Tail275, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep78 : tree1Padded276 = tree1Piece78 ++ tree1Padded280 := by
  simp only [tree1Padded276, tree1Padded280, tree1Piece78, tree1Tail276, tree1Tail277, tree1Tail278, tree1Tail279, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep79 : tree1Padded280 = tree1Piece79 ++ tree1Padded284 := by
  simp only [tree1Padded280, tree1Padded284, tree1Piece79, tree1Tail280, tree1Tail281, tree1Tail282, tree1Tail283, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep80 : tree1Padded284 = tree1Piece80 ++ tree1Padded288 := by
  simp only [tree1Padded284, tree1Padded288, tree1Piece80, tree1Tail284, tree1Tail285, tree1Tail286, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep81 : tree1Padded288 = tree1Piece81 ++ tree1Padded292 := by
  simp only [tree1Padded288, tree1Padded292, tree1Piece81, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1PaddedStep82 : tree1Padded292 = tree1Piece82 ++ tree1Padded296 := by
  simp only [tree1Padded292, tree1Padded296, tree1Piece82, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree1Padded_chain : tree1Padded000 = tree1Piece0 ++ tree1Piece1 ++ tree1Piece2 ++ tree1Piece3 ++ tree1Piece4 ++ tree1Piece5 ++ tree1Piece6 ++ tree1Piece7 ++ tree1Piece8 ++ tree1Piece9 ++ tree1Piece10 ++ tree1Piece11 ++ tree1Piece12 ++ tree1Piece13 ++ tree1Piece14 ++ tree1Piece15 ++ tree1Piece16 ++ tree1Piece17 ++ tree1Piece18 ++ tree1Piece19 ++ tree1Piece20 ++ tree1Piece21 ++ tree1Piece22 ++ tree1Piece23 ++ tree1Piece24 ++ tree1Piece25 ++ tree1Piece26 ++ tree1Piece27 ++ tree1Piece28 ++ tree1Piece29 ++ tree1Piece30 ++ tree1Piece31 ++ tree1Piece32 ++ tree1Piece33 ++ tree1Piece34 ++ tree1Piece35 ++ tree1Piece36 ++ tree1Piece37 ++ tree1Piece38 ++ tree1Piece39 ++ tree1Piece40 ++ tree1Piece41 ++ tree1Piece42 ++ tree1Piece43 ++ tree1Piece44 ++ tree1Piece45 ++ tree1Piece46 ++ tree1Piece47 ++ tree1Piece48 ++ tree1Piece49 ++ tree1Piece50 ++ tree1Piece51 ++ tree1Piece52 ++ tree1Piece53 ++ tree1Piece54 ++ tree1Piece55 ++ tree1Piece56 ++ tree1Piece57 ++ tree1Piece58 ++ tree1Piece59 ++ tree1Piece60 ++ tree1Piece61 ++ tree1Piece62 ++ tree1Piece63 ++ tree1Piece64 ++ tree1Piece65 ++ tree1Piece66 ++ tree1Piece67 ++ tree1Piece68 ++ tree1Piece69 ++ tree1Piece70 ++ tree1Piece71 ++ tree1Piece72 ++ tree1Piece73 ++ tree1Piece74 ++ tree1Piece75 ++ tree1Piece76 ++ tree1Piece77 ++ tree1Piece78 ++ tree1Piece79 ++ tree1Piece80 ++ tree1Piece81 ++ tree1Piece82 ++ [] := by
  rw [tree1PaddedStep0, tree1PaddedStep1, tree1PaddedStep2, tree1PaddedStep3, tree1PaddedStep4, tree1PaddedStep5, tree1PaddedStep6, tree1PaddedStep7, tree1PaddedStep8, tree1PaddedStep9, tree1PaddedStep10, tree1PaddedStep11, tree1PaddedStep12, tree1PaddedStep13, tree1PaddedStep14, tree1PaddedStep15, tree1PaddedStep16, tree1PaddedStep17, tree1PaddedStep18, tree1PaddedStep19, tree1PaddedStep20, tree1PaddedStep21, tree1PaddedStep22, tree1PaddedStep23, tree1PaddedStep24, tree1PaddedStep25, tree1PaddedStep26, tree1PaddedStep27, tree1PaddedStep28, tree1PaddedStep29, tree1PaddedStep30, tree1PaddedStep31, tree1PaddedStep32, tree1PaddedStep33, tree1PaddedStep34, tree1PaddedStep35, tree1PaddedStep36, tree1PaddedStep37, tree1PaddedStep38, tree1PaddedStep39, tree1PaddedStep40, tree1PaddedStep41, tree1PaddedStep42, tree1PaddedStep43, tree1PaddedStep44, tree1PaddedStep45, tree1PaddedStep46, tree1PaddedStep47, tree1PaddedStep48, tree1PaddedStep49, tree1PaddedStep50, tree1PaddedStep51, tree1PaddedStep52, tree1PaddedStep53, tree1PaddedStep54, tree1PaddedStep55, tree1PaddedStep56, tree1PaddedStep57, tree1PaddedStep58, tree1PaddedStep59, tree1PaddedStep60, tree1PaddedStep61, tree1PaddedStep62, tree1PaddedStep63, tree1PaddedStep64, tree1PaddedStep65, tree1PaddedStep66, tree1PaddedStep67, tree1PaddedStep68, tree1PaddedStep69, tree1PaddedStep70, tree1PaddedStep71, tree1PaddedStep72, tree1PaddedStep73, tree1PaddedStep74, tree1PaddedStep75, tree1PaddedStep76, tree1PaddedStep77, tree1PaddedStep78, tree1PaddedStep79, tree1PaddedStep80, tree1PaddedStep81, tree1PaddedStep82]
  all_goals simp only [tree1Padded296, List.replicate_zero, List.append_assoc, List.append_nil]
theorem tree1Slot_read : slice proofBytes 37831 9472 = tree1Tail000 ++ List.replicate 320 0 := by
  rw [slice_join proofBytes 37831 128 9344]
  rw [slice_join proofBytes 37959 128 9216]
  rw [slice_join proofBytes 38087 128 9088]
  rw [slice_join proofBytes 38215 32 9056]
  rw [slice_join proofBytes 38247 96 8960]
  rw [slice_join proofBytes 38343 128 8832]
  rw [slice_join proofBytes 38471 128 8704]
  rw [slice_join proofBytes 38599 128 8576]
  rw [slice_join proofBytes 38727 128 8448]
  rw [slice_join proofBytes 38855 128 8320]
  rw [slice_join proofBytes 38983 128 8192]
  rw [slice_join proofBytes 39111 128 8064]
  rw [slice_join proofBytes 39239 32 8032]
  rw [slice_join proofBytes 39271 96 7936]
  rw [slice_join proofBytes 39367 128 7808]
  rw [slice_join proofBytes 39495 128 7680]
  rw [slice_join proofBytes 39623 128 7552]
  rw [slice_join proofBytes 39751 128 7424]
  rw [slice_join proofBytes 39879 128 7296]
  rw [slice_join proofBytes 40007 128 7168]
  rw [slice_join proofBytes 40135 128 7040]
  rw [slice_join proofBytes 40263 32 7008]
  rw [slice_join proofBytes 40295 96 6912]
  rw [slice_join proofBytes 40391 128 6784]
  rw [slice_join proofBytes 40519 128 6656]
  rw [slice_join proofBytes 40647 128 6528]
  rw [slice_join proofBytes 40775 128 6400]
  rw [slice_join proofBytes 40903 128 6272]
  rw [slice_join proofBytes 41031 128 6144]
  rw [slice_join proofBytes 41159 128 6016]
  rw [slice_join proofBytes 41287 32 5984]
  rw [slice_join proofBytes 41319 96 5888]
  rw [slice_join proofBytes 41415 128 5760]
  rw [slice_join proofBytes 41543 128 5632]
  rw [slice_join proofBytes 41671 128 5504]
  rw [slice_join proofBytes 41799 128 5376]
  rw [slice_join proofBytes 41927 128 5248]
  rw [slice_join proofBytes 42055 128 5120]
  rw [slice_join proofBytes 42183 128 4992]
  rw [slice_join proofBytes 42311 32 4960]
  rw [slice_join proofBytes 42343 96 4864]
  rw [slice_join proofBytes 42439 128 4736]
  rw [slice_join proofBytes 42567 128 4608]
  rw [slice_join proofBytes 42695 128 4480]
  rw [slice_join proofBytes 42823 128 4352]
  rw [slice_join proofBytes 42951 128 4224]
  rw [slice_join proofBytes 43079 128 4096]
  rw [slice_join proofBytes 43207 128 3968]
  rw [slice_join proofBytes 43335 32 3936]
  rw [slice_join proofBytes 43367 96 3840]
  rw [slice_join proofBytes 43463 128 3712]
  rw [slice_join proofBytes 43591 128 3584]
  rw [slice_join proofBytes 43719 128 3456]
  rw [slice_join proofBytes 43847 128 3328]
  rw [slice_join proofBytes 43975 128 3200]
  rw [slice_join proofBytes 44103 128 3072]
  rw [slice_join proofBytes 44231 128 2944]
  rw [slice_join proofBytes 44359 32 2912]
  rw [slice_join proofBytes 44391 96 2816]
  rw [slice_join proofBytes 44487 128 2688]
  rw [slice_join proofBytes 44615 128 2560]
  rw [slice_join proofBytes 44743 128 2432]
  rw [slice_join proofBytes 44871 128 2304]
  rw [slice_join proofBytes 44999 128 2176]
  rw [slice_join proofBytes 45127 128 2048]
  rw [slice_join proofBytes 45255 128 1920]
  rw [slice_join proofBytes 45383 32 1888]
  rw [slice_join proofBytes 45415 96 1792]
  rw [slice_join proofBytes 45511 128 1664]
  rw [slice_join proofBytes 45639 128 1536]
  rw [slice_join proofBytes 45767 128 1408]
  rw [slice_join proofBytes 45895 128 1280]
  rw [slice_join proofBytes 46023 128 1152]
  rw [slice_join proofBytes 46151 128 1024]
  rw [slice_join proofBytes 46279 128 896]
  rw [slice_join proofBytes 46407 32 864]
  rw [slice_join proofBytes 46439 96 768]
  rw [slice_join proofBytes 46535 128 640]
  rw [slice_join proofBytes 46663 128 512]
  rw [slice_join proofBytes 46791 128 384]
  rw [slice_join proofBytes 46919 128 256]
  rw [slice_join proofBytes 47047 128 128]
  rw [tree1Piece0_read, tree1Piece1_read, tree1Piece2_read, tree1Piece3_read, tree1Piece4_read, tree1Piece5_read, tree1Piece6_read, tree1Piece7_read, tree1Piece8_read, tree1Piece9_read, tree1Piece10_read, tree1Piece11_read, tree1Piece12_read, tree1Piece13_read, tree1Piece14_read, tree1Piece15_read, tree1Piece16_read, tree1Piece17_read, tree1Piece18_read, tree1Piece19_read, tree1Piece20_read, tree1Piece21_read, tree1Piece22_read, tree1Piece23_read, tree1Piece24_read, tree1Piece25_read, tree1Piece26_read, tree1Piece27_read, tree1Piece28_read, tree1Piece29_read, tree1Piece30_read, tree1Piece31_read, tree1Piece32_read, tree1Piece33_read, tree1Piece34_read, tree1Piece35_read, tree1Piece36_read, tree1Piece37_read, tree1Piece38_read, tree1Piece39_read, tree1Piece40_read, tree1Piece41_read, tree1Piece42_read, tree1Piece43_read, tree1Piece44_read, tree1Piece45_read, tree1Piece46_read, tree1Piece47_read, tree1Piece48_read, tree1Piece49_read, tree1Piece50_read, tree1Piece51_read, tree1Piece52_read, tree1Piece53_read, tree1Piece54_read, tree1Piece55_read, tree1Piece56_read, tree1Piece57_read, tree1Piece58_read, tree1Piece59_read, tree1Piece60_read, tree1Piece61_read, tree1Piece62_read, tree1Piece63_read, tree1Piece64_read, tree1Piece65_read, tree1Piece66_read, tree1Piece67_read, tree1Piece68_read, tree1Piece69_read, tree1Piece70_read, tree1Piece71_read, tree1Piece72_read, tree1Piece73_read, tree1Piece74_read, tree1Piece75_read, tree1Piece76_read, tree1Piece77_read, tree1Piece78_read, tree1Piece79_read, tree1Piece80_read, tree1Piece81_read, tree1Piece82_read]
  change _ = tree1Padded000
  rw [tree1Padded_chain]
  simp only [List.append_assoc, List.append_nil]
#print axioms tree1Slot_read
end AspisRefine.Pinned
