import AspisPinnedSegmentReads
import AspisPinnedTree2Data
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
def tree2Piece0 : Bytes := tree2Word000 ++ tree2Word001 ++ tree2Word002 ++ tree2Word003 ++ List.replicate 0 0
theorem tree2Piece0_read : slice proofBytes 47303 128 = tree2Piece0 := by
  rw [← slice_slice proofBytes 46439 1024 864 128 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece1 : Bytes := tree2Word004 ++ List.replicate 0 0
theorem tree2Piece1_read : slice proofBytes 47431 32 = tree2Piece1 := by
  rw [← slice_slice proofBytes 46439 1024 992 32 (by omega), segmentRead069]
  simp only [slice, segment069, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece2 : Bytes := tree2Word005 ++ tree2Word006 ++ tree2Word007 ++ List.replicate 0 0
theorem tree2Piece2_read : slice proofBytes 47463 96 = tree2Piece2 := by
  rw [← slice_slice proofBytes 47463 1024 0 96 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece3 : Bytes := tree2Word008 ++ tree2Word009 ++ tree2Word010 ++ tree2Word011 ++ List.replicate 0 0
theorem tree2Piece3_read : slice proofBytes 47559 128 = tree2Piece3 := by
  rw [← slice_slice proofBytes 47463 1024 96 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece4 : Bytes := tree2Word012 ++ tree2Word013 ++ tree2Word014 ++ tree2Word015 ++ List.replicate 0 0
theorem tree2Piece4_read : slice proofBytes 47687 128 = tree2Piece4 := by
  rw [← slice_slice proofBytes 47463 1024 224 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece5 : Bytes := tree2Word016 ++ tree2Word017 ++ tree2Word018 ++ tree2Word019 ++ List.replicate 0 0
theorem tree2Piece5_read : slice proofBytes 47815 128 = tree2Piece5 := by
  rw [← slice_slice proofBytes 47463 1024 352 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece6 : Bytes := tree2Word020 ++ tree2Word021 ++ tree2Word022 ++ tree2Word023 ++ List.replicate 0 0
theorem tree2Piece6_read : slice proofBytes 47943 128 = tree2Piece6 := by
  rw [← slice_slice proofBytes 47463 1024 480 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece7 : Bytes := tree2Word024 ++ tree2Word025 ++ tree2Word026 ++ tree2Word027 ++ List.replicate 0 0
theorem tree2Piece7_read : slice proofBytes 48071 128 = tree2Piece7 := by
  rw [← slice_slice proofBytes 47463 1024 608 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece8 : Bytes := tree2Word028 ++ tree2Word029 ++ tree2Word030 ++ tree2Word031 ++ List.replicate 0 0
theorem tree2Piece8_read : slice proofBytes 48199 128 = tree2Piece8 := by
  rw [← slice_slice proofBytes 47463 1024 736 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece9 : Bytes := tree2Word032 ++ tree2Word033 ++ tree2Word034 ++ tree2Word035 ++ List.replicate 0 0
theorem tree2Piece9_read : slice proofBytes 48327 128 = tree2Piece9 := by
  rw [← slice_slice proofBytes 47463 1024 864 128 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece10 : Bytes := tree2Word036 ++ List.replicate 0 0
theorem tree2Piece10_read : slice proofBytes 48455 32 = tree2Piece10 := by
  rw [← slice_slice proofBytes 47463 1024 992 32 (by omega), segmentRead070]
  simp only [slice, segment070, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece11 : Bytes := tree2Word037 ++ tree2Word038 ++ tree2Word039 ++ List.replicate 0 0
theorem tree2Piece11_read : slice proofBytes 48487 96 = tree2Piece11 := by
  rw [← slice_slice proofBytes 48487 1024 0 96 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece12 : Bytes := tree2Word040 ++ tree2Word041 ++ tree2Word042 ++ tree2Word043 ++ List.replicate 0 0
theorem tree2Piece12_read : slice proofBytes 48583 128 = tree2Piece12 := by
  rw [← slice_slice proofBytes 48487 1024 96 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece13 : Bytes := tree2Word044 ++ tree2Word045 ++ tree2Word046 ++ tree2Word047 ++ List.replicate 0 0
theorem tree2Piece13_read : slice proofBytes 48711 128 = tree2Piece13 := by
  rw [← slice_slice proofBytes 48487 1024 224 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece14 : Bytes := tree2Word048 ++ tree2Word049 ++ tree2Word050 ++ tree2Word051 ++ List.replicate 0 0
theorem tree2Piece14_read : slice proofBytes 48839 128 = tree2Piece14 := by
  rw [← slice_slice proofBytes 48487 1024 352 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece15 : Bytes := tree2Word052 ++ tree2Word053 ++ tree2Word054 ++ tree2Word055 ++ List.replicate 0 0
theorem tree2Piece15_read : slice proofBytes 48967 128 = tree2Piece15 := by
  rw [← slice_slice proofBytes 48487 1024 480 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece16 : Bytes := tree2Word056 ++ tree2Word057 ++ tree2Word058 ++ tree2Word059 ++ List.replicate 0 0
theorem tree2Piece16_read : slice proofBytes 49095 128 = tree2Piece16 := by
  rw [← slice_slice proofBytes 48487 1024 608 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece17 : Bytes := tree2Word060 ++ tree2Word061 ++ tree2Word062 ++ tree2Word063 ++ List.replicate 0 0
theorem tree2Piece17_read : slice proofBytes 49223 128 = tree2Piece17 := by
  rw [← slice_slice proofBytes 48487 1024 736 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece18 : Bytes := tree2Word064 ++ tree2Word065 ++ tree2Word066 ++ tree2Word067 ++ List.replicate 0 0
theorem tree2Piece18_read : slice proofBytes 49351 128 = tree2Piece18 := by
  rw [← slice_slice proofBytes 48487 1024 864 128 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece19 : Bytes := tree2Word068 ++ List.replicate 0 0
theorem tree2Piece19_read : slice proofBytes 49479 32 = tree2Piece19 := by
  rw [← slice_slice proofBytes 48487 1024 992 32 (by omega), segmentRead071]
  simp only [slice, segment071, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece20 : Bytes := tree2Word069 ++ tree2Word070 ++ tree2Word071 ++ List.replicate 0 0
theorem tree2Piece20_read : slice proofBytes 49511 96 = tree2Piece20 := by
  rw [← slice_slice proofBytes 49511 1024 0 96 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece21 : Bytes := tree2Word072 ++ tree2Word073 ++ tree2Word074 ++ tree2Word075 ++ List.replicate 0 0
theorem tree2Piece21_read : slice proofBytes 49607 128 = tree2Piece21 := by
  rw [← slice_slice proofBytes 49511 1024 96 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece22 : Bytes := tree2Word076 ++ tree2Word077 ++ tree2Word078 ++ tree2Word079 ++ List.replicate 0 0
theorem tree2Piece22_read : slice proofBytes 49735 128 = tree2Piece22 := by
  rw [← slice_slice proofBytes 49511 1024 224 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece23 : Bytes := tree2Word080 ++ tree2Word081 ++ tree2Word082 ++ tree2Word083 ++ List.replicate 0 0
theorem tree2Piece23_read : slice proofBytes 49863 128 = tree2Piece23 := by
  rw [← slice_slice proofBytes 49511 1024 352 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece24 : Bytes := tree2Word084 ++ tree2Word085 ++ tree2Word086 ++ tree2Word087 ++ List.replicate 0 0
theorem tree2Piece24_read : slice proofBytes 49991 128 = tree2Piece24 := by
  rw [← slice_slice proofBytes 49511 1024 480 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece25 : Bytes := tree2Word088 ++ tree2Word089 ++ tree2Word090 ++ tree2Word091 ++ List.replicate 0 0
theorem tree2Piece25_read : slice proofBytes 50119 128 = tree2Piece25 := by
  rw [← slice_slice proofBytes 49511 1024 608 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece26 : Bytes := tree2Word092 ++ tree2Word093 ++ tree2Word094 ++ tree2Word095 ++ List.replicate 0 0
theorem tree2Piece26_read : slice proofBytes 50247 128 = tree2Piece26 := by
  rw [← slice_slice proofBytes 49511 1024 736 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece27 : Bytes := tree2Word096 ++ tree2Word097 ++ tree2Word098 ++ tree2Word099 ++ List.replicate 0 0
theorem tree2Piece27_read : slice proofBytes 50375 128 = tree2Piece27 := by
  rw [← slice_slice proofBytes 49511 1024 864 128 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece28 : Bytes := tree2Word100 ++ List.replicate 0 0
theorem tree2Piece28_read : slice proofBytes 50503 32 = tree2Piece28 := by
  rw [← slice_slice proofBytes 49511 1024 992 32 (by omega), segmentRead072]
  simp only [slice, segment072, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece29 : Bytes := tree2Word101 ++ tree2Word102 ++ tree2Word103 ++ List.replicate 0 0
theorem tree2Piece29_read : slice proofBytes 50535 96 = tree2Piece29 := by
  rw [← slice_slice proofBytes 50535 1024 0 96 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece30 : Bytes := tree2Word104 ++ tree2Word105 ++ tree2Word106 ++ tree2Word107 ++ List.replicate 0 0
theorem tree2Piece30_read : slice proofBytes 50631 128 = tree2Piece30 := by
  rw [← slice_slice proofBytes 50535 1024 96 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece31 : Bytes := tree2Word108 ++ tree2Word109 ++ tree2Word110 ++ tree2Word111 ++ List.replicate 0 0
theorem tree2Piece31_read : slice proofBytes 50759 128 = tree2Piece31 := by
  rw [← slice_slice proofBytes 50535 1024 224 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece32 : Bytes := tree2Word112 ++ tree2Word113 ++ tree2Word114 ++ tree2Word115 ++ List.replicate 0 0
theorem tree2Piece32_read : slice proofBytes 50887 128 = tree2Piece32 := by
  rw [← slice_slice proofBytes 50535 1024 352 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece33 : Bytes := tree2Word116 ++ tree2Word117 ++ tree2Word118 ++ tree2Word119 ++ List.replicate 0 0
theorem tree2Piece33_read : slice proofBytes 51015 128 = tree2Piece33 := by
  rw [← slice_slice proofBytes 50535 1024 480 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece34 : Bytes := tree2Word120 ++ tree2Word121 ++ tree2Word122 ++ tree2Word123 ++ List.replicate 0 0
theorem tree2Piece34_read : slice proofBytes 51143 128 = tree2Piece34 := by
  rw [← slice_slice proofBytes 50535 1024 608 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece35 : Bytes := tree2Word124 ++ tree2Word125 ++ tree2Word126 ++ tree2Word127 ++ List.replicate 0 0
theorem tree2Piece35_read : slice proofBytes 51271 128 = tree2Piece35 := by
  rw [← slice_slice proofBytes 50535 1024 736 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece36 : Bytes := tree2Word128 ++ tree2Word129 ++ tree2Word130 ++ tree2Word131 ++ List.replicate 0 0
theorem tree2Piece36_read : slice proofBytes 51399 128 = tree2Piece36 := by
  rw [← slice_slice proofBytes 50535 1024 864 128 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece37 : Bytes := tree2Word132 ++ List.replicate 0 0
theorem tree2Piece37_read : slice proofBytes 51527 32 = tree2Piece37 := by
  rw [← slice_slice proofBytes 50535 1024 992 32 (by omega), segmentRead073]
  simp only [slice, segment073, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece38 : Bytes := tree2Word133 ++ tree2Word134 ++ tree2Word135 ++ List.replicate 0 0
theorem tree2Piece38_read : slice proofBytes 51559 96 = tree2Piece38 := by
  rw [← slice_slice proofBytes 51559 1024 0 96 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece39 : Bytes := tree2Word136 ++ tree2Word137 ++ tree2Word138 ++ tree2Word139 ++ List.replicate 0 0
theorem tree2Piece39_read : slice proofBytes 51655 128 = tree2Piece39 := by
  rw [← slice_slice proofBytes 51559 1024 96 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece40 : Bytes := tree2Word140 ++ tree2Word141 ++ tree2Word142 ++ tree2Word143 ++ List.replicate 0 0
theorem tree2Piece40_read : slice proofBytes 51783 128 = tree2Piece40 := by
  rw [← slice_slice proofBytes 51559 1024 224 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece41 : Bytes := tree2Word144 ++ tree2Word145 ++ tree2Word146 ++ tree2Word147 ++ List.replicate 0 0
theorem tree2Piece41_read : slice proofBytes 51911 128 = tree2Piece41 := by
  rw [← slice_slice proofBytes 51559 1024 352 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece42 : Bytes := tree2Word148 ++ tree2Word149 ++ tree2Word150 ++ tree2Word151 ++ List.replicate 0 0
theorem tree2Piece42_read : slice proofBytes 52039 128 = tree2Piece42 := by
  rw [← slice_slice proofBytes 51559 1024 480 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece43 : Bytes := tree2Word152 ++ tree2Word153 ++ tree2Word154 ++ tree2Word155 ++ List.replicate 0 0
theorem tree2Piece43_read : slice proofBytes 52167 128 = tree2Piece43 := by
  rw [← slice_slice proofBytes 51559 1024 608 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece44 : Bytes := tree2Word156 ++ tree2Word157 ++ tree2Word158 ++ tree2Word159 ++ List.replicate 0 0
theorem tree2Piece44_read : slice proofBytes 52295 128 = tree2Piece44 := by
  rw [← slice_slice proofBytes 51559 1024 736 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece45 : Bytes := tree2Word160 ++ tree2Word161 ++ tree2Word162 ++ tree2Word163 ++ List.replicate 0 0
theorem tree2Piece45_read : slice proofBytes 52423 128 = tree2Piece45 := by
  rw [← slice_slice proofBytes 51559 1024 864 128 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece46 : Bytes := tree2Word164 ++ List.replicate 0 0
theorem tree2Piece46_read : slice proofBytes 52551 32 = tree2Piece46 := by
  rw [← slice_slice proofBytes 51559 1024 992 32 (by omega), segmentRead074]
  simp only [slice, segment074, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece47 : Bytes := tree2Word165 ++ tree2Word166 ++ tree2Word167 ++ List.replicate 0 0
theorem tree2Piece47_read : slice proofBytes 52583 96 = tree2Piece47 := by
  rw [← slice_slice proofBytes 52583 1024 0 96 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece48 : Bytes := tree2Word168 ++ tree2Word169 ++ tree2Word170 ++ tree2Word171 ++ List.replicate 0 0
theorem tree2Piece48_read : slice proofBytes 52679 128 = tree2Piece48 := by
  rw [← slice_slice proofBytes 52583 1024 96 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece49 : Bytes := tree2Word172 ++ tree2Word173 ++ tree2Word174 ++ tree2Word175 ++ List.replicate 0 0
theorem tree2Piece49_read : slice proofBytes 52807 128 = tree2Piece49 := by
  rw [← slice_slice proofBytes 52583 1024 224 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece50 : Bytes := tree2Word176 ++ tree2Word177 ++ tree2Word178 ++ tree2Word179 ++ List.replicate 0 0
theorem tree2Piece50_read : slice proofBytes 52935 128 = tree2Piece50 := by
  rw [← slice_slice proofBytes 52583 1024 352 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece51 : Bytes := tree2Word180 ++ tree2Word181 ++ tree2Word182 ++ tree2Word183 ++ List.replicate 0 0
theorem tree2Piece51_read : slice proofBytes 53063 128 = tree2Piece51 := by
  rw [← slice_slice proofBytes 52583 1024 480 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece52 : Bytes := tree2Word184 ++ tree2Word185 ++ tree2Word186 ++ tree2Word187 ++ List.replicate 0 0
theorem tree2Piece52_read : slice proofBytes 53191 128 = tree2Piece52 := by
  rw [← slice_slice proofBytes 52583 1024 608 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece53 : Bytes := tree2Word188 ++ tree2Word189 ++ tree2Word190 ++ tree2Word191 ++ List.replicate 0 0
theorem tree2Piece53_read : slice proofBytes 53319 128 = tree2Piece53 := by
  rw [← slice_slice proofBytes 52583 1024 736 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece54 : Bytes := tree2Word192 ++ tree2Word193 ++ tree2Word194 ++ tree2Word195 ++ List.replicate 0 0
theorem tree2Piece54_read : slice proofBytes 53447 128 = tree2Piece54 := by
  rw [← slice_slice proofBytes 52583 1024 864 128 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece55 : Bytes := tree2Word196 ++ List.replicate 0 0
theorem tree2Piece55_read : slice proofBytes 53575 32 = tree2Piece55 := by
  rw [← slice_slice proofBytes 52583 1024 992 32 (by omega), segmentRead075]
  simp only [slice, segment075, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece56 : Bytes := tree2Word197 ++ tree2Word198 ++ tree2Word199 ++ List.replicate 0 0
theorem tree2Piece56_read : slice proofBytes 53607 96 = tree2Piece56 := by
  rw [← slice_slice proofBytes 53607 1024 0 96 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece57 : Bytes := tree2Word200 ++ tree2Word201 ++ tree2Word202 ++ tree2Word203 ++ List.replicate 0 0
theorem tree2Piece57_read : slice proofBytes 53703 128 = tree2Piece57 := by
  rw [← slice_slice proofBytes 53607 1024 96 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece58 : Bytes := tree2Word204 ++ tree2Word205 ++ tree2Word206 ++ tree2Word207 ++ List.replicate 0 0
theorem tree2Piece58_read : slice proofBytes 53831 128 = tree2Piece58 := by
  rw [← slice_slice proofBytes 53607 1024 224 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece59 : Bytes := tree2Word208 ++ tree2Word209 ++ tree2Word210 ++ tree2Word211 ++ List.replicate 0 0
theorem tree2Piece59_read : slice proofBytes 53959 128 = tree2Piece59 := by
  rw [← slice_slice proofBytes 53607 1024 352 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece60 : Bytes := tree2Word212 ++ tree2Word213 ++ tree2Word214 ++ tree2Word215 ++ List.replicate 0 0
theorem tree2Piece60_read : slice proofBytes 54087 128 = tree2Piece60 := by
  rw [← slice_slice proofBytes 53607 1024 480 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece61 : Bytes := tree2Word216 ++ tree2Word217 ++ tree2Word218 ++ tree2Word219 ++ List.replicate 0 0
theorem tree2Piece61_read : slice proofBytes 54215 128 = tree2Piece61 := by
  rw [← slice_slice proofBytes 53607 1024 608 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece62 : Bytes := tree2Word220 ++ tree2Word221 ++ tree2Word222 ++ tree2Word223 ++ List.replicate 0 0
theorem tree2Piece62_read : slice proofBytes 54343 128 = tree2Piece62 := by
  rw [← slice_slice proofBytes 53607 1024 736 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece63 : Bytes := tree2Word224 ++ tree2Word225 ++ tree2Word226 ++ tree2Word227 ++ List.replicate 0 0
theorem tree2Piece63_read : slice proofBytes 54471 128 = tree2Piece63 := by
  rw [← slice_slice proofBytes 53607 1024 864 128 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece64 : Bytes := tree2Word228 ++ List.replicate 0 0
theorem tree2Piece64_read : slice proofBytes 54599 32 = tree2Piece64 := by
  rw [← slice_slice proofBytes 53607 1024 992 32 (by omega), segmentRead076]
  simp only [slice, segment076, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece65 : Bytes := tree2Word229 ++ tree2Word230 ++ tree2Word231 ++ List.replicate 0 0
theorem tree2Piece65_read : slice proofBytes 54631 96 = tree2Piece65 := by
  rw [← slice_slice proofBytes 54631 1024 0 96 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece66 : Bytes := tree2Word232 ++ tree2Word233 ++ tree2Word234 ++ tree2Word235 ++ List.replicate 0 0
theorem tree2Piece66_read : slice proofBytes 54727 128 = tree2Piece66 := by
  rw [← slice_slice proofBytes 54631 1024 96 128 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece67 : Bytes := tree2Word236 ++ tree2Word237 ++ tree2Word238 ++ tree2Word239 ++ List.replicate 0 0
theorem tree2Piece67_read : slice proofBytes 54855 128 = tree2Piece67 := by
  rw [← slice_slice proofBytes 54631 1024 224 128 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece68 : Bytes := tree2Word240 ++ tree2Word241 ++ tree2Word242 ++ tree2Word243 ++ List.replicate 0 0
theorem tree2Piece68_read : slice proofBytes 54983 128 = tree2Piece68 := by
  rw [← slice_slice proofBytes 54631 1024 352 128 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece69 : Bytes := List.replicate 128 0
theorem tree2Piece69_read : slice proofBytes 55111 128 = tree2Piece69 := by
  rw [← slice_slice proofBytes 54631 1024 480 128 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece70 : Bytes := List.replicate 128 0
theorem tree2Piece70_read : slice proofBytes 55239 128 = tree2Piece70 := by
  rw [← slice_slice proofBytes 54631 1024 608 128 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree2Piece71 : Bytes := List.replicate 64 0
theorem tree2Piece71_read : slice proofBytes 55367 64 = tree2Piece71 := by
  rw [← slice_slice proofBytes 54631 1024 736 64 (by omega), segmentRead077]
  simp only [slice, segment077, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
attribute [local irreducible] tree2Word000 tree2Word001 tree2Word002 tree2Word003 tree2Word004 tree2Word005 tree2Word006 tree2Word007 tree2Word008 tree2Word009 tree2Word010 tree2Word011 tree2Word012 tree2Word013 tree2Word014 tree2Word015 tree2Word016 tree2Word017 tree2Word018 tree2Word019 tree2Word020 tree2Word021 tree2Word022 tree2Word023 tree2Word024 tree2Word025 tree2Word026 tree2Word027 tree2Word028 tree2Word029 tree2Word030 tree2Word031 tree2Word032 tree2Word033 tree2Word034 tree2Word035 tree2Word036 tree2Word037 tree2Word038 tree2Word039 tree2Word040 tree2Word041 tree2Word042 tree2Word043 tree2Word044 tree2Word045 tree2Word046 tree2Word047 tree2Word048 tree2Word049 tree2Word050 tree2Word051 tree2Word052 tree2Word053 tree2Word054 tree2Word055 tree2Word056 tree2Word057 tree2Word058 tree2Word059 tree2Word060 tree2Word061 tree2Word062 tree2Word063 tree2Word064 tree2Word065 tree2Word066 tree2Word067 tree2Word068 tree2Word069 tree2Word070 tree2Word071 tree2Word072 tree2Word073 tree2Word074 tree2Word075 tree2Word076 tree2Word077 tree2Word078 tree2Word079 tree2Word080 tree2Word081 tree2Word082 tree2Word083 tree2Word084 tree2Word085 tree2Word086 tree2Word087 tree2Word088 tree2Word089 tree2Word090 tree2Word091 tree2Word092 tree2Word093 tree2Word094 tree2Word095 tree2Word096 tree2Word097 tree2Word098 tree2Word099 tree2Word100 tree2Word101 tree2Word102 tree2Word103 tree2Word104 tree2Word105 tree2Word106 tree2Word107 tree2Word108 tree2Word109 tree2Word110 tree2Word111 tree2Word112 tree2Word113 tree2Word114 tree2Word115 tree2Word116 tree2Word117 tree2Word118 tree2Word119 tree2Word120 tree2Word121 tree2Word122 tree2Word123 tree2Word124 tree2Word125 tree2Word126 tree2Word127 tree2Word128 tree2Word129 tree2Word130 tree2Word131 tree2Word132 tree2Word133 tree2Word134 tree2Word135 tree2Word136 tree2Word137 tree2Word138 tree2Word139 tree2Word140 tree2Word141 tree2Word142 tree2Word143 tree2Word144 tree2Word145 tree2Word146 tree2Word147 tree2Word148 tree2Word149 tree2Word150 tree2Word151 tree2Word152 tree2Word153 tree2Word154 tree2Word155 tree2Word156 tree2Word157 tree2Word158 tree2Word159 tree2Word160 tree2Word161 tree2Word162 tree2Word163 tree2Word164 tree2Word165 tree2Word166 tree2Word167 tree2Word168 tree2Word169 tree2Word170 tree2Word171 tree2Word172 tree2Word173 tree2Word174 tree2Word175 tree2Word176 tree2Word177 tree2Word178 tree2Word179 tree2Word180 tree2Word181 tree2Word182 tree2Word183 tree2Word184 tree2Word185 tree2Word186 tree2Word187 tree2Word188 tree2Word189 tree2Word190 tree2Word191 tree2Word192 tree2Word193 tree2Word194 tree2Word195 tree2Word196 tree2Word197 tree2Word198 tree2Word199 tree2Word200 tree2Word201 tree2Word202 tree2Word203 tree2Word204 tree2Word205 tree2Word206 tree2Word207 tree2Word208 tree2Word209 tree2Word210 tree2Word211 tree2Word212 tree2Word213 tree2Word214 tree2Word215 tree2Word216 tree2Word217 tree2Word218 tree2Word219 tree2Word220 tree2Word221 tree2Word222 tree2Word223 tree2Word224 tree2Word225 tree2Word226 tree2Word227 tree2Word228 tree2Word229 tree2Word230 tree2Word231 tree2Word232 tree2Word233 tree2Word234 tree2Word235 tree2Word236 tree2Word237 tree2Word238 tree2Word239 tree2Word240 tree2Word241 tree2Word242 tree2Word243 tree2Piece0 tree2Piece1 tree2Piece2 tree2Piece3 tree2Piece4 tree2Piece5 tree2Piece6 tree2Piece7 tree2Piece8 tree2Piece9 tree2Piece10 tree2Piece11 tree2Piece12 tree2Piece13 tree2Piece14 tree2Piece15 tree2Piece16 tree2Piece17 tree2Piece18 tree2Piece19 tree2Piece20 tree2Piece21 tree2Piece22 tree2Piece23 tree2Piece24 tree2Piece25 tree2Piece26 tree2Piece27 tree2Piece28 tree2Piece29 tree2Piece30 tree2Piece31 tree2Piece32 tree2Piece33 tree2Piece34 tree2Piece35 tree2Piece36 tree2Piece37 tree2Piece38 tree2Piece39 tree2Piece40 tree2Piece41 tree2Piece42 tree2Piece43 tree2Piece44 tree2Piece45 tree2Piece46 tree2Piece47 tree2Piece48 tree2Piece49 tree2Piece50 tree2Piece51 tree2Piece52 tree2Piece53 tree2Piece54 tree2Piece55 tree2Piece56 tree2Piece57 tree2Piece58 tree2Piece59 tree2Piece60 tree2Piece61 tree2Piece62 tree2Piece63 tree2Piece64 tree2Piece65 tree2Piece66 tree2Piece67 tree2Piece68 tree2Piece69 tree2Piece70 tree2Piece71
def tree2Padded000 : Bytes := tree2Tail000 ++ List.replicate 320 0
def tree2Padded004 : Bytes := tree2Tail004 ++ List.replicate 320 0
def tree2Padded005 : Bytes := tree2Tail005 ++ List.replicate 320 0
def tree2Padded008 : Bytes := tree2Tail008 ++ List.replicate 320 0
def tree2Padded012 : Bytes := tree2Tail012 ++ List.replicate 320 0
def tree2Padded016 : Bytes := tree2Tail016 ++ List.replicate 320 0
def tree2Padded020 : Bytes := tree2Tail020 ++ List.replicate 320 0
def tree2Padded024 : Bytes := tree2Tail024 ++ List.replicate 320 0
def tree2Padded028 : Bytes := tree2Tail028 ++ List.replicate 320 0
def tree2Padded032 : Bytes := tree2Tail032 ++ List.replicate 320 0
def tree2Padded036 : Bytes := tree2Tail036 ++ List.replicate 320 0
def tree2Padded037 : Bytes := tree2Tail037 ++ List.replicate 320 0
def tree2Padded040 : Bytes := tree2Tail040 ++ List.replicate 320 0
def tree2Padded044 : Bytes := tree2Tail044 ++ List.replicate 320 0
def tree2Padded048 : Bytes := tree2Tail048 ++ List.replicate 320 0
def tree2Padded052 : Bytes := tree2Tail052 ++ List.replicate 320 0
def tree2Padded056 : Bytes := tree2Tail056 ++ List.replicate 320 0
def tree2Padded060 : Bytes := tree2Tail060 ++ List.replicate 320 0
def tree2Padded064 : Bytes := tree2Tail064 ++ List.replicate 320 0
def tree2Padded068 : Bytes := tree2Tail068 ++ List.replicate 320 0
def tree2Padded069 : Bytes := tree2Tail069 ++ List.replicate 320 0
def tree2Padded072 : Bytes := tree2Tail072 ++ List.replicate 320 0
def tree2Padded076 : Bytes := tree2Tail076 ++ List.replicate 320 0
def tree2Padded080 : Bytes := tree2Tail080 ++ List.replicate 320 0
def tree2Padded084 : Bytes := tree2Tail084 ++ List.replicate 320 0
def tree2Padded088 : Bytes := tree2Tail088 ++ List.replicate 320 0
def tree2Padded092 : Bytes := tree2Tail092 ++ List.replicate 320 0
def tree2Padded096 : Bytes := tree2Tail096 ++ List.replicate 320 0
def tree2Padded100 : Bytes := tree2Tail100 ++ List.replicate 320 0
def tree2Padded101 : Bytes := tree2Tail101 ++ List.replicate 320 0
def tree2Padded104 : Bytes := tree2Tail104 ++ List.replicate 320 0
def tree2Padded108 : Bytes := tree2Tail108 ++ List.replicate 320 0
def tree2Padded112 : Bytes := tree2Tail112 ++ List.replicate 320 0
def tree2Padded116 : Bytes := tree2Tail116 ++ List.replicate 320 0
def tree2Padded120 : Bytes := tree2Tail120 ++ List.replicate 320 0
def tree2Padded124 : Bytes := tree2Tail124 ++ List.replicate 320 0
def tree2Padded128 : Bytes := tree2Tail128 ++ List.replicate 320 0
def tree2Padded132 : Bytes := tree2Tail132 ++ List.replicate 320 0
def tree2Padded133 : Bytes := tree2Tail133 ++ List.replicate 320 0
def tree2Padded136 : Bytes := tree2Tail136 ++ List.replicate 320 0
def tree2Padded140 : Bytes := tree2Tail140 ++ List.replicate 320 0
def tree2Padded144 : Bytes := tree2Tail144 ++ List.replicate 320 0
def tree2Padded148 : Bytes := tree2Tail148 ++ List.replicate 320 0
def tree2Padded152 : Bytes := tree2Tail152 ++ List.replicate 320 0
def tree2Padded156 : Bytes := tree2Tail156 ++ List.replicate 320 0
def tree2Padded160 : Bytes := tree2Tail160 ++ List.replicate 320 0
def tree2Padded164 : Bytes := tree2Tail164 ++ List.replicate 320 0
def tree2Padded165 : Bytes := tree2Tail165 ++ List.replicate 320 0
def tree2Padded168 : Bytes := tree2Tail168 ++ List.replicate 320 0
def tree2Padded172 : Bytes := tree2Tail172 ++ List.replicate 320 0
def tree2Padded176 : Bytes := tree2Tail176 ++ List.replicate 320 0
def tree2Padded180 : Bytes := tree2Tail180 ++ List.replicate 320 0
def tree2Padded184 : Bytes := tree2Tail184 ++ List.replicate 320 0
def tree2Padded188 : Bytes := tree2Tail188 ++ List.replicate 320 0
def tree2Padded192 : Bytes := tree2Tail192 ++ List.replicate 320 0
def tree2Padded196 : Bytes := tree2Tail196 ++ List.replicate 320 0
def tree2Padded197 : Bytes := tree2Tail197 ++ List.replicate 320 0
def tree2Padded200 : Bytes := tree2Tail200 ++ List.replicate 320 0
def tree2Padded204 : Bytes := tree2Tail204 ++ List.replicate 320 0
def tree2Padded208 : Bytes := tree2Tail208 ++ List.replicate 320 0
def tree2Padded212 : Bytes := tree2Tail212 ++ List.replicate 320 0
def tree2Padded216 : Bytes := tree2Tail216 ++ List.replicate 320 0
def tree2Padded220 : Bytes := tree2Tail220 ++ List.replicate 320 0
def tree2Padded224 : Bytes := tree2Tail224 ++ List.replicate 320 0
def tree2Padded228 : Bytes := tree2Tail228 ++ List.replicate 320 0
def tree2Padded229 : Bytes := tree2Tail229 ++ List.replicate 320 0
def tree2Padded232 : Bytes := tree2Tail232 ++ List.replicate 320 0
def tree2Padded236 : Bytes := tree2Tail236 ++ List.replicate 320 0
def tree2Padded240 : Bytes := tree2Tail240 ++ List.replicate 320 0
def tree2Padded244 : Bytes := List.replicate 320 0
def tree2Padded248 : Bytes := List.replicate 192 0
def tree2Padded252 : Bytes := List.replicate 64 0
def tree2Padded254 : Bytes := List.replicate 0 0
theorem tree2PaddedStep0 : tree2Padded000 = tree2Piece0 ++ tree2Padded004 := by
  simp only [tree2Padded000, tree2Padded004, tree2Piece0, tree2Tail000, tree2Tail001, tree2Tail002, tree2Tail003, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep1 : tree2Padded004 = tree2Piece1 ++ tree2Padded005 := by
  simp only [tree2Padded004, tree2Padded005, tree2Piece1, tree2Tail004, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep2 : tree2Padded005 = tree2Piece2 ++ tree2Padded008 := by
  simp only [tree2Padded005, tree2Padded008, tree2Piece2, tree2Tail005, tree2Tail006, tree2Tail007, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep3 : tree2Padded008 = tree2Piece3 ++ tree2Padded012 := by
  simp only [tree2Padded008, tree2Padded012, tree2Piece3, tree2Tail008, tree2Tail009, tree2Tail010, tree2Tail011, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep4 : tree2Padded012 = tree2Piece4 ++ tree2Padded016 := by
  simp only [tree2Padded012, tree2Padded016, tree2Piece4, tree2Tail012, tree2Tail013, tree2Tail014, tree2Tail015, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep5 : tree2Padded016 = tree2Piece5 ++ tree2Padded020 := by
  simp only [tree2Padded016, tree2Padded020, tree2Piece5, tree2Tail016, tree2Tail017, tree2Tail018, tree2Tail019, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep6 : tree2Padded020 = tree2Piece6 ++ tree2Padded024 := by
  simp only [tree2Padded020, tree2Padded024, tree2Piece6, tree2Tail020, tree2Tail021, tree2Tail022, tree2Tail023, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep7 : tree2Padded024 = tree2Piece7 ++ tree2Padded028 := by
  simp only [tree2Padded024, tree2Padded028, tree2Piece7, tree2Tail024, tree2Tail025, tree2Tail026, tree2Tail027, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep8 : tree2Padded028 = tree2Piece8 ++ tree2Padded032 := by
  simp only [tree2Padded028, tree2Padded032, tree2Piece8, tree2Tail028, tree2Tail029, tree2Tail030, tree2Tail031, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep9 : tree2Padded032 = tree2Piece9 ++ tree2Padded036 := by
  simp only [tree2Padded032, tree2Padded036, tree2Piece9, tree2Tail032, tree2Tail033, tree2Tail034, tree2Tail035, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep10 : tree2Padded036 = tree2Piece10 ++ tree2Padded037 := by
  simp only [tree2Padded036, tree2Padded037, tree2Piece10, tree2Tail036, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep11 : tree2Padded037 = tree2Piece11 ++ tree2Padded040 := by
  simp only [tree2Padded037, tree2Padded040, tree2Piece11, tree2Tail037, tree2Tail038, tree2Tail039, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep12 : tree2Padded040 = tree2Piece12 ++ tree2Padded044 := by
  simp only [tree2Padded040, tree2Padded044, tree2Piece12, tree2Tail040, tree2Tail041, tree2Tail042, tree2Tail043, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep13 : tree2Padded044 = tree2Piece13 ++ tree2Padded048 := by
  simp only [tree2Padded044, tree2Padded048, tree2Piece13, tree2Tail044, tree2Tail045, tree2Tail046, tree2Tail047, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep14 : tree2Padded048 = tree2Piece14 ++ tree2Padded052 := by
  simp only [tree2Padded048, tree2Padded052, tree2Piece14, tree2Tail048, tree2Tail049, tree2Tail050, tree2Tail051, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep15 : tree2Padded052 = tree2Piece15 ++ tree2Padded056 := by
  simp only [tree2Padded052, tree2Padded056, tree2Piece15, tree2Tail052, tree2Tail053, tree2Tail054, tree2Tail055, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep16 : tree2Padded056 = tree2Piece16 ++ tree2Padded060 := by
  simp only [tree2Padded056, tree2Padded060, tree2Piece16, tree2Tail056, tree2Tail057, tree2Tail058, tree2Tail059, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep17 : tree2Padded060 = tree2Piece17 ++ tree2Padded064 := by
  simp only [tree2Padded060, tree2Padded064, tree2Piece17, tree2Tail060, tree2Tail061, tree2Tail062, tree2Tail063, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep18 : tree2Padded064 = tree2Piece18 ++ tree2Padded068 := by
  simp only [tree2Padded064, tree2Padded068, tree2Piece18, tree2Tail064, tree2Tail065, tree2Tail066, tree2Tail067, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep19 : tree2Padded068 = tree2Piece19 ++ tree2Padded069 := by
  simp only [tree2Padded068, tree2Padded069, tree2Piece19, tree2Tail068, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep20 : tree2Padded069 = tree2Piece20 ++ tree2Padded072 := by
  simp only [tree2Padded069, tree2Padded072, tree2Piece20, tree2Tail069, tree2Tail070, tree2Tail071, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep21 : tree2Padded072 = tree2Piece21 ++ tree2Padded076 := by
  simp only [tree2Padded072, tree2Padded076, tree2Piece21, tree2Tail072, tree2Tail073, tree2Tail074, tree2Tail075, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep22 : tree2Padded076 = tree2Piece22 ++ tree2Padded080 := by
  simp only [tree2Padded076, tree2Padded080, tree2Piece22, tree2Tail076, tree2Tail077, tree2Tail078, tree2Tail079, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep23 : tree2Padded080 = tree2Piece23 ++ tree2Padded084 := by
  simp only [tree2Padded080, tree2Padded084, tree2Piece23, tree2Tail080, tree2Tail081, tree2Tail082, tree2Tail083, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep24 : tree2Padded084 = tree2Piece24 ++ tree2Padded088 := by
  simp only [tree2Padded084, tree2Padded088, tree2Piece24, tree2Tail084, tree2Tail085, tree2Tail086, tree2Tail087, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep25 : tree2Padded088 = tree2Piece25 ++ tree2Padded092 := by
  simp only [tree2Padded088, tree2Padded092, tree2Piece25, tree2Tail088, tree2Tail089, tree2Tail090, tree2Tail091, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep26 : tree2Padded092 = tree2Piece26 ++ tree2Padded096 := by
  simp only [tree2Padded092, tree2Padded096, tree2Piece26, tree2Tail092, tree2Tail093, tree2Tail094, tree2Tail095, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep27 : tree2Padded096 = tree2Piece27 ++ tree2Padded100 := by
  simp only [tree2Padded096, tree2Padded100, tree2Piece27, tree2Tail096, tree2Tail097, tree2Tail098, tree2Tail099, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep28 : tree2Padded100 = tree2Piece28 ++ tree2Padded101 := by
  simp only [tree2Padded100, tree2Padded101, tree2Piece28, tree2Tail100, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep29 : tree2Padded101 = tree2Piece29 ++ tree2Padded104 := by
  simp only [tree2Padded101, tree2Padded104, tree2Piece29, tree2Tail101, tree2Tail102, tree2Tail103, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep30 : tree2Padded104 = tree2Piece30 ++ tree2Padded108 := by
  simp only [tree2Padded104, tree2Padded108, tree2Piece30, tree2Tail104, tree2Tail105, tree2Tail106, tree2Tail107, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep31 : tree2Padded108 = tree2Piece31 ++ tree2Padded112 := by
  simp only [tree2Padded108, tree2Padded112, tree2Piece31, tree2Tail108, tree2Tail109, tree2Tail110, tree2Tail111, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep32 : tree2Padded112 = tree2Piece32 ++ tree2Padded116 := by
  simp only [tree2Padded112, tree2Padded116, tree2Piece32, tree2Tail112, tree2Tail113, tree2Tail114, tree2Tail115, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep33 : tree2Padded116 = tree2Piece33 ++ tree2Padded120 := by
  simp only [tree2Padded116, tree2Padded120, tree2Piece33, tree2Tail116, tree2Tail117, tree2Tail118, tree2Tail119, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep34 : tree2Padded120 = tree2Piece34 ++ tree2Padded124 := by
  simp only [tree2Padded120, tree2Padded124, tree2Piece34, tree2Tail120, tree2Tail121, tree2Tail122, tree2Tail123, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep35 : tree2Padded124 = tree2Piece35 ++ tree2Padded128 := by
  simp only [tree2Padded124, tree2Padded128, tree2Piece35, tree2Tail124, tree2Tail125, tree2Tail126, tree2Tail127, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep36 : tree2Padded128 = tree2Piece36 ++ tree2Padded132 := by
  simp only [tree2Padded128, tree2Padded132, tree2Piece36, tree2Tail128, tree2Tail129, tree2Tail130, tree2Tail131, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep37 : tree2Padded132 = tree2Piece37 ++ tree2Padded133 := by
  simp only [tree2Padded132, tree2Padded133, tree2Piece37, tree2Tail132, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep38 : tree2Padded133 = tree2Piece38 ++ tree2Padded136 := by
  simp only [tree2Padded133, tree2Padded136, tree2Piece38, tree2Tail133, tree2Tail134, tree2Tail135, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep39 : tree2Padded136 = tree2Piece39 ++ tree2Padded140 := by
  simp only [tree2Padded136, tree2Padded140, tree2Piece39, tree2Tail136, tree2Tail137, tree2Tail138, tree2Tail139, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep40 : tree2Padded140 = tree2Piece40 ++ tree2Padded144 := by
  simp only [tree2Padded140, tree2Padded144, tree2Piece40, tree2Tail140, tree2Tail141, tree2Tail142, tree2Tail143, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep41 : tree2Padded144 = tree2Piece41 ++ tree2Padded148 := by
  simp only [tree2Padded144, tree2Padded148, tree2Piece41, tree2Tail144, tree2Tail145, tree2Tail146, tree2Tail147, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep42 : tree2Padded148 = tree2Piece42 ++ tree2Padded152 := by
  simp only [tree2Padded148, tree2Padded152, tree2Piece42, tree2Tail148, tree2Tail149, tree2Tail150, tree2Tail151, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep43 : tree2Padded152 = tree2Piece43 ++ tree2Padded156 := by
  simp only [tree2Padded152, tree2Padded156, tree2Piece43, tree2Tail152, tree2Tail153, tree2Tail154, tree2Tail155, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep44 : tree2Padded156 = tree2Piece44 ++ tree2Padded160 := by
  simp only [tree2Padded156, tree2Padded160, tree2Piece44, tree2Tail156, tree2Tail157, tree2Tail158, tree2Tail159, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep45 : tree2Padded160 = tree2Piece45 ++ tree2Padded164 := by
  simp only [tree2Padded160, tree2Padded164, tree2Piece45, tree2Tail160, tree2Tail161, tree2Tail162, tree2Tail163, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep46 : tree2Padded164 = tree2Piece46 ++ tree2Padded165 := by
  simp only [tree2Padded164, tree2Padded165, tree2Piece46, tree2Tail164, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep47 : tree2Padded165 = tree2Piece47 ++ tree2Padded168 := by
  simp only [tree2Padded165, tree2Padded168, tree2Piece47, tree2Tail165, tree2Tail166, tree2Tail167, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep48 : tree2Padded168 = tree2Piece48 ++ tree2Padded172 := by
  simp only [tree2Padded168, tree2Padded172, tree2Piece48, tree2Tail168, tree2Tail169, tree2Tail170, tree2Tail171, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep49 : tree2Padded172 = tree2Piece49 ++ tree2Padded176 := by
  simp only [tree2Padded172, tree2Padded176, tree2Piece49, tree2Tail172, tree2Tail173, tree2Tail174, tree2Tail175, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep50 : tree2Padded176 = tree2Piece50 ++ tree2Padded180 := by
  simp only [tree2Padded176, tree2Padded180, tree2Piece50, tree2Tail176, tree2Tail177, tree2Tail178, tree2Tail179, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep51 : tree2Padded180 = tree2Piece51 ++ tree2Padded184 := by
  simp only [tree2Padded180, tree2Padded184, tree2Piece51, tree2Tail180, tree2Tail181, tree2Tail182, tree2Tail183, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep52 : tree2Padded184 = tree2Piece52 ++ tree2Padded188 := by
  simp only [tree2Padded184, tree2Padded188, tree2Piece52, tree2Tail184, tree2Tail185, tree2Tail186, tree2Tail187, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep53 : tree2Padded188 = tree2Piece53 ++ tree2Padded192 := by
  simp only [tree2Padded188, tree2Padded192, tree2Piece53, tree2Tail188, tree2Tail189, tree2Tail190, tree2Tail191, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep54 : tree2Padded192 = tree2Piece54 ++ tree2Padded196 := by
  simp only [tree2Padded192, tree2Padded196, tree2Piece54, tree2Tail192, tree2Tail193, tree2Tail194, tree2Tail195, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep55 : tree2Padded196 = tree2Piece55 ++ tree2Padded197 := by
  simp only [tree2Padded196, tree2Padded197, tree2Piece55, tree2Tail196, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep56 : tree2Padded197 = tree2Piece56 ++ tree2Padded200 := by
  simp only [tree2Padded197, tree2Padded200, tree2Piece56, tree2Tail197, tree2Tail198, tree2Tail199, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep57 : tree2Padded200 = tree2Piece57 ++ tree2Padded204 := by
  simp only [tree2Padded200, tree2Padded204, tree2Piece57, tree2Tail200, tree2Tail201, tree2Tail202, tree2Tail203, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep58 : tree2Padded204 = tree2Piece58 ++ tree2Padded208 := by
  simp only [tree2Padded204, tree2Padded208, tree2Piece58, tree2Tail204, tree2Tail205, tree2Tail206, tree2Tail207, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep59 : tree2Padded208 = tree2Piece59 ++ tree2Padded212 := by
  simp only [tree2Padded208, tree2Padded212, tree2Piece59, tree2Tail208, tree2Tail209, tree2Tail210, tree2Tail211, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep60 : tree2Padded212 = tree2Piece60 ++ tree2Padded216 := by
  simp only [tree2Padded212, tree2Padded216, tree2Piece60, tree2Tail212, tree2Tail213, tree2Tail214, tree2Tail215, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep61 : tree2Padded216 = tree2Piece61 ++ tree2Padded220 := by
  simp only [tree2Padded216, tree2Padded220, tree2Piece61, tree2Tail216, tree2Tail217, tree2Tail218, tree2Tail219, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep62 : tree2Padded220 = tree2Piece62 ++ tree2Padded224 := by
  simp only [tree2Padded220, tree2Padded224, tree2Piece62, tree2Tail220, tree2Tail221, tree2Tail222, tree2Tail223, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep63 : tree2Padded224 = tree2Piece63 ++ tree2Padded228 := by
  simp only [tree2Padded224, tree2Padded228, tree2Piece63, tree2Tail224, tree2Tail225, tree2Tail226, tree2Tail227, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep64 : tree2Padded228 = tree2Piece64 ++ tree2Padded229 := by
  simp only [tree2Padded228, tree2Padded229, tree2Piece64, tree2Tail228, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep65 : tree2Padded229 = tree2Piece65 ++ tree2Padded232 := by
  simp only [tree2Padded229, tree2Padded232, tree2Piece65, tree2Tail229, tree2Tail230, tree2Tail231, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep66 : tree2Padded232 = tree2Piece66 ++ tree2Padded236 := by
  simp only [tree2Padded232, tree2Padded236, tree2Piece66, tree2Tail232, tree2Tail233, tree2Tail234, tree2Tail235, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep67 : tree2Padded236 = tree2Piece67 ++ tree2Padded240 := by
  simp only [tree2Padded236, tree2Padded240, tree2Piece67, tree2Tail236, tree2Tail237, tree2Tail238, tree2Tail239, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep68 : tree2Padded240 = tree2Piece68 ++ tree2Padded244 := by
  simp only [tree2Padded240, tree2Padded244, tree2Piece68, tree2Tail240, tree2Tail241, tree2Tail242, tree2Tail243, tree2Tail244, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep69 : tree2Padded244 = tree2Piece69 ++ tree2Padded248 := by
  simp only [tree2Padded244, tree2Padded248, tree2Piece69, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep70 : tree2Padded248 = tree2Piece70 ++ tree2Padded252 := by
  simp only [tree2Padded248, tree2Padded252, tree2Piece70, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2PaddedStep71 : tree2Padded252 = tree2Piece71 ++ tree2Padded254 := by
  simp only [tree2Padded252, tree2Padded254, tree2Piece71, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree2Padded_chain : tree2Padded000 = tree2Piece0 ++ tree2Piece1 ++ tree2Piece2 ++ tree2Piece3 ++ tree2Piece4 ++ tree2Piece5 ++ tree2Piece6 ++ tree2Piece7 ++ tree2Piece8 ++ tree2Piece9 ++ tree2Piece10 ++ tree2Piece11 ++ tree2Piece12 ++ tree2Piece13 ++ tree2Piece14 ++ tree2Piece15 ++ tree2Piece16 ++ tree2Piece17 ++ tree2Piece18 ++ tree2Piece19 ++ tree2Piece20 ++ tree2Piece21 ++ tree2Piece22 ++ tree2Piece23 ++ tree2Piece24 ++ tree2Piece25 ++ tree2Piece26 ++ tree2Piece27 ++ tree2Piece28 ++ tree2Piece29 ++ tree2Piece30 ++ tree2Piece31 ++ tree2Piece32 ++ tree2Piece33 ++ tree2Piece34 ++ tree2Piece35 ++ tree2Piece36 ++ tree2Piece37 ++ tree2Piece38 ++ tree2Piece39 ++ tree2Piece40 ++ tree2Piece41 ++ tree2Piece42 ++ tree2Piece43 ++ tree2Piece44 ++ tree2Piece45 ++ tree2Piece46 ++ tree2Piece47 ++ tree2Piece48 ++ tree2Piece49 ++ tree2Piece50 ++ tree2Piece51 ++ tree2Piece52 ++ tree2Piece53 ++ tree2Piece54 ++ tree2Piece55 ++ tree2Piece56 ++ tree2Piece57 ++ tree2Piece58 ++ tree2Piece59 ++ tree2Piece60 ++ tree2Piece61 ++ tree2Piece62 ++ tree2Piece63 ++ tree2Piece64 ++ tree2Piece65 ++ tree2Piece66 ++ tree2Piece67 ++ tree2Piece68 ++ tree2Piece69 ++ tree2Piece70 ++ tree2Piece71 ++ [] := by
  rw [tree2PaddedStep0, tree2PaddedStep1, tree2PaddedStep2, tree2PaddedStep3, tree2PaddedStep4, tree2PaddedStep5, tree2PaddedStep6, tree2PaddedStep7, tree2PaddedStep8, tree2PaddedStep9, tree2PaddedStep10, tree2PaddedStep11, tree2PaddedStep12, tree2PaddedStep13, tree2PaddedStep14, tree2PaddedStep15, tree2PaddedStep16, tree2PaddedStep17, tree2PaddedStep18, tree2PaddedStep19, tree2PaddedStep20, tree2PaddedStep21, tree2PaddedStep22, tree2PaddedStep23, tree2PaddedStep24, tree2PaddedStep25, tree2PaddedStep26, tree2PaddedStep27, tree2PaddedStep28, tree2PaddedStep29, tree2PaddedStep30, tree2PaddedStep31, tree2PaddedStep32, tree2PaddedStep33, tree2PaddedStep34, tree2PaddedStep35, tree2PaddedStep36, tree2PaddedStep37, tree2PaddedStep38, tree2PaddedStep39, tree2PaddedStep40, tree2PaddedStep41, tree2PaddedStep42, tree2PaddedStep43, tree2PaddedStep44, tree2PaddedStep45, tree2PaddedStep46, tree2PaddedStep47, tree2PaddedStep48, tree2PaddedStep49, tree2PaddedStep50, tree2PaddedStep51, tree2PaddedStep52, tree2PaddedStep53, tree2PaddedStep54, tree2PaddedStep55, tree2PaddedStep56, tree2PaddedStep57, tree2PaddedStep58, tree2PaddedStep59, tree2PaddedStep60, tree2PaddedStep61, tree2PaddedStep62, tree2PaddedStep63, tree2PaddedStep64, tree2PaddedStep65, tree2PaddedStep66, tree2PaddedStep67, tree2PaddedStep68, tree2PaddedStep69, tree2PaddedStep70, tree2PaddedStep71]
  all_goals simp only [tree2Padded254, List.replicate_zero, List.append_assoc, List.append_nil]
theorem tree2Slot_read : slice proofBytes 47303 8128 = tree2Tail000 ++ List.replicate 320 0 := by
  rw [slice_join proofBytes 47303 128 8000]
  rw [slice_join proofBytes 47431 32 7968]
  rw [slice_join proofBytes 47463 96 7872]
  rw [slice_join proofBytes 47559 128 7744]
  rw [slice_join proofBytes 47687 128 7616]
  rw [slice_join proofBytes 47815 128 7488]
  rw [slice_join proofBytes 47943 128 7360]
  rw [slice_join proofBytes 48071 128 7232]
  rw [slice_join proofBytes 48199 128 7104]
  rw [slice_join proofBytes 48327 128 6976]
  rw [slice_join proofBytes 48455 32 6944]
  rw [slice_join proofBytes 48487 96 6848]
  rw [slice_join proofBytes 48583 128 6720]
  rw [slice_join proofBytes 48711 128 6592]
  rw [slice_join proofBytes 48839 128 6464]
  rw [slice_join proofBytes 48967 128 6336]
  rw [slice_join proofBytes 49095 128 6208]
  rw [slice_join proofBytes 49223 128 6080]
  rw [slice_join proofBytes 49351 128 5952]
  rw [slice_join proofBytes 49479 32 5920]
  rw [slice_join proofBytes 49511 96 5824]
  rw [slice_join proofBytes 49607 128 5696]
  rw [slice_join proofBytes 49735 128 5568]
  rw [slice_join proofBytes 49863 128 5440]
  rw [slice_join proofBytes 49991 128 5312]
  rw [slice_join proofBytes 50119 128 5184]
  rw [slice_join proofBytes 50247 128 5056]
  rw [slice_join proofBytes 50375 128 4928]
  rw [slice_join proofBytes 50503 32 4896]
  rw [slice_join proofBytes 50535 96 4800]
  rw [slice_join proofBytes 50631 128 4672]
  rw [slice_join proofBytes 50759 128 4544]
  rw [slice_join proofBytes 50887 128 4416]
  rw [slice_join proofBytes 51015 128 4288]
  rw [slice_join proofBytes 51143 128 4160]
  rw [slice_join proofBytes 51271 128 4032]
  rw [slice_join proofBytes 51399 128 3904]
  rw [slice_join proofBytes 51527 32 3872]
  rw [slice_join proofBytes 51559 96 3776]
  rw [slice_join proofBytes 51655 128 3648]
  rw [slice_join proofBytes 51783 128 3520]
  rw [slice_join proofBytes 51911 128 3392]
  rw [slice_join proofBytes 52039 128 3264]
  rw [slice_join proofBytes 52167 128 3136]
  rw [slice_join proofBytes 52295 128 3008]
  rw [slice_join proofBytes 52423 128 2880]
  rw [slice_join proofBytes 52551 32 2848]
  rw [slice_join proofBytes 52583 96 2752]
  rw [slice_join proofBytes 52679 128 2624]
  rw [slice_join proofBytes 52807 128 2496]
  rw [slice_join proofBytes 52935 128 2368]
  rw [slice_join proofBytes 53063 128 2240]
  rw [slice_join proofBytes 53191 128 2112]
  rw [slice_join proofBytes 53319 128 1984]
  rw [slice_join proofBytes 53447 128 1856]
  rw [slice_join proofBytes 53575 32 1824]
  rw [slice_join proofBytes 53607 96 1728]
  rw [slice_join proofBytes 53703 128 1600]
  rw [slice_join proofBytes 53831 128 1472]
  rw [slice_join proofBytes 53959 128 1344]
  rw [slice_join proofBytes 54087 128 1216]
  rw [slice_join proofBytes 54215 128 1088]
  rw [slice_join proofBytes 54343 128 960]
  rw [slice_join proofBytes 54471 128 832]
  rw [slice_join proofBytes 54599 32 800]
  rw [slice_join proofBytes 54631 96 704]
  rw [slice_join proofBytes 54727 128 576]
  rw [slice_join proofBytes 54855 128 448]
  rw [slice_join proofBytes 54983 128 320]
  rw [slice_join proofBytes 55111 128 192]
  rw [slice_join proofBytes 55239 128 64]
  rw [tree2Piece0_read, tree2Piece1_read, tree2Piece2_read, tree2Piece3_read, tree2Piece4_read, tree2Piece5_read, tree2Piece6_read, tree2Piece7_read, tree2Piece8_read, tree2Piece9_read, tree2Piece10_read, tree2Piece11_read, tree2Piece12_read, tree2Piece13_read, tree2Piece14_read, tree2Piece15_read, tree2Piece16_read, tree2Piece17_read, tree2Piece18_read, tree2Piece19_read, tree2Piece20_read, tree2Piece21_read, tree2Piece22_read, tree2Piece23_read, tree2Piece24_read, tree2Piece25_read, tree2Piece26_read, tree2Piece27_read, tree2Piece28_read, tree2Piece29_read, tree2Piece30_read, tree2Piece31_read, tree2Piece32_read, tree2Piece33_read, tree2Piece34_read, tree2Piece35_read, tree2Piece36_read, tree2Piece37_read, tree2Piece38_read, tree2Piece39_read, tree2Piece40_read, tree2Piece41_read, tree2Piece42_read, tree2Piece43_read, tree2Piece44_read, tree2Piece45_read, tree2Piece46_read, tree2Piece47_read, tree2Piece48_read, tree2Piece49_read, tree2Piece50_read, tree2Piece51_read, tree2Piece52_read, tree2Piece53_read, tree2Piece54_read, tree2Piece55_read, tree2Piece56_read, tree2Piece57_read, tree2Piece58_read, tree2Piece59_read, tree2Piece60_read, tree2Piece61_read, tree2Piece62_read, tree2Piece63_read, tree2Piece64_read, tree2Piece65_read, tree2Piece66_read, tree2Piece67_read, tree2Piece68_read, tree2Piece69_read, tree2Piece70_read, tree2Piece71_read]
  change _ = tree2Padded000
  rw [tree2Padded_chain]
  simp only [List.append_assoc, List.append_nil]
#print axioms tree2Slot_read
end AspisRefine.Pinned
