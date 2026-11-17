import AspisPinnedSegmentReads
import AspisPinnedTree0Data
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
def tree0Piece0 : Bytes := tree0Word000 ++ List.replicate 0 0
theorem tree0Piece0_read : slice proofBytes 28359 32 = tree0Piece0 := by
  rw [← slice_slice proofBytes 28359 32 0 32 (by omega), segmentRead033]
  simp only [slice, segment033, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece1 : Bytes := tree0Word001 ++ tree0Word002 ++ tree0Word003 ++ List.replicate 0 0
theorem tree0Piece1_read : slice proofBytes 28391 96 = tree0Piece1 := by
  rw [← slice_slice proofBytes 28391 672 0 96 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece2 : Bytes := tree0Word004 ++ tree0Word005 ++ tree0Word006 ++ tree0Word007 ++ List.replicate 0 0
theorem tree0Piece2_read : slice proofBytes 28487 128 = tree0Piece2 := by
  rw [← slice_slice proofBytes 28391 672 96 128 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece3 : Bytes := tree0Word008 ++ tree0Word009 ++ tree0Word010 ++ tree0Word011 ++ List.replicate 0 0
theorem tree0Piece3_read : slice proofBytes 28615 128 = tree0Piece3 := by
  rw [← slice_slice proofBytes 28391 672 224 128 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece4 : Bytes := tree0Word012 ++ tree0Word013 ++ tree0Word014 ++ tree0Word015 ++ List.replicate 0 0
theorem tree0Piece4_read : slice proofBytes 28743 128 = tree0Piece4 := by
  rw [← slice_slice proofBytes 28391 672 352 128 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece5 : Bytes := tree0Word016 ++ tree0Word017 ++ tree0Word018 ++ tree0Word019 ++ List.replicate 0 0
theorem tree0Piece5_read : slice proofBytes 28871 128 = tree0Piece5 := by
  rw [← slice_slice proofBytes 28391 672 480 128 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece6 : Bytes := tree0Word020 ++ tree0Word021 ++ List.replicate 0 0
theorem tree0Piece6_read : slice proofBytes 28999 64 = tree0Piece6 := by
  rw [← slice_slice proofBytes 28391 672 608 64 (by omega), segmentRead034]
  simp only [slice, segment034, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece7 : Bytes := tree0Word022 ++ List.replicate 0 0
theorem tree0Piece7_read : slice proofBytes 29063 32 = tree0Piece7 := by
  rw [← slice_slice proofBytes 29063 32 0 32 (by omega), segmentRead035]
  simp only [slice, segment035, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece8 : Bytes := tree0Word023 ++ List.replicate 0 0
theorem tree0Piece8_read : slice proofBytes 29095 32 = tree0Piece8 := by
  rw [← slice_slice proofBytes 29095 672 0 32 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece9 : Bytes := tree0Word024 ++ tree0Word025 ++ tree0Word026 ++ tree0Word027 ++ List.replicate 0 0
theorem tree0Piece9_read : slice proofBytes 29127 128 = tree0Piece9 := by
  rw [← slice_slice proofBytes 29095 672 32 128 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece10 : Bytes := tree0Word028 ++ tree0Word029 ++ tree0Word030 ++ tree0Word031 ++ List.replicate 0 0
theorem tree0Piece10_read : slice proofBytes 29255 128 = tree0Piece10 := by
  rw [← slice_slice proofBytes 29095 672 160 128 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece11 : Bytes := tree0Word032 ++ tree0Word033 ++ tree0Word034 ++ tree0Word035 ++ List.replicate 0 0
theorem tree0Piece11_read : slice proofBytes 29383 128 = tree0Piece11 := by
  rw [← slice_slice proofBytes 29095 672 288 128 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece12 : Bytes := tree0Word036 ++ tree0Word037 ++ tree0Word038 ++ tree0Word039 ++ List.replicate 0 0
theorem tree0Piece12_read : slice proofBytes 29511 128 = tree0Piece12 := by
  rw [← slice_slice proofBytes 29095 672 416 128 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece13 : Bytes := tree0Word040 ++ tree0Word041 ++ tree0Word042 ++ tree0Word043 ++ List.replicate 0 0
theorem tree0Piece13_read : slice proofBytes 29639 128 = tree0Piece13 := by
  rw [← slice_slice proofBytes 29095 672 544 128 (by omega), segmentRead036]
  simp only [slice, segment036, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece14 : Bytes := tree0Word044 ++ List.replicate 0 0
theorem tree0Piece14_read : slice proofBytes 29767 32 = tree0Piece14 := by
  rw [← slice_slice proofBytes 29767 32 0 32 (by omega), segmentRead037]
  simp only [slice, segment037, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece15 : Bytes := tree0Word045 ++ tree0Word046 ++ tree0Word047 ++ List.replicate 0 0
theorem tree0Piece15_read : slice proofBytes 29799 96 = tree0Piece15 := by
  rw [← slice_slice proofBytes 29799 672 0 96 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece16 : Bytes := tree0Word048 ++ tree0Word049 ++ tree0Word050 ++ tree0Word051 ++ List.replicate 0 0
theorem tree0Piece16_read : slice proofBytes 29895 128 = tree0Piece16 := by
  rw [← slice_slice proofBytes 29799 672 96 128 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece17 : Bytes := tree0Word052 ++ tree0Word053 ++ tree0Word054 ++ tree0Word055 ++ List.replicate 0 0
theorem tree0Piece17_read : slice proofBytes 30023 128 = tree0Piece17 := by
  rw [← slice_slice proofBytes 29799 672 224 128 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece18 : Bytes := tree0Word056 ++ tree0Word057 ++ tree0Word058 ++ tree0Word059 ++ List.replicate 0 0
theorem tree0Piece18_read : slice proofBytes 30151 128 = tree0Piece18 := by
  rw [← slice_slice proofBytes 29799 672 352 128 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece19 : Bytes := tree0Word060 ++ tree0Word061 ++ tree0Word062 ++ tree0Word063 ++ List.replicate 0 0
theorem tree0Piece19_read : slice proofBytes 30279 128 = tree0Piece19 := by
  rw [← slice_slice proofBytes 29799 672 480 128 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece20 : Bytes := tree0Word064 ++ tree0Word065 ++ List.replicate 0 0
theorem tree0Piece20_read : slice proofBytes 30407 64 = tree0Piece20 := by
  rw [← slice_slice proofBytes 29799 672 608 64 (by omega), segmentRead038]
  simp only [slice, segment038, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece21 : Bytes := tree0Word066 ++ List.replicate 0 0
theorem tree0Piece21_read : slice proofBytes 30471 32 = tree0Piece21 := by
  rw [← slice_slice proofBytes 30471 32 0 32 (by omega), segmentRead039]
  simp only [slice, segment039, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece22 : Bytes := tree0Word067 ++ List.replicate 0 0
theorem tree0Piece22_read : slice proofBytes 30503 32 = tree0Piece22 := by
  rw [← slice_slice proofBytes 30503 672 0 32 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece23 : Bytes := tree0Word068 ++ tree0Word069 ++ tree0Word070 ++ tree0Word071 ++ List.replicate 0 0
theorem tree0Piece23_read : slice proofBytes 30535 128 = tree0Piece23 := by
  rw [← slice_slice proofBytes 30503 672 32 128 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece24 : Bytes := tree0Word072 ++ tree0Word073 ++ tree0Word074 ++ tree0Word075 ++ List.replicate 0 0
theorem tree0Piece24_read : slice proofBytes 30663 128 = tree0Piece24 := by
  rw [← slice_slice proofBytes 30503 672 160 128 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece25 : Bytes := tree0Word076 ++ tree0Word077 ++ tree0Word078 ++ tree0Word079 ++ List.replicate 0 0
theorem tree0Piece25_read : slice proofBytes 30791 128 = tree0Piece25 := by
  rw [← slice_slice proofBytes 30503 672 288 128 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece26 : Bytes := tree0Word080 ++ tree0Word081 ++ tree0Word082 ++ tree0Word083 ++ List.replicate 0 0
theorem tree0Piece26_read : slice proofBytes 30919 128 = tree0Piece26 := by
  rw [← slice_slice proofBytes 30503 672 416 128 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece27 : Bytes := tree0Word084 ++ tree0Word085 ++ tree0Word086 ++ tree0Word087 ++ List.replicate 0 0
theorem tree0Piece27_read : slice proofBytes 31047 128 = tree0Piece27 := by
  rw [← slice_slice proofBytes 30503 672 544 128 (by omega), segmentRead040]
  simp only [slice, segment040, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece28 : Bytes := tree0Word088 ++ List.replicate 0 0
theorem tree0Piece28_read : slice proofBytes 31175 32 = tree0Piece28 := by
  rw [← slice_slice proofBytes 31175 32 0 32 (by omega), segmentRead041]
  simp only [slice, segment041, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece29 : Bytes := tree0Word089 ++ tree0Word090 ++ tree0Word091 ++ List.replicate 0 0
theorem tree0Piece29_read : slice proofBytes 31207 96 = tree0Piece29 := by
  rw [← slice_slice proofBytes 31207 672 0 96 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece30 : Bytes := tree0Word092 ++ tree0Word093 ++ tree0Word094 ++ tree0Word095 ++ List.replicate 0 0
theorem tree0Piece30_read : slice proofBytes 31303 128 = tree0Piece30 := by
  rw [← slice_slice proofBytes 31207 672 96 128 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece31 : Bytes := tree0Word096 ++ tree0Word097 ++ tree0Word098 ++ tree0Word099 ++ List.replicate 0 0
theorem tree0Piece31_read : slice proofBytes 31431 128 = tree0Piece31 := by
  rw [← slice_slice proofBytes 31207 672 224 128 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece32 : Bytes := tree0Word100 ++ tree0Word101 ++ tree0Word102 ++ tree0Word103 ++ List.replicate 0 0
theorem tree0Piece32_read : slice proofBytes 31559 128 = tree0Piece32 := by
  rw [← slice_slice proofBytes 31207 672 352 128 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece33 : Bytes := tree0Word104 ++ tree0Word105 ++ tree0Word106 ++ tree0Word107 ++ List.replicate 0 0
theorem tree0Piece33_read : slice proofBytes 31687 128 = tree0Piece33 := by
  rw [← slice_slice proofBytes 31207 672 480 128 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece34 : Bytes := tree0Word108 ++ tree0Word109 ++ List.replicate 0 0
theorem tree0Piece34_read : slice proofBytes 31815 64 = tree0Piece34 := by
  rw [← slice_slice proofBytes 31207 672 608 64 (by omega), segmentRead042]
  simp only [slice, segment042, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece35 : Bytes := tree0Word110 ++ List.replicate 0 0
theorem tree0Piece35_read : slice proofBytes 31879 32 = tree0Piece35 := by
  rw [← slice_slice proofBytes 31879 32 0 32 (by omega), segmentRead043]
  simp only [slice, segment043, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece36 : Bytes := tree0Word111 ++ List.replicate 0 0
theorem tree0Piece36_read : slice proofBytes 31911 32 = tree0Piece36 := by
  rw [← slice_slice proofBytes 31911 672 0 32 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece37 : Bytes := tree0Word112 ++ tree0Word113 ++ tree0Word114 ++ tree0Word115 ++ List.replicate 0 0
theorem tree0Piece37_read : slice proofBytes 31943 128 = tree0Piece37 := by
  rw [← slice_slice proofBytes 31911 672 32 128 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece38 : Bytes := tree0Word116 ++ tree0Word117 ++ tree0Word118 ++ tree0Word119 ++ List.replicate 0 0
theorem tree0Piece38_read : slice proofBytes 32071 128 = tree0Piece38 := by
  rw [← slice_slice proofBytes 31911 672 160 128 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece39 : Bytes := tree0Word120 ++ tree0Word121 ++ tree0Word122 ++ tree0Word123 ++ List.replicate 0 0
theorem tree0Piece39_read : slice proofBytes 32199 128 = tree0Piece39 := by
  rw [← slice_slice proofBytes 31911 672 288 128 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece40 : Bytes := tree0Word124 ++ tree0Word125 ++ tree0Word126 ++ tree0Word127 ++ List.replicate 0 0
theorem tree0Piece40_read : slice proofBytes 32327 128 = tree0Piece40 := by
  rw [← slice_slice proofBytes 31911 672 416 128 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece41 : Bytes := tree0Word128 ++ tree0Word129 ++ tree0Word130 ++ tree0Word131 ++ List.replicate 0 0
theorem tree0Piece41_read : slice proofBytes 32455 128 = tree0Piece41 := by
  rw [← slice_slice proofBytes 31911 672 544 128 (by omega), segmentRead044]
  simp only [slice, segment044, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece42 : Bytes := tree0Word132 ++ List.replicate 0 0
theorem tree0Piece42_read : slice proofBytes 32583 32 = tree0Piece42 := by
  rw [← slice_slice proofBytes 32583 32 0 32 (by omega), segmentRead045]
  simp only [slice, segment045, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece43 : Bytes := tree0Word133 ++ tree0Word134 ++ tree0Word135 ++ List.replicate 0 0
theorem tree0Piece43_read : slice proofBytes 32615 96 = tree0Piece43 := by
  rw [← slice_slice proofBytes 32615 672 0 96 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece44 : Bytes := tree0Word136 ++ tree0Word137 ++ tree0Word138 ++ tree0Word139 ++ List.replicate 0 0
theorem tree0Piece44_read : slice proofBytes 32711 128 = tree0Piece44 := by
  rw [← slice_slice proofBytes 32615 672 96 128 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece45 : Bytes := tree0Word140 ++ tree0Word141 ++ tree0Word142 ++ tree0Word143 ++ List.replicate 0 0
theorem tree0Piece45_read : slice proofBytes 32839 128 = tree0Piece45 := by
  rw [← slice_slice proofBytes 32615 672 224 128 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece46 : Bytes := tree0Word144 ++ tree0Word145 ++ tree0Word146 ++ tree0Word147 ++ List.replicate 0 0
theorem tree0Piece46_read : slice proofBytes 32967 128 = tree0Piece46 := by
  rw [← slice_slice proofBytes 32615 672 352 128 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece47 : Bytes := tree0Word148 ++ tree0Word149 ++ tree0Word150 ++ tree0Word151 ++ List.replicate 0 0
theorem tree0Piece47_read : slice proofBytes 33095 128 = tree0Piece47 := by
  rw [← slice_slice proofBytes 32615 672 480 128 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece48 : Bytes := tree0Word152 ++ tree0Word153 ++ List.replicate 0 0
theorem tree0Piece48_read : slice proofBytes 33223 64 = tree0Piece48 := by
  rw [← slice_slice proofBytes 32615 672 608 64 (by omega), segmentRead046]
  simp only [slice, segment046, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece49 : Bytes := tree0Word154 ++ List.replicate 0 0
theorem tree0Piece49_read : slice proofBytes 33287 32 = tree0Piece49 := by
  rw [← slice_slice proofBytes 33287 32 0 32 (by omega), segmentRead047]
  simp only [slice, segment047, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece50 : Bytes := tree0Word155 ++ List.replicate 0 0
theorem tree0Piece50_read : slice proofBytes 33319 32 = tree0Piece50 := by
  rw [← slice_slice proofBytes 33319 672 0 32 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece51 : Bytes := tree0Word156 ++ tree0Word157 ++ tree0Word158 ++ tree0Word159 ++ List.replicate 0 0
theorem tree0Piece51_read : slice proofBytes 33351 128 = tree0Piece51 := by
  rw [← slice_slice proofBytes 33319 672 32 128 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece52 : Bytes := tree0Word160 ++ tree0Word161 ++ tree0Word162 ++ tree0Word163 ++ List.replicate 0 0
theorem tree0Piece52_read : slice proofBytes 33479 128 = tree0Piece52 := by
  rw [← slice_slice proofBytes 33319 672 160 128 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece53 : Bytes := tree0Word164 ++ tree0Word165 ++ tree0Word166 ++ tree0Word167 ++ List.replicate 0 0
theorem tree0Piece53_read : slice proofBytes 33607 128 = tree0Piece53 := by
  rw [← slice_slice proofBytes 33319 672 288 128 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece54 : Bytes := tree0Word168 ++ tree0Word169 ++ tree0Word170 ++ tree0Word171 ++ List.replicate 0 0
theorem tree0Piece54_read : slice proofBytes 33735 128 = tree0Piece54 := by
  rw [← slice_slice proofBytes 33319 672 416 128 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece55 : Bytes := tree0Word172 ++ tree0Word173 ++ tree0Word174 ++ tree0Word175 ++ List.replicate 0 0
theorem tree0Piece55_read : slice proofBytes 33863 128 = tree0Piece55 := by
  rw [← slice_slice proofBytes 33319 672 544 128 (by omega), segmentRead048]
  simp only [slice, segment048, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece56 : Bytes := tree0Word176 ++ List.replicate 0 0
theorem tree0Piece56_read : slice proofBytes 33991 32 = tree0Piece56 := by
  rw [← slice_slice proofBytes 33991 32 0 32 (by omega), segmentRead049]
  simp only [slice, segment049, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece57 : Bytes := tree0Word177 ++ tree0Word178 ++ tree0Word179 ++ List.replicate 0 0
theorem tree0Piece57_read : slice proofBytes 34023 96 = tree0Piece57 := by
  rw [← slice_slice proofBytes 34023 672 0 96 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece58 : Bytes := tree0Word180 ++ tree0Word181 ++ tree0Word182 ++ tree0Word183 ++ List.replicate 0 0
theorem tree0Piece58_read : slice proofBytes 34119 128 = tree0Piece58 := by
  rw [← slice_slice proofBytes 34023 672 96 128 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece59 : Bytes := tree0Word184 ++ tree0Word185 ++ tree0Word186 ++ tree0Word187 ++ List.replicate 0 0
theorem tree0Piece59_read : slice proofBytes 34247 128 = tree0Piece59 := by
  rw [← slice_slice proofBytes 34023 672 224 128 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece60 : Bytes := tree0Word188 ++ tree0Word189 ++ tree0Word190 ++ tree0Word191 ++ List.replicate 0 0
theorem tree0Piece60_read : slice proofBytes 34375 128 = tree0Piece60 := by
  rw [← slice_slice proofBytes 34023 672 352 128 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece61 : Bytes := tree0Word192 ++ tree0Word193 ++ tree0Word194 ++ tree0Word195 ++ List.replicate 0 0
theorem tree0Piece61_read : slice proofBytes 34503 128 = tree0Piece61 := by
  rw [← slice_slice proofBytes 34023 672 480 128 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece62 : Bytes := tree0Word196 ++ tree0Word197 ++ List.replicate 0 0
theorem tree0Piece62_read : slice proofBytes 34631 64 = tree0Piece62 := by
  rw [← slice_slice proofBytes 34023 672 608 64 (by omega), segmentRead050]
  simp only [slice, segment050, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece63 : Bytes := tree0Word198 ++ List.replicate 0 0
theorem tree0Piece63_read : slice proofBytes 34695 32 = tree0Piece63 := by
  rw [← slice_slice proofBytes 34695 32 0 32 (by omega), segmentRead051]
  simp only [slice, segment051, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece64 : Bytes := tree0Word199 ++ List.replicate 0 0
theorem tree0Piece64_read : slice proofBytes 34727 32 = tree0Piece64 := by
  rw [← slice_slice proofBytes 34727 608 0 32 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece65 : Bytes := tree0Word200 ++ tree0Word201 ++ tree0Word202 ++ tree0Word203 ++ List.replicate 0 0
theorem tree0Piece65_read : slice proofBytes 34759 128 = tree0Piece65 := by
  rw [← slice_slice proofBytes 34727 608 32 128 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece66 : Bytes := tree0Word204 ++ tree0Word205 ++ tree0Word206 ++ tree0Word207 ++ List.replicate 0 0
theorem tree0Piece66_read : slice proofBytes 34887 128 = tree0Piece66 := by
  rw [← slice_slice proofBytes 34727 608 160 128 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece67 : Bytes := tree0Word208 ++ tree0Word209 ++ tree0Word210 ++ tree0Word211 ++ List.replicate 0 0
theorem tree0Piece67_read : slice proofBytes 35015 128 = tree0Piece67 := by
  rw [← slice_slice proofBytes 34727 608 288 128 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece68 : Bytes := tree0Word212 ++ tree0Word213 ++ tree0Word214 ++ tree0Word215 ++ List.replicate 0 0
theorem tree0Piece68_read : slice proofBytes 35143 128 = tree0Piece68 := by
  rw [← slice_slice proofBytes 34727 608 416 128 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece69 : Bytes := tree0Word216 ++ tree0Word217 ++ List.replicate 0 0
theorem tree0Piece69_read : slice proofBytes 35271 64 = tree0Piece69 := by
  rw [← slice_slice proofBytes 34727 608 544 64 (by omega), segmentRead052]
  simp only [slice, segment052, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece70 : Bytes := tree0Word218 ++ List.replicate 0 0
theorem tree0Piece70_read : slice proofBytes 35335 32 = tree0Piece70 := by
  rw [← slice_slice proofBytes 35335 32 0 32 (by omega), segmentRead053]
  simp only [slice, segment053, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece71 : Bytes := tree0Word219 ++ List.replicate 0 0
theorem tree0Piece71_read : slice proofBytes 35367 32 = tree0Piece71 := by
  rw [← slice_slice proofBytes 35367 640 0 32 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece72 : Bytes := tree0Word220 ++ tree0Word221 ++ tree0Word222 ++ tree0Word223 ++ List.replicate 0 0
theorem tree0Piece72_read : slice proofBytes 35399 128 = tree0Piece72 := by
  rw [← slice_slice proofBytes 35367 640 32 128 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece73 : Bytes := tree0Word224 ++ tree0Word225 ++ tree0Word226 ++ tree0Word227 ++ List.replicate 0 0
theorem tree0Piece73_read : slice proofBytes 35527 128 = tree0Piece73 := by
  rw [← slice_slice proofBytes 35367 640 160 128 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece74 : Bytes := tree0Word228 ++ tree0Word229 ++ tree0Word230 ++ tree0Word231 ++ List.replicate 0 0
theorem tree0Piece74_read : slice proofBytes 35655 128 = tree0Piece74 := by
  rw [← slice_slice proofBytes 35367 640 288 128 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece75 : Bytes := tree0Word232 ++ tree0Word233 ++ tree0Word234 ++ tree0Word235 ++ List.replicate 0 0
theorem tree0Piece75_read : slice proofBytes 35783 128 = tree0Piece75 := by
  rw [← slice_slice proofBytes 35367 640 416 128 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece76 : Bytes := tree0Word236 ++ tree0Word237 ++ tree0Word238 ++ List.replicate 0 0
theorem tree0Piece76_read : slice proofBytes 35911 96 = tree0Piece76 := by
  rw [← slice_slice proofBytes 35367 640 544 96 (by omega), segmentRead054]
  simp only [slice, segment054, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece77 : Bytes := tree0Word239 ++ List.replicate 0 0
theorem tree0Piece77_read : slice proofBytes 36007 32 = tree0Piece77 := by
  rw [← slice_slice proofBytes 36007 32 0 32 (by omega), segmentRead055]
  simp only [slice, segment055, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece78 : Bytes := tree0Word240 ++ tree0Word241 ++ tree0Word242 ++ tree0Word243 ++ List.replicate 0 0
theorem tree0Piece78_read : slice proofBytes 36039 128 = tree0Piece78 := by
  rw [← slice_slice proofBytes 36039 576 0 128 (by omega), segmentRead056]
  simp only [slice, segment056, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece79 : Bytes := tree0Word244 ++ tree0Word245 ++ tree0Word246 ++ tree0Word247 ++ List.replicate 0 0
theorem tree0Piece79_read : slice proofBytes 36167 128 = tree0Piece79 := by
  rw [← slice_slice proofBytes 36039 576 128 128 (by omega), segmentRead056]
  simp only [slice, segment056, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece80 : Bytes := tree0Word248 ++ tree0Word249 ++ tree0Word250 ++ tree0Word251 ++ List.replicate 0 0
theorem tree0Piece80_read : slice proofBytes 36295 128 = tree0Piece80 := by
  rw [← slice_slice proofBytes 36039 576 256 128 (by omega), segmentRead056]
  simp only [slice, segment056, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece81 : Bytes := tree0Word252 ++ tree0Word253 ++ tree0Word254 ++ tree0Word255 ++ List.replicate 0 0
theorem tree0Piece81_read : slice proofBytes 36423 128 = tree0Piece81 := by
  rw [← slice_slice proofBytes 36039 576 384 128 (by omega), segmentRead056]
  simp only [slice, segment056, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece82 : Bytes := tree0Word256 ++ tree0Word257 ++ List.replicate 0 0
theorem tree0Piece82_read : slice proofBytes 36551 64 = tree0Piece82 := by
  rw [← slice_slice proofBytes 36039 576 512 64 (by omega), segmentRead056]
  simp only [slice, segment056, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece83 : Bytes := tree0Word258 ++ List.replicate 0 0
theorem tree0Piece83_read : slice proofBytes 36615 32 = tree0Piece83 := by
  rw [← slice_slice proofBytes 36615 32 0 32 (by omega), segmentRead057]
  simp only [slice, segment057, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece84 : Bytes := tree0Word259 ++ List.replicate 0 0
theorem tree0Piece84_read : slice proofBytes 36647 32 = tree0Piece84 := by
  rw [← slice_slice proofBytes 36647 544 0 32 (by omega), segmentRead058]
  simp only [slice, segment058, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece85 : Bytes := tree0Word260 ++ tree0Word261 ++ tree0Word262 ++ tree0Word263 ++ List.replicate 0 0
theorem tree0Piece85_read : slice proofBytes 36679 128 = tree0Piece85 := by
  rw [← slice_slice proofBytes 36647 544 32 128 (by omega), segmentRead058]
  simp only [slice, segment058, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece86 : Bytes := tree0Word264 ++ tree0Word265 ++ tree0Word266 ++ tree0Word267 ++ List.replicate 0 0
theorem tree0Piece86_read : slice proofBytes 36807 128 = tree0Piece86 := by
  rw [← slice_slice proofBytes 36647 544 160 128 (by omega), segmentRead058]
  simp only [slice, segment058, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece87 : Bytes := tree0Word268 ++ tree0Word269 ++ tree0Word270 ++ tree0Word271 ++ List.replicate 0 0
theorem tree0Piece87_read : slice proofBytes 36935 128 = tree0Piece87 := by
  rw [← slice_slice proofBytes 36647 544 288 128 (by omega), segmentRead058]
  simp only [slice, segment058, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece88 : Bytes := tree0Word272 ++ tree0Word273 ++ tree0Word274 ++ tree0Word275 ++ List.replicate 0 0
theorem tree0Piece88_read : slice proofBytes 37063 128 = tree0Piece88 := by
  rw [← slice_slice proofBytes 36647 544 416 128 (by omega), segmentRead058]
  simp only [slice, segment058, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece89 : Bytes := tree0Word276 ++ List.replicate 0 0
theorem tree0Piece89_read : slice proofBytes 37191 32 = tree0Piece89 := by
  rw [← slice_slice proofBytes 37191 32 0 32 (by omega), segmentRead059]
  simp only [slice, segment059, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece90 : Bytes := tree0Word277 ++ tree0Word278 ++ tree0Word279 ++ List.replicate 0 0
theorem tree0Piece90_read : slice proofBytes 37223 96 = tree0Piece90 := by
  rw [← slice_slice proofBytes 37223 1024 0 96 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece91 : Bytes := tree0Word280 ++ tree0Word281 ++ tree0Word282 ++ tree0Word283 ++ List.replicate 0 0
theorem tree0Piece91_read : slice proofBytes 37319 128 = tree0Piece91 := by
  rw [← slice_slice proofBytes 37223 1024 96 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece92 : Bytes := tree0Word284 ++ tree0Word285 ++ List.replicate 64 0
theorem tree0Piece92_read : slice proofBytes 37447 128 = tree0Piece92 := by
  rw [← slice_slice proofBytes 37223 1024 224 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece93 : Bytes := List.replicate 128 0
theorem tree0Piece93_read : slice proofBytes 37575 128 = tree0Piece93 := by
  rw [← slice_slice proofBytes 37223 1024 352 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
def tree0Piece94 : Bytes := List.replicate 128 0
theorem tree0Piece94_read : slice proofBytes 37703 128 = tree0Piece94 := by
  rw [← slice_slice proofBytes 37223 1024 480 128 (by omega), segmentRead060]
  simp only [slice, segment060, List.drop_append, List.take_append, take_octets, drop_octets, nil_octets, octets_length, List.length_append, List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero, List.drop_nil, List.take_succ_cons, List.take_zero, List.take_nil, List.nil_append, List.append_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] <;> rfl
attribute [local irreducible] tree0Word000 tree0Word001 tree0Word002 tree0Word003 tree0Word004 tree0Word005 tree0Word006 tree0Word007 tree0Word008 tree0Word009 tree0Word010 tree0Word011 tree0Word012 tree0Word013 tree0Word014 tree0Word015 tree0Word016 tree0Word017 tree0Word018 tree0Word019 tree0Word020 tree0Word021 tree0Word022 tree0Word023 tree0Word024 tree0Word025 tree0Word026 tree0Word027 tree0Word028 tree0Word029 tree0Word030 tree0Word031 tree0Word032 tree0Word033 tree0Word034 tree0Word035 tree0Word036 tree0Word037 tree0Word038 tree0Word039 tree0Word040 tree0Word041 tree0Word042 tree0Word043 tree0Word044 tree0Word045 tree0Word046 tree0Word047 tree0Word048 tree0Word049 tree0Word050 tree0Word051 tree0Word052 tree0Word053 tree0Word054 tree0Word055 tree0Word056 tree0Word057 tree0Word058 tree0Word059 tree0Word060 tree0Word061 tree0Word062 tree0Word063 tree0Word064 tree0Word065 tree0Word066 tree0Word067 tree0Word068 tree0Word069 tree0Word070 tree0Word071 tree0Word072 tree0Word073 tree0Word074 tree0Word075 tree0Word076 tree0Word077 tree0Word078 tree0Word079 tree0Word080 tree0Word081 tree0Word082 tree0Word083 tree0Word084 tree0Word085 tree0Word086 tree0Word087 tree0Word088 tree0Word089 tree0Word090 tree0Word091 tree0Word092 tree0Word093 tree0Word094 tree0Word095 tree0Word096 tree0Word097 tree0Word098 tree0Word099 tree0Word100 tree0Word101 tree0Word102 tree0Word103 tree0Word104 tree0Word105 tree0Word106 tree0Word107 tree0Word108 tree0Word109 tree0Word110 tree0Word111 tree0Word112 tree0Word113 tree0Word114 tree0Word115 tree0Word116 tree0Word117 tree0Word118 tree0Word119 tree0Word120 tree0Word121 tree0Word122 tree0Word123 tree0Word124 tree0Word125 tree0Word126 tree0Word127 tree0Word128 tree0Word129 tree0Word130 tree0Word131 tree0Word132 tree0Word133 tree0Word134 tree0Word135 tree0Word136 tree0Word137 tree0Word138 tree0Word139 tree0Word140 tree0Word141 tree0Word142 tree0Word143 tree0Word144 tree0Word145 tree0Word146 tree0Word147 tree0Word148 tree0Word149 tree0Word150 tree0Word151 tree0Word152 tree0Word153 tree0Word154 tree0Word155 tree0Word156 tree0Word157 tree0Word158 tree0Word159 tree0Word160 tree0Word161 tree0Word162 tree0Word163 tree0Word164 tree0Word165 tree0Word166 tree0Word167 tree0Word168 tree0Word169 tree0Word170 tree0Word171 tree0Word172 tree0Word173 tree0Word174 tree0Word175 tree0Word176 tree0Word177 tree0Word178 tree0Word179 tree0Word180 tree0Word181 tree0Word182 tree0Word183 tree0Word184 tree0Word185 tree0Word186 tree0Word187 tree0Word188 tree0Word189 tree0Word190 tree0Word191 tree0Word192 tree0Word193 tree0Word194 tree0Word195 tree0Word196 tree0Word197 tree0Word198 tree0Word199 tree0Word200 tree0Word201 tree0Word202 tree0Word203 tree0Word204 tree0Word205 tree0Word206 tree0Word207 tree0Word208 tree0Word209 tree0Word210 tree0Word211 tree0Word212 tree0Word213 tree0Word214 tree0Word215 tree0Word216 tree0Word217 tree0Word218 tree0Word219 tree0Word220 tree0Word221 tree0Word222 tree0Word223 tree0Word224 tree0Word225 tree0Word226 tree0Word227 tree0Word228 tree0Word229 tree0Word230 tree0Word231 tree0Word232 tree0Word233 tree0Word234 tree0Word235 tree0Word236 tree0Word237 tree0Word238 tree0Word239 tree0Word240 tree0Word241 tree0Word242 tree0Word243 tree0Word244 tree0Word245 tree0Word246 tree0Word247 tree0Word248 tree0Word249 tree0Word250 tree0Word251 tree0Word252 tree0Word253 tree0Word254 tree0Word255 tree0Word256 tree0Word257 tree0Word258 tree0Word259 tree0Word260 tree0Word261 tree0Word262 tree0Word263 tree0Word264 tree0Word265 tree0Word266 tree0Word267 tree0Word268 tree0Word269 tree0Word270 tree0Word271 tree0Word272 tree0Word273 tree0Word274 tree0Word275 tree0Word276 tree0Word277 tree0Word278 tree0Word279 tree0Word280 tree0Word281 tree0Word282 tree0Word283 tree0Word284 tree0Word285 tree0Piece0 tree0Piece1 tree0Piece2 tree0Piece3 tree0Piece4 tree0Piece5 tree0Piece6 tree0Piece7 tree0Piece8 tree0Piece9 tree0Piece10 tree0Piece11 tree0Piece12 tree0Piece13 tree0Piece14 tree0Piece15 tree0Piece16 tree0Piece17 tree0Piece18 tree0Piece19 tree0Piece20 tree0Piece21 tree0Piece22 tree0Piece23 tree0Piece24 tree0Piece25 tree0Piece26 tree0Piece27 tree0Piece28 tree0Piece29 tree0Piece30 tree0Piece31 tree0Piece32 tree0Piece33 tree0Piece34 tree0Piece35 tree0Piece36 tree0Piece37 tree0Piece38 tree0Piece39 tree0Piece40 tree0Piece41 tree0Piece42 tree0Piece43 tree0Piece44 tree0Piece45 tree0Piece46 tree0Piece47 tree0Piece48 tree0Piece49 tree0Piece50 tree0Piece51 tree0Piece52 tree0Piece53 tree0Piece54 tree0Piece55 tree0Piece56 tree0Piece57 tree0Piece58 tree0Piece59 tree0Piece60 tree0Piece61 tree0Piece62 tree0Piece63 tree0Piece64 tree0Piece65 tree0Piece66 tree0Piece67 tree0Piece68 tree0Piece69 tree0Piece70 tree0Piece71 tree0Piece72 tree0Piece73 tree0Piece74 tree0Piece75 tree0Piece76 tree0Piece77 tree0Piece78 tree0Piece79 tree0Piece80 tree0Piece81 tree0Piece82 tree0Piece83 tree0Piece84 tree0Piece85 tree0Piece86 tree0Piece87 tree0Piece88 tree0Piece89 tree0Piece90 tree0Piece91 tree0Piece92 tree0Piece93 tree0Piece94
def tree0Padded000 : Bytes := tree0Tail000 ++ List.replicate 320 0
def tree0Padded001 : Bytes := tree0Tail001 ++ List.replicate 320 0
def tree0Padded004 : Bytes := tree0Tail004 ++ List.replicate 320 0
def tree0Padded008 : Bytes := tree0Tail008 ++ List.replicate 320 0
def tree0Padded012 : Bytes := tree0Tail012 ++ List.replicate 320 0
def tree0Padded016 : Bytes := tree0Tail016 ++ List.replicate 320 0
def tree0Padded020 : Bytes := tree0Tail020 ++ List.replicate 320 0
def tree0Padded022 : Bytes := tree0Tail022 ++ List.replicate 320 0
def tree0Padded023 : Bytes := tree0Tail023 ++ List.replicate 320 0
def tree0Padded024 : Bytes := tree0Tail024 ++ List.replicate 320 0
def tree0Padded028 : Bytes := tree0Tail028 ++ List.replicate 320 0
def tree0Padded032 : Bytes := tree0Tail032 ++ List.replicate 320 0
def tree0Padded036 : Bytes := tree0Tail036 ++ List.replicate 320 0
def tree0Padded040 : Bytes := tree0Tail040 ++ List.replicate 320 0
def tree0Padded044 : Bytes := tree0Tail044 ++ List.replicate 320 0
def tree0Padded045 : Bytes := tree0Tail045 ++ List.replicate 320 0
def tree0Padded048 : Bytes := tree0Tail048 ++ List.replicate 320 0
def tree0Padded052 : Bytes := tree0Tail052 ++ List.replicate 320 0
def tree0Padded056 : Bytes := tree0Tail056 ++ List.replicate 320 0
def tree0Padded060 : Bytes := tree0Tail060 ++ List.replicate 320 0
def tree0Padded064 : Bytes := tree0Tail064 ++ List.replicate 320 0
def tree0Padded066 : Bytes := tree0Tail066 ++ List.replicate 320 0
def tree0Padded067 : Bytes := tree0Tail067 ++ List.replicate 320 0
def tree0Padded068 : Bytes := tree0Tail068 ++ List.replicate 320 0
def tree0Padded072 : Bytes := tree0Tail072 ++ List.replicate 320 0
def tree0Padded076 : Bytes := tree0Tail076 ++ List.replicate 320 0
def tree0Padded080 : Bytes := tree0Tail080 ++ List.replicate 320 0
def tree0Padded084 : Bytes := tree0Tail084 ++ List.replicate 320 0
def tree0Padded088 : Bytes := tree0Tail088 ++ List.replicate 320 0
def tree0Padded089 : Bytes := tree0Tail089 ++ List.replicate 320 0
def tree0Padded092 : Bytes := tree0Tail092 ++ List.replicate 320 0
def tree0Padded096 : Bytes := tree0Tail096 ++ List.replicate 320 0
def tree0Padded100 : Bytes := tree0Tail100 ++ List.replicate 320 0
def tree0Padded104 : Bytes := tree0Tail104 ++ List.replicate 320 0
def tree0Padded108 : Bytes := tree0Tail108 ++ List.replicate 320 0
def tree0Padded110 : Bytes := tree0Tail110 ++ List.replicate 320 0
def tree0Padded111 : Bytes := tree0Tail111 ++ List.replicate 320 0
def tree0Padded112 : Bytes := tree0Tail112 ++ List.replicate 320 0
def tree0Padded116 : Bytes := tree0Tail116 ++ List.replicate 320 0
def tree0Padded120 : Bytes := tree0Tail120 ++ List.replicate 320 0
def tree0Padded124 : Bytes := tree0Tail124 ++ List.replicate 320 0
def tree0Padded128 : Bytes := tree0Tail128 ++ List.replicate 320 0
def tree0Padded132 : Bytes := tree0Tail132 ++ List.replicate 320 0
def tree0Padded133 : Bytes := tree0Tail133 ++ List.replicate 320 0
def tree0Padded136 : Bytes := tree0Tail136 ++ List.replicate 320 0
def tree0Padded140 : Bytes := tree0Tail140 ++ List.replicate 320 0
def tree0Padded144 : Bytes := tree0Tail144 ++ List.replicate 320 0
def tree0Padded148 : Bytes := tree0Tail148 ++ List.replicate 320 0
def tree0Padded152 : Bytes := tree0Tail152 ++ List.replicate 320 0
def tree0Padded154 : Bytes := tree0Tail154 ++ List.replicate 320 0
def tree0Padded155 : Bytes := tree0Tail155 ++ List.replicate 320 0
def tree0Padded156 : Bytes := tree0Tail156 ++ List.replicate 320 0
def tree0Padded160 : Bytes := tree0Tail160 ++ List.replicate 320 0
def tree0Padded164 : Bytes := tree0Tail164 ++ List.replicate 320 0
def tree0Padded168 : Bytes := tree0Tail168 ++ List.replicate 320 0
def tree0Padded172 : Bytes := tree0Tail172 ++ List.replicate 320 0
def tree0Padded176 : Bytes := tree0Tail176 ++ List.replicate 320 0
def tree0Padded177 : Bytes := tree0Tail177 ++ List.replicate 320 0
def tree0Padded180 : Bytes := tree0Tail180 ++ List.replicate 320 0
def tree0Padded184 : Bytes := tree0Tail184 ++ List.replicate 320 0
def tree0Padded188 : Bytes := tree0Tail188 ++ List.replicate 320 0
def tree0Padded192 : Bytes := tree0Tail192 ++ List.replicate 320 0
def tree0Padded196 : Bytes := tree0Tail196 ++ List.replicate 320 0
def tree0Padded198 : Bytes := tree0Tail198 ++ List.replicate 320 0
def tree0Padded199 : Bytes := tree0Tail199 ++ List.replicate 320 0
def tree0Padded200 : Bytes := tree0Tail200 ++ List.replicate 320 0
def tree0Padded204 : Bytes := tree0Tail204 ++ List.replicate 320 0
def tree0Padded208 : Bytes := tree0Tail208 ++ List.replicate 320 0
def tree0Padded212 : Bytes := tree0Tail212 ++ List.replicate 320 0
def tree0Padded216 : Bytes := tree0Tail216 ++ List.replicate 320 0
def tree0Padded218 : Bytes := tree0Tail218 ++ List.replicate 320 0
def tree0Padded219 : Bytes := tree0Tail219 ++ List.replicate 320 0
def tree0Padded220 : Bytes := tree0Tail220 ++ List.replicate 320 0
def tree0Padded224 : Bytes := tree0Tail224 ++ List.replicate 320 0
def tree0Padded228 : Bytes := tree0Tail228 ++ List.replicate 320 0
def tree0Padded232 : Bytes := tree0Tail232 ++ List.replicate 320 0
def tree0Padded236 : Bytes := tree0Tail236 ++ List.replicate 320 0
def tree0Padded239 : Bytes := tree0Tail239 ++ List.replicate 320 0
def tree0Padded240 : Bytes := tree0Tail240 ++ List.replicate 320 0
def tree0Padded244 : Bytes := tree0Tail244 ++ List.replicate 320 0
def tree0Padded248 : Bytes := tree0Tail248 ++ List.replicate 320 0
def tree0Padded252 : Bytes := tree0Tail252 ++ List.replicate 320 0
def tree0Padded256 : Bytes := tree0Tail256 ++ List.replicate 320 0
def tree0Padded258 : Bytes := tree0Tail258 ++ List.replicate 320 0
def tree0Padded259 : Bytes := tree0Tail259 ++ List.replicate 320 0
def tree0Padded260 : Bytes := tree0Tail260 ++ List.replicate 320 0
def tree0Padded264 : Bytes := tree0Tail264 ++ List.replicate 320 0
def tree0Padded268 : Bytes := tree0Tail268 ++ List.replicate 320 0
def tree0Padded272 : Bytes := tree0Tail272 ++ List.replicate 320 0
def tree0Padded276 : Bytes := tree0Tail276 ++ List.replicate 320 0
def tree0Padded277 : Bytes := tree0Tail277 ++ List.replicate 320 0
def tree0Padded280 : Bytes := tree0Tail280 ++ List.replicate 320 0
def tree0Padded284 : Bytes := tree0Tail284 ++ List.replicate 320 0
def tree0Padded288 : Bytes := List.replicate 256 0
def tree0Padded292 : Bytes := List.replicate 128 0
def tree0Padded296 : Bytes := List.replicate 0 0
theorem tree0PaddedStep0 : tree0Padded000 = tree0Piece0 ++ tree0Padded001 := by
  simp only [tree0Padded000, tree0Padded001, tree0Piece0, tree0Tail000, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep1 : tree0Padded001 = tree0Piece1 ++ tree0Padded004 := by
  simp only [tree0Padded001, tree0Padded004, tree0Piece1, tree0Tail001, tree0Tail002, tree0Tail003, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep2 : tree0Padded004 = tree0Piece2 ++ tree0Padded008 := by
  simp only [tree0Padded004, tree0Padded008, tree0Piece2, tree0Tail004, tree0Tail005, tree0Tail006, tree0Tail007, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep3 : tree0Padded008 = tree0Piece3 ++ tree0Padded012 := by
  simp only [tree0Padded008, tree0Padded012, tree0Piece3, tree0Tail008, tree0Tail009, tree0Tail010, tree0Tail011, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep4 : tree0Padded012 = tree0Piece4 ++ tree0Padded016 := by
  simp only [tree0Padded012, tree0Padded016, tree0Piece4, tree0Tail012, tree0Tail013, tree0Tail014, tree0Tail015, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep5 : tree0Padded016 = tree0Piece5 ++ tree0Padded020 := by
  simp only [tree0Padded016, tree0Padded020, tree0Piece5, tree0Tail016, tree0Tail017, tree0Tail018, tree0Tail019, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep6 : tree0Padded020 = tree0Piece6 ++ tree0Padded022 := by
  simp only [tree0Padded020, tree0Padded022, tree0Piece6, tree0Tail020, tree0Tail021, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep7 : tree0Padded022 = tree0Piece7 ++ tree0Padded023 := by
  simp only [tree0Padded022, tree0Padded023, tree0Piece7, tree0Tail022, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep8 : tree0Padded023 = tree0Piece8 ++ tree0Padded024 := by
  simp only [tree0Padded023, tree0Padded024, tree0Piece8, tree0Tail023, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep9 : tree0Padded024 = tree0Piece9 ++ tree0Padded028 := by
  simp only [tree0Padded024, tree0Padded028, tree0Piece9, tree0Tail024, tree0Tail025, tree0Tail026, tree0Tail027, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep10 : tree0Padded028 = tree0Piece10 ++ tree0Padded032 := by
  simp only [tree0Padded028, tree0Padded032, tree0Piece10, tree0Tail028, tree0Tail029, tree0Tail030, tree0Tail031, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep11 : tree0Padded032 = tree0Piece11 ++ tree0Padded036 := by
  simp only [tree0Padded032, tree0Padded036, tree0Piece11, tree0Tail032, tree0Tail033, tree0Tail034, tree0Tail035, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep12 : tree0Padded036 = tree0Piece12 ++ tree0Padded040 := by
  simp only [tree0Padded036, tree0Padded040, tree0Piece12, tree0Tail036, tree0Tail037, tree0Tail038, tree0Tail039, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep13 : tree0Padded040 = tree0Piece13 ++ tree0Padded044 := by
  simp only [tree0Padded040, tree0Padded044, tree0Piece13, tree0Tail040, tree0Tail041, tree0Tail042, tree0Tail043, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep14 : tree0Padded044 = tree0Piece14 ++ tree0Padded045 := by
  simp only [tree0Padded044, tree0Padded045, tree0Piece14, tree0Tail044, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep15 : tree0Padded045 = tree0Piece15 ++ tree0Padded048 := by
  simp only [tree0Padded045, tree0Padded048, tree0Piece15, tree0Tail045, tree0Tail046, tree0Tail047, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep16 : tree0Padded048 = tree0Piece16 ++ tree0Padded052 := by
  simp only [tree0Padded048, tree0Padded052, tree0Piece16, tree0Tail048, tree0Tail049, tree0Tail050, tree0Tail051, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep17 : tree0Padded052 = tree0Piece17 ++ tree0Padded056 := by
  simp only [tree0Padded052, tree0Padded056, tree0Piece17, tree0Tail052, tree0Tail053, tree0Tail054, tree0Tail055, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep18 : tree0Padded056 = tree0Piece18 ++ tree0Padded060 := by
  simp only [tree0Padded056, tree0Padded060, tree0Piece18, tree0Tail056, tree0Tail057, tree0Tail058, tree0Tail059, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep19 : tree0Padded060 = tree0Piece19 ++ tree0Padded064 := by
  simp only [tree0Padded060, tree0Padded064, tree0Piece19, tree0Tail060, tree0Tail061, tree0Tail062, tree0Tail063, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep20 : tree0Padded064 = tree0Piece20 ++ tree0Padded066 := by
  simp only [tree0Padded064, tree0Padded066, tree0Piece20, tree0Tail064, tree0Tail065, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep21 : tree0Padded066 = tree0Piece21 ++ tree0Padded067 := by
  simp only [tree0Padded066, tree0Padded067, tree0Piece21, tree0Tail066, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep22 : tree0Padded067 = tree0Piece22 ++ tree0Padded068 := by
  simp only [tree0Padded067, tree0Padded068, tree0Piece22, tree0Tail067, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep23 : tree0Padded068 = tree0Piece23 ++ tree0Padded072 := by
  simp only [tree0Padded068, tree0Padded072, tree0Piece23, tree0Tail068, tree0Tail069, tree0Tail070, tree0Tail071, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep24 : tree0Padded072 = tree0Piece24 ++ tree0Padded076 := by
  simp only [tree0Padded072, tree0Padded076, tree0Piece24, tree0Tail072, tree0Tail073, tree0Tail074, tree0Tail075, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep25 : tree0Padded076 = tree0Piece25 ++ tree0Padded080 := by
  simp only [tree0Padded076, tree0Padded080, tree0Piece25, tree0Tail076, tree0Tail077, tree0Tail078, tree0Tail079, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep26 : tree0Padded080 = tree0Piece26 ++ tree0Padded084 := by
  simp only [tree0Padded080, tree0Padded084, tree0Piece26, tree0Tail080, tree0Tail081, tree0Tail082, tree0Tail083, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep27 : tree0Padded084 = tree0Piece27 ++ tree0Padded088 := by
  simp only [tree0Padded084, tree0Padded088, tree0Piece27, tree0Tail084, tree0Tail085, tree0Tail086, tree0Tail087, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep28 : tree0Padded088 = tree0Piece28 ++ tree0Padded089 := by
  simp only [tree0Padded088, tree0Padded089, tree0Piece28, tree0Tail088, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep29 : tree0Padded089 = tree0Piece29 ++ tree0Padded092 := by
  simp only [tree0Padded089, tree0Padded092, tree0Piece29, tree0Tail089, tree0Tail090, tree0Tail091, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep30 : tree0Padded092 = tree0Piece30 ++ tree0Padded096 := by
  simp only [tree0Padded092, tree0Padded096, tree0Piece30, tree0Tail092, tree0Tail093, tree0Tail094, tree0Tail095, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep31 : tree0Padded096 = tree0Piece31 ++ tree0Padded100 := by
  simp only [tree0Padded096, tree0Padded100, tree0Piece31, tree0Tail096, tree0Tail097, tree0Tail098, tree0Tail099, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep32 : tree0Padded100 = tree0Piece32 ++ tree0Padded104 := by
  simp only [tree0Padded100, tree0Padded104, tree0Piece32, tree0Tail100, tree0Tail101, tree0Tail102, tree0Tail103, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep33 : tree0Padded104 = tree0Piece33 ++ tree0Padded108 := by
  simp only [tree0Padded104, tree0Padded108, tree0Piece33, tree0Tail104, tree0Tail105, tree0Tail106, tree0Tail107, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep34 : tree0Padded108 = tree0Piece34 ++ tree0Padded110 := by
  simp only [tree0Padded108, tree0Padded110, tree0Piece34, tree0Tail108, tree0Tail109, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep35 : tree0Padded110 = tree0Piece35 ++ tree0Padded111 := by
  simp only [tree0Padded110, tree0Padded111, tree0Piece35, tree0Tail110, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep36 : tree0Padded111 = tree0Piece36 ++ tree0Padded112 := by
  simp only [tree0Padded111, tree0Padded112, tree0Piece36, tree0Tail111, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep37 : tree0Padded112 = tree0Piece37 ++ tree0Padded116 := by
  simp only [tree0Padded112, tree0Padded116, tree0Piece37, tree0Tail112, tree0Tail113, tree0Tail114, tree0Tail115, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep38 : tree0Padded116 = tree0Piece38 ++ tree0Padded120 := by
  simp only [tree0Padded116, tree0Padded120, tree0Piece38, tree0Tail116, tree0Tail117, tree0Tail118, tree0Tail119, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep39 : tree0Padded120 = tree0Piece39 ++ tree0Padded124 := by
  simp only [tree0Padded120, tree0Padded124, tree0Piece39, tree0Tail120, tree0Tail121, tree0Tail122, tree0Tail123, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep40 : tree0Padded124 = tree0Piece40 ++ tree0Padded128 := by
  simp only [tree0Padded124, tree0Padded128, tree0Piece40, tree0Tail124, tree0Tail125, tree0Tail126, tree0Tail127, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep41 : tree0Padded128 = tree0Piece41 ++ tree0Padded132 := by
  simp only [tree0Padded128, tree0Padded132, tree0Piece41, tree0Tail128, tree0Tail129, tree0Tail130, tree0Tail131, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep42 : tree0Padded132 = tree0Piece42 ++ tree0Padded133 := by
  simp only [tree0Padded132, tree0Padded133, tree0Piece42, tree0Tail132, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep43 : tree0Padded133 = tree0Piece43 ++ tree0Padded136 := by
  simp only [tree0Padded133, tree0Padded136, tree0Piece43, tree0Tail133, tree0Tail134, tree0Tail135, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep44 : tree0Padded136 = tree0Piece44 ++ tree0Padded140 := by
  simp only [tree0Padded136, tree0Padded140, tree0Piece44, tree0Tail136, tree0Tail137, tree0Tail138, tree0Tail139, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep45 : tree0Padded140 = tree0Piece45 ++ tree0Padded144 := by
  simp only [tree0Padded140, tree0Padded144, tree0Piece45, tree0Tail140, tree0Tail141, tree0Tail142, tree0Tail143, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep46 : tree0Padded144 = tree0Piece46 ++ tree0Padded148 := by
  simp only [tree0Padded144, tree0Padded148, tree0Piece46, tree0Tail144, tree0Tail145, tree0Tail146, tree0Tail147, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep47 : tree0Padded148 = tree0Piece47 ++ tree0Padded152 := by
  simp only [tree0Padded148, tree0Padded152, tree0Piece47, tree0Tail148, tree0Tail149, tree0Tail150, tree0Tail151, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep48 : tree0Padded152 = tree0Piece48 ++ tree0Padded154 := by
  simp only [tree0Padded152, tree0Padded154, tree0Piece48, tree0Tail152, tree0Tail153, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep49 : tree0Padded154 = tree0Piece49 ++ tree0Padded155 := by
  simp only [tree0Padded154, tree0Padded155, tree0Piece49, tree0Tail154, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep50 : tree0Padded155 = tree0Piece50 ++ tree0Padded156 := by
  simp only [tree0Padded155, tree0Padded156, tree0Piece50, tree0Tail155, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep51 : tree0Padded156 = tree0Piece51 ++ tree0Padded160 := by
  simp only [tree0Padded156, tree0Padded160, tree0Piece51, tree0Tail156, tree0Tail157, tree0Tail158, tree0Tail159, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep52 : tree0Padded160 = tree0Piece52 ++ tree0Padded164 := by
  simp only [tree0Padded160, tree0Padded164, tree0Piece52, tree0Tail160, tree0Tail161, tree0Tail162, tree0Tail163, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep53 : tree0Padded164 = tree0Piece53 ++ tree0Padded168 := by
  simp only [tree0Padded164, tree0Padded168, tree0Piece53, tree0Tail164, tree0Tail165, tree0Tail166, tree0Tail167, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep54 : tree0Padded168 = tree0Piece54 ++ tree0Padded172 := by
  simp only [tree0Padded168, tree0Padded172, tree0Piece54, tree0Tail168, tree0Tail169, tree0Tail170, tree0Tail171, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep55 : tree0Padded172 = tree0Piece55 ++ tree0Padded176 := by
  simp only [tree0Padded172, tree0Padded176, tree0Piece55, tree0Tail172, tree0Tail173, tree0Tail174, tree0Tail175, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep56 : tree0Padded176 = tree0Piece56 ++ tree0Padded177 := by
  simp only [tree0Padded176, tree0Padded177, tree0Piece56, tree0Tail176, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep57 : tree0Padded177 = tree0Piece57 ++ tree0Padded180 := by
  simp only [tree0Padded177, tree0Padded180, tree0Piece57, tree0Tail177, tree0Tail178, tree0Tail179, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep58 : tree0Padded180 = tree0Piece58 ++ tree0Padded184 := by
  simp only [tree0Padded180, tree0Padded184, tree0Piece58, tree0Tail180, tree0Tail181, tree0Tail182, tree0Tail183, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep59 : tree0Padded184 = tree0Piece59 ++ tree0Padded188 := by
  simp only [tree0Padded184, tree0Padded188, tree0Piece59, tree0Tail184, tree0Tail185, tree0Tail186, tree0Tail187, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep60 : tree0Padded188 = tree0Piece60 ++ tree0Padded192 := by
  simp only [tree0Padded188, tree0Padded192, tree0Piece60, tree0Tail188, tree0Tail189, tree0Tail190, tree0Tail191, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep61 : tree0Padded192 = tree0Piece61 ++ tree0Padded196 := by
  simp only [tree0Padded192, tree0Padded196, tree0Piece61, tree0Tail192, tree0Tail193, tree0Tail194, tree0Tail195, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep62 : tree0Padded196 = tree0Piece62 ++ tree0Padded198 := by
  simp only [tree0Padded196, tree0Padded198, tree0Piece62, tree0Tail196, tree0Tail197, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep63 : tree0Padded198 = tree0Piece63 ++ tree0Padded199 := by
  simp only [tree0Padded198, tree0Padded199, tree0Piece63, tree0Tail198, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep64 : tree0Padded199 = tree0Piece64 ++ tree0Padded200 := by
  simp only [tree0Padded199, tree0Padded200, tree0Piece64, tree0Tail199, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep65 : tree0Padded200 = tree0Piece65 ++ tree0Padded204 := by
  simp only [tree0Padded200, tree0Padded204, tree0Piece65, tree0Tail200, tree0Tail201, tree0Tail202, tree0Tail203, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep66 : tree0Padded204 = tree0Piece66 ++ tree0Padded208 := by
  simp only [tree0Padded204, tree0Padded208, tree0Piece66, tree0Tail204, tree0Tail205, tree0Tail206, tree0Tail207, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep67 : tree0Padded208 = tree0Piece67 ++ tree0Padded212 := by
  simp only [tree0Padded208, tree0Padded212, tree0Piece67, tree0Tail208, tree0Tail209, tree0Tail210, tree0Tail211, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep68 : tree0Padded212 = tree0Piece68 ++ tree0Padded216 := by
  simp only [tree0Padded212, tree0Padded216, tree0Piece68, tree0Tail212, tree0Tail213, tree0Tail214, tree0Tail215, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep69 : tree0Padded216 = tree0Piece69 ++ tree0Padded218 := by
  simp only [tree0Padded216, tree0Padded218, tree0Piece69, tree0Tail216, tree0Tail217, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep70 : tree0Padded218 = tree0Piece70 ++ tree0Padded219 := by
  simp only [tree0Padded218, tree0Padded219, tree0Piece70, tree0Tail218, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep71 : tree0Padded219 = tree0Piece71 ++ tree0Padded220 := by
  simp only [tree0Padded219, tree0Padded220, tree0Piece71, tree0Tail219, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep72 : tree0Padded220 = tree0Piece72 ++ tree0Padded224 := by
  simp only [tree0Padded220, tree0Padded224, tree0Piece72, tree0Tail220, tree0Tail221, tree0Tail222, tree0Tail223, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep73 : tree0Padded224 = tree0Piece73 ++ tree0Padded228 := by
  simp only [tree0Padded224, tree0Padded228, tree0Piece73, tree0Tail224, tree0Tail225, tree0Tail226, tree0Tail227, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep74 : tree0Padded228 = tree0Piece74 ++ tree0Padded232 := by
  simp only [tree0Padded228, tree0Padded232, tree0Piece74, tree0Tail228, tree0Tail229, tree0Tail230, tree0Tail231, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep75 : tree0Padded232 = tree0Piece75 ++ tree0Padded236 := by
  simp only [tree0Padded232, tree0Padded236, tree0Piece75, tree0Tail232, tree0Tail233, tree0Tail234, tree0Tail235, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep76 : tree0Padded236 = tree0Piece76 ++ tree0Padded239 := by
  simp only [tree0Padded236, tree0Padded239, tree0Piece76, tree0Tail236, tree0Tail237, tree0Tail238, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep77 : tree0Padded239 = tree0Piece77 ++ tree0Padded240 := by
  simp only [tree0Padded239, tree0Padded240, tree0Piece77, tree0Tail239, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep78 : tree0Padded240 = tree0Piece78 ++ tree0Padded244 := by
  simp only [tree0Padded240, tree0Padded244, tree0Piece78, tree0Tail240, tree0Tail241, tree0Tail242, tree0Tail243, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep79 : tree0Padded244 = tree0Piece79 ++ tree0Padded248 := by
  simp only [tree0Padded244, tree0Padded248, tree0Piece79, tree0Tail244, tree0Tail245, tree0Tail246, tree0Tail247, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep80 : tree0Padded248 = tree0Piece80 ++ tree0Padded252 := by
  simp only [tree0Padded248, tree0Padded252, tree0Piece80, tree0Tail248, tree0Tail249, tree0Tail250, tree0Tail251, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep81 : tree0Padded252 = tree0Piece81 ++ tree0Padded256 := by
  simp only [tree0Padded252, tree0Padded256, tree0Piece81, tree0Tail252, tree0Tail253, tree0Tail254, tree0Tail255, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep82 : tree0Padded256 = tree0Piece82 ++ tree0Padded258 := by
  simp only [tree0Padded256, tree0Padded258, tree0Piece82, tree0Tail256, tree0Tail257, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep83 : tree0Padded258 = tree0Piece83 ++ tree0Padded259 := by
  simp only [tree0Padded258, tree0Padded259, tree0Piece83, tree0Tail258, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep84 : tree0Padded259 = tree0Piece84 ++ tree0Padded260 := by
  simp only [tree0Padded259, tree0Padded260, tree0Piece84, tree0Tail259, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep85 : tree0Padded260 = tree0Piece85 ++ tree0Padded264 := by
  simp only [tree0Padded260, tree0Padded264, tree0Piece85, tree0Tail260, tree0Tail261, tree0Tail262, tree0Tail263, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep86 : tree0Padded264 = tree0Piece86 ++ tree0Padded268 := by
  simp only [tree0Padded264, tree0Padded268, tree0Piece86, tree0Tail264, tree0Tail265, tree0Tail266, tree0Tail267, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep87 : tree0Padded268 = tree0Piece87 ++ tree0Padded272 := by
  simp only [tree0Padded268, tree0Padded272, tree0Piece87, tree0Tail268, tree0Tail269, tree0Tail270, tree0Tail271, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep88 : tree0Padded272 = tree0Piece88 ++ tree0Padded276 := by
  simp only [tree0Padded272, tree0Padded276, tree0Piece88, tree0Tail272, tree0Tail273, tree0Tail274, tree0Tail275, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep89 : tree0Padded276 = tree0Piece89 ++ tree0Padded277 := by
  simp only [tree0Padded276, tree0Padded277, tree0Piece89, tree0Tail276, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep90 : tree0Padded277 = tree0Piece90 ++ tree0Padded280 := by
  simp only [tree0Padded277, tree0Padded280, tree0Piece90, tree0Tail277, tree0Tail278, tree0Tail279, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep91 : tree0Padded280 = tree0Piece91 ++ tree0Padded284 := by
  simp only [tree0Padded280, tree0Padded284, tree0Piece91, tree0Tail280, tree0Tail281, tree0Tail282, tree0Tail283, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep92 : tree0Padded284 = tree0Piece92 ++ tree0Padded288 := by
  simp only [tree0Padded284, tree0Padded288, tree0Piece92, tree0Tail284, tree0Tail285, tree0Tail286, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep93 : tree0Padded288 = tree0Piece93 ++ tree0Padded292 := by
  simp only [tree0Padded288, tree0Padded292, tree0Piece93, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0PaddedStep94 : tree0Padded292 = tree0Piece94 ++ tree0Padded296 := by
  simp only [tree0Padded292, tree0Padded296, tree0Piece94, List.replicate_zero, List.append_nil, List.nil_append, List.append_assoc, ← List.replicate_add, Nat.reduceAdd]
theorem tree0Padded_chain : tree0Padded000 = tree0Piece0 ++ tree0Piece1 ++ tree0Piece2 ++ tree0Piece3 ++ tree0Piece4 ++ tree0Piece5 ++ tree0Piece6 ++ tree0Piece7 ++ tree0Piece8 ++ tree0Piece9 ++ tree0Piece10 ++ tree0Piece11 ++ tree0Piece12 ++ tree0Piece13 ++ tree0Piece14 ++ tree0Piece15 ++ tree0Piece16 ++ tree0Piece17 ++ tree0Piece18 ++ tree0Piece19 ++ tree0Piece20 ++ tree0Piece21 ++ tree0Piece22 ++ tree0Piece23 ++ tree0Piece24 ++ tree0Piece25 ++ tree0Piece26 ++ tree0Piece27 ++ tree0Piece28 ++ tree0Piece29 ++ tree0Piece30 ++ tree0Piece31 ++ tree0Piece32 ++ tree0Piece33 ++ tree0Piece34 ++ tree0Piece35 ++ tree0Piece36 ++ tree0Piece37 ++ tree0Piece38 ++ tree0Piece39 ++ tree0Piece40 ++ tree0Piece41 ++ tree0Piece42 ++ tree0Piece43 ++ tree0Piece44 ++ tree0Piece45 ++ tree0Piece46 ++ tree0Piece47 ++ tree0Piece48 ++ tree0Piece49 ++ tree0Piece50 ++ tree0Piece51 ++ tree0Piece52 ++ tree0Piece53 ++ tree0Piece54 ++ tree0Piece55 ++ tree0Piece56 ++ tree0Piece57 ++ tree0Piece58 ++ tree0Piece59 ++ tree0Piece60 ++ tree0Piece61 ++ tree0Piece62 ++ tree0Piece63 ++ tree0Piece64 ++ tree0Piece65 ++ tree0Piece66 ++ tree0Piece67 ++ tree0Piece68 ++ tree0Piece69 ++ tree0Piece70 ++ tree0Piece71 ++ tree0Piece72 ++ tree0Piece73 ++ tree0Piece74 ++ tree0Piece75 ++ tree0Piece76 ++ tree0Piece77 ++ tree0Piece78 ++ tree0Piece79 ++ tree0Piece80 ++ tree0Piece81 ++ tree0Piece82 ++ tree0Piece83 ++ tree0Piece84 ++ tree0Piece85 ++ tree0Piece86 ++ tree0Piece87 ++ tree0Piece88 ++ tree0Piece89 ++ tree0Piece90 ++ tree0Piece91 ++ tree0Piece92 ++ tree0Piece93 ++ tree0Piece94 ++ [] := by
  rw [tree0PaddedStep0, tree0PaddedStep1, tree0PaddedStep2, tree0PaddedStep3, tree0PaddedStep4, tree0PaddedStep5, tree0PaddedStep6, tree0PaddedStep7, tree0PaddedStep8, tree0PaddedStep9, tree0PaddedStep10, tree0PaddedStep11, tree0PaddedStep12, tree0PaddedStep13, tree0PaddedStep14, tree0PaddedStep15, tree0PaddedStep16, tree0PaddedStep17, tree0PaddedStep18, tree0PaddedStep19, tree0PaddedStep20, tree0PaddedStep21, tree0PaddedStep22, tree0PaddedStep23, tree0PaddedStep24, tree0PaddedStep25, tree0PaddedStep26, tree0PaddedStep27, tree0PaddedStep28, tree0PaddedStep29, tree0PaddedStep30, tree0PaddedStep31, tree0PaddedStep32, tree0PaddedStep33, tree0PaddedStep34, tree0PaddedStep35, tree0PaddedStep36, tree0PaddedStep37, tree0PaddedStep38, tree0PaddedStep39, tree0PaddedStep40, tree0PaddedStep41, tree0PaddedStep42, tree0PaddedStep43, tree0PaddedStep44, tree0PaddedStep45, tree0PaddedStep46, tree0PaddedStep47, tree0PaddedStep48, tree0PaddedStep49, tree0PaddedStep50, tree0PaddedStep51, tree0PaddedStep52, tree0PaddedStep53, tree0PaddedStep54, tree0PaddedStep55, tree0PaddedStep56, tree0PaddedStep57, tree0PaddedStep58, tree0PaddedStep59, tree0PaddedStep60, tree0PaddedStep61, tree0PaddedStep62, tree0PaddedStep63, tree0PaddedStep64, tree0PaddedStep65, tree0PaddedStep66, tree0PaddedStep67, tree0PaddedStep68, tree0PaddedStep69, tree0PaddedStep70, tree0PaddedStep71, tree0PaddedStep72, tree0PaddedStep73, tree0PaddedStep74, tree0PaddedStep75, tree0PaddedStep76, tree0PaddedStep77, tree0PaddedStep78, tree0PaddedStep79, tree0PaddedStep80, tree0PaddedStep81, tree0PaddedStep82, tree0PaddedStep83, tree0PaddedStep84, tree0PaddedStep85, tree0PaddedStep86, tree0PaddedStep87, tree0PaddedStep88, tree0PaddedStep89, tree0PaddedStep90, tree0PaddedStep91, tree0PaddedStep92, tree0PaddedStep93, tree0PaddedStep94]
  all_goals simp only [tree0Padded296, List.replicate_zero, List.append_assoc, List.append_nil]
theorem tree0Slot_read : slice proofBytes 28359 9472 = tree0Tail000 ++ List.replicate 320 0 := by
  rw [slice_join proofBytes 28359 32 9440]
  rw [slice_join proofBytes 28391 96 9344]
  rw [slice_join proofBytes 28487 128 9216]
  rw [slice_join proofBytes 28615 128 9088]
  rw [slice_join proofBytes 28743 128 8960]
  rw [slice_join proofBytes 28871 128 8832]
  rw [slice_join proofBytes 28999 64 8768]
  rw [slice_join proofBytes 29063 32 8736]
  rw [slice_join proofBytes 29095 32 8704]
  rw [slice_join proofBytes 29127 128 8576]
  rw [slice_join proofBytes 29255 128 8448]
  rw [slice_join proofBytes 29383 128 8320]
  rw [slice_join proofBytes 29511 128 8192]
  rw [slice_join proofBytes 29639 128 8064]
  rw [slice_join proofBytes 29767 32 8032]
  rw [slice_join proofBytes 29799 96 7936]
  rw [slice_join proofBytes 29895 128 7808]
  rw [slice_join proofBytes 30023 128 7680]
  rw [slice_join proofBytes 30151 128 7552]
  rw [slice_join proofBytes 30279 128 7424]
  rw [slice_join proofBytes 30407 64 7360]
  rw [slice_join proofBytes 30471 32 7328]
  rw [slice_join proofBytes 30503 32 7296]
  rw [slice_join proofBytes 30535 128 7168]
  rw [slice_join proofBytes 30663 128 7040]
  rw [slice_join proofBytes 30791 128 6912]
  rw [slice_join proofBytes 30919 128 6784]
  rw [slice_join proofBytes 31047 128 6656]
  rw [slice_join proofBytes 31175 32 6624]
  rw [slice_join proofBytes 31207 96 6528]
  rw [slice_join proofBytes 31303 128 6400]
  rw [slice_join proofBytes 31431 128 6272]
  rw [slice_join proofBytes 31559 128 6144]
  rw [slice_join proofBytes 31687 128 6016]
  rw [slice_join proofBytes 31815 64 5952]
  rw [slice_join proofBytes 31879 32 5920]
  rw [slice_join proofBytes 31911 32 5888]
  rw [slice_join proofBytes 31943 128 5760]
  rw [slice_join proofBytes 32071 128 5632]
  rw [slice_join proofBytes 32199 128 5504]
  rw [slice_join proofBytes 32327 128 5376]
  rw [slice_join proofBytes 32455 128 5248]
  rw [slice_join proofBytes 32583 32 5216]
  rw [slice_join proofBytes 32615 96 5120]
  rw [slice_join proofBytes 32711 128 4992]
  rw [slice_join proofBytes 32839 128 4864]
  rw [slice_join proofBytes 32967 128 4736]
  rw [slice_join proofBytes 33095 128 4608]
  rw [slice_join proofBytes 33223 64 4544]
  rw [slice_join proofBytes 33287 32 4512]
  rw [slice_join proofBytes 33319 32 4480]
  rw [slice_join proofBytes 33351 128 4352]
  rw [slice_join proofBytes 33479 128 4224]
  rw [slice_join proofBytes 33607 128 4096]
  rw [slice_join proofBytes 33735 128 3968]
  rw [slice_join proofBytes 33863 128 3840]
  rw [slice_join proofBytes 33991 32 3808]
  rw [slice_join proofBytes 34023 96 3712]
  rw [slice_join proofBytes 34119 128 3584]
  rw [slice_join proofBytes 34247 128 3456]
  rw [slice_join proofBytes 34375 128 3328]
  rw [slice_join proofBytes 34503 128 3200]
  rw [slice_join proofBytes 34631 64 3136]
  rw [slice_join proofBytes 34695 32 3104]
  rw [slice_join proofBytes 34727 32 3072]
  rw [slice_join proofBytes 34759 128 2944]
  rw [slice_join proofBytes 34887 128 2816]
  rw [slice_join proofBytes 35015 128 2688]
  rw [slice_join proofBytes 35143 128 2560]
  rw [slice_join proofBytes 35271 64 2496]
  rw [slice_join proofBytes 35335 32 2464]
  rw [slice_join proofBytes 35367 32 2432]
  rw [slice_join proofBytes 35399 128 2304]
  rw [slice_join proofBytes 35527 128 2176]
  rw [slice_join proofBytes 35655 128 2048]
  rw [slice_join proofBytes 35783 128 1920]
  rw [slice_join proofBytes 35911 96 1824]
  rw [slice_join proofBytes 36007 32 1792]
  rw [slice_join proofBytes 36039 128 1664]
  rw [slice_join proofBytes 36167 128 1536]
  rw [slice_join proofBytes 36295 128 1408]
  rw [slice_join proofBytes 36423 128 1280]
  rw [slice_join proofBytes 36551 64 1216]
  rw [slice_join proofBytes 36615 32 1184]
  rw [slice_join proofBytes 36647 32 1152]
  rw [slice_join proofBytes 36679 128 1024]
  rw [slice_join proofBytes 36807 128 896]
  rw [slice_join proofBytes 36935 128 768]
  rw [slice_join proofBytes 37063 128 640]
  rw [slice_join proofBytes 37191 32 608]
  rw [slice_join proofBytes 37223 96 512]
  rw [slice_join proofBytes 37319 128 384]
  rw [slice_join proofBytes 37447 128 256]
  rw [slice_join proofBytes 37575 128 128]
  rw [tree0Piece0_read, tree0Piece1_read, tree0Piece2_read, tree0Piece3_read, tree0Piece4_read, tree0Piece5_read, tree0Piece6_read, tree0Piece7_read, tree0Piece8_read, tree0Piece9_read, tree0Piece10_read, tree0Piece11_read, tree0Piece12_read, tree0Piece13_read, tree0Piece14_read, tree0Piece15_read, tree0Piece16_read, tree0Piece17_read, tree0Piece18_read, tree0Piece19_read, tree0Piece20_read, tree0Piece21_read, tree0Piece22_read, tree0Piece23_read, tree0Piece24_read, tree0Piece25_read, tree0Piece26_read, tree0Piece27_read, tree0Piece28_read, tree0Piece29_read, tree0Piece30_read, tree0Piece31_read, tree0Piece32_read, tree0Piece33_read, tree0Piece34_read, tree0Piece35_read, tree0Piece36_read, tree0Piece37_read, tree0Piece38_read, tree0Piece39_read, tree0Piece40_read, tree0Piece41_read, tree0Piece42_read, tree0Piece43_read, tree0Piece44_read, tree0Piece45_read, tree0Piece46_read, tree0Piece47_read, tree0Piece48_read, tree0Piece49_read, tree0Piece50_read, tree0Piece51_read, tree0Piece52_read, tree0Piece53_read, tree0Piece54_read, tree0Piece55_read, tree0Piece56_read, tree0Piece57_read, tree0Piece58_read, tree0Piece59_read, tree0Piece60_read, tree0Piece61_read, tree0Piece62_read, tree0Piece63_read, tree0Piece64_read, tree0Piece65_read, tree0Piece66_read, tree0Piece67_read, tree0Piece68_read, tree0Piece69_read, tree0Piece70_read, tree0Piece71_read, tree0Piece72_read, tree0Piece73_read, tree0Piece74_read, tree0Piece75_read, tree0Piece76_read, tree0Piece77_read, tree0Piece78_read, tree0Piece79_read, tree0Piece80_read, tree0Piece81_read, tree0Piece82_read, tree0Piece83_read, tree0Piece84_read, tree0Piece85_read, tree0Piece86_read, tree0Piece87_read, tree0Piece88_read, tree0Piece89_read, tree0Piece90_read, tree0Piece91_read, tree0Piece92_read, tree0Piece93_read, tree0Piece94_read]
  change _ = tree0Padded000
  rw [tree0Padded_chain]
  simp only [List.append_assoc, List.append_nil]
#print axioms tree0Slot_read
end AspisRefine.Pinned
