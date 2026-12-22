import Decode14
import Padded12

namespace V2.Prover14.Opening
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open V2.Prover8.Witness V2.Prover9 V2.Prover12
open V2.Prover11 (Pinned11)
open aspis_core.field.quintic aspis_core.field.decic f5w24_verify alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
attribute [local irreducible] paddedVec padded body startBytes sumcheck folds
  sumcheckPart27 foldsPart0 foldsPart1

def answers27 := sumcheckPart27.drop 5
def last := region 5640#usize 8040#usize (by decide) (by decide)
def points := region 8040#usize 9840#usize (by decide) (by decide)
def inactive := region 9840#usize 9880#usize (by decide) (by decide)

theorem read_bytes (a b : Usize) (hab hb) :
    bytes (region a b hab hb).val = (padded.drop a.val).take (b.val-a.val) := by
  rw [(read_region a b hab hb).2,bytes,List.map_take,List.map_drop]
  change ((bytes paddedVec.val).drop a.val).take (b.val-a.val) = _
  rw [padded_bytes]

def pre27 : Bytes := (startBytes ++ sumcheck).take 5635

theorem split27 : startBytes ++ sumcheck = pre27 ++ sumcheckPart27 := by
  let before := [sumcheckPart0,sumcheckPart1,sumcheckPart2,sumcheckPart3,sumcheckPart4,sumcheckPart5,sumcheckPart6,sumcheckPart7,sumcheckPart8,sumcheckPart9,sumcheckPart10,sumcheckPart11,sumcheckPart12,sumcheckPart13,sumcheckPart14,sumcheckPart15,sumcheckPart16,sumcheckPart17,sumcheckPart18,sumcheckPart19,sumcheckPart20,sumcheckPart21,sumcheckPart22,sumcheckPart23,sumcheckPart24,sumcheckPart25,sumcheckPart26].flatten
  have split : sumcheck = before ++ sumcheckPart27 := by
    simp only [before,sumcheck,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
  have len : (startBytes ++ before).length = 5635 := by
    have n := sumcheck_len
    rw [split,List.length_append,sumcheckPart27_len] at n
    rw [List.length_append,startBytes_len]
    omega
  rw [pre27,split,← List.append_assoc,List.take_left' len]

theorem layout : padded = (pre27 ++ sumcheckPart27) ++
    (foldsPart0 ++ (foldsPart1 ++ (foldsPart2 ++ (foldsPart3 ++ (foldsPart4 ++
    (opens ++ (area0 ++ (area1 ++ (area2 ++ List.replicate 900 0))))))))) := by
  rw [padded,body,split27]
  simp only [folds,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]

theorem before_ood : (pre27 ++ sumcheckPart27).length = 8040 := by
  rw [← split27,List.length_append,startBytes_len,sumcheck_len]

theorem answer_bytes : bytes last.val = answers27 := by
  have n := before_ood
  rw [List.length_append,sumcheckPart27_len] at n
  rw [last,read_bytes,layout]
  change List.take 2400 (List.drop 5640 _) = _
  rw [List.append_assoc,show 5640 = pre27.length + 5 by omega,← List.drop_drop,
    List.drop_left,List.drop_append_of_le_length (by rw [sumcheckPart27_len]; decide)]
  exact List.take_left' (by rw [List.length_drop,sumcheckPart27_len])

theorem point_bytes : bytes points.val = foldsPart0 := by
  rw [points,read_bytes,layout]
  change List.take 1800 (List.drop 8040 _) = _
  rw [List.drop_left' before_ood,List.take_left' foldsPart0_len]

theorem inactive_bytes : bytes inactive.val = foldsPart1 := by
  rw [inactive,read_bytes,layout]
  change List.take 40 (List.drop 9840 _) = _
  rw [show 9840 = 8040+1800 by rfl,← List.drop_drop,List.drop_left' before_ood,
      List.drop_left' foldsPart0_len,List.take_left' foldsPart1_len]

theorem unique_slice {x y : Slice U8} (h : bytes x.val = bytes y.val) : x = y := by
  apply Slice.ext
  apply (show Function.Injective (List.map byte) from List.map_injective_iff.mpr ?_) h
  intro a b eq
  apply UScalar.val_eq_imp
  rw [← byte_val,← byte_val,eq]

#print axioms answer_bytes
#print axioms point_bytes
#print axioms inactive_bytes
#print axioms unique_slice
end
end V2.Prover14.Opening
