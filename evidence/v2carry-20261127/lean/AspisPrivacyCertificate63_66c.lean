import AspisPrivacyCertificate63_66b

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- A second, distinct block with eight rejected masked words. -/
def secondReject66 : State := fun i => if i.val % 4 = 3 then 127 else 255

theorem candidate_secondReject66 (w : Nat) (word_added : w < 8) :
    candidate secondReject66 w = modulus := by
  interval_cases w <;> norm_num [candidate,littleWord,byteAt,secondReject66,modulus]

/-- Two distinct rejected blocks suffice for the first required sample. -/
theorem sample_two_reject66 (H : Hash) (seed : State)
    (first_added : answer H (.expand false seed 0) = rejectBlock64)
    (second_added : answer H (.expand false seed 1) = secondReject66) :
    sample H false seed 16 initial =
      ⟨none,⟨2,secondReject66,8⟩,[.expand false seed 0,.expand false seed 1]⟩ := by
  norm_num [sample,next,initial,first_added,second_added,candidate_reject64,
    candidate_secondReject66,modulus]

/-- Injective four-byte encoding, with zero suffix. -/
def indexState66 (n : Nat) : State := fun i =>
  if i.val < 4 then ⟨n / 256^i.val % 256,Nat.mod_lt _ (by decide)⟩ else 0

theorem indexState_injective66 : Function.Injective (fun i : Fin 28423216 => indexState66 i.val) := by
  intro i j same_added
  have a := congrArg Fin.val (congrFun same_added 0)
  have b := congrArg Fin.val (congrFun same_added 1)
  have c := congrArg Fin.val (congrFun same_added 2)
  have d := congrArg Fin.val (congrFun same_added 3)
  norm_num [indexState66] at a b c d
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  omega

/-- The exceptional blocks are at their physical ask positions. The rest of
the tape is injective too, so no classified-answer collision can occur. -/
def retryTape66 (i : Fin 28423216) : State :=
  if i.val = 3 then rejectBlock64 else if i.val = 4 then secondReject66 else indexState66 i.val

theorem retryTape_injective66 : Function.Injective retryTape66 := by
  intro i j same_added
  have last := congrArg Fin.val (congrFun same_added 31)
  by_cases hi3 : i.val = 3
  · by_cases hj3 : j.val = 3
    · exact Fin.ext (hi3.trans hj3.symm)
    · by_cases hj4 : j.val = 4
      all_goals norm_num [retryTape66,hi3,hj3,hj4,rejectBlock64,secondReject66,indexState66] at last
  · by_cases hi4 : i.val = 4
    · by_cases hj3 : j.val = 3
      · norm_num [retryTape66,hi3,hi4,hj3,rejectBlock64,secondReject66,indexState66] at last
      · by_cases hj4 : j.val = 4
        · exact Fin.ext (hi4.trans hj4.symm)
        · norm_num [retryTape66,hi3,hi4,hj3,hj4,rejectBlock64,secondReject66,indexState66] at last
    · by_cases hj3 : j.val = 3
      · norm_num [retryTape66,hi3,hi4,hj3,rejectBlock64,secondReject66,indexState66] at last
      · by_cases hj4 : j.val = 4
        · norm_num [retryTape66,hi3,hi4,hj3,hj4,rejectBlock64,secondReject66,indexState66] at last
        · exact indexState_injective66 (by simpa only [retryTape66,if_neg hi3,if_neg hi4,if_neg hj3,if_neg hj4] using same_added)

theorem retryTape_avoids_nonce66 (i : Fin 28423216) : retryTape66 i ≠ word36s 2 := by
  intro same_added
  have last := congrArg Fin.val (congrFun same_added 31)
  unfold retryTape66 at last
  split_ifs at last <;> norm_num [rejectBlock64,secondReject66,indexState66,word36s] at last

#print axioms candidate_secondReject66
#print axioms sample_two_reject66
#print axioms indexState_injective66
#print axioms retryTape_injective66
#print axioms retryTape_avoids_nonce66
end PTOP.AspisPrivacyCertificate62
