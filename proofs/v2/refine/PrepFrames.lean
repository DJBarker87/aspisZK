import WeightRun
import AcceptedPhases
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

theorem frame30 (b data : Slice U8) (valid : wireChecks (bytes b.val))
    (read : sectionAt b 8040#usize 9840#usize = Result.ok data) :
    ∀ claims, frameBytes (bytes b.val) claims 30 = some (frame 30#u8 data) := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,card,eq⟩ := region b 8040#usize 9840#usize 1800 (by simp) (by simp; omega)
  have es : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  intro claims
  refine ordinary_frame _ claims 30#u8 data 1800 (by decide) rfl (by simpa [Sequential.pieces] using eq.symm) ?_ (by decide)
  rw [eq]
  simpa [slice,List.drop_take,List.drop_drop,List.take_take] using
    checked_window _ _ 0 1800 valid.2.1 (by decide)

theorem frame31 (b data : Slice U8) (valid : wireChecks (bytes b.val))
    (read : sectionAt b 9840#usize 9880#usize = Result.ok data) :
    ∀ claims, frameBytes (bytes b.val) claims 31 = some (frame 31#u8 data) := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,card,eq⟩ := region b 9840#usize 9880#usize 40 (by simp) (by simp; omega)
  have es : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  intro claims
  refine ordinary_frame _ claims 31#u8 data 40 (by decide) rfl (by simpa [Sequential.pieces] using eq.symm) ?_ (by decide)
  rw [eq]
  simpa [slice,List.drop_take,List.drop_drop,List.take_take] using
    checked_window _ _ 450 40 valid.2.1 (by decide)

theorem frame32 (b data : Slice U8) (valid : wireChecks (bytes b.val))
    (read : sectionAt b 9880#usize 10120#usize = Result.ok data) :
    ∀ claims, frameBytes (bytes b.val) claims 32 = some (frame 32#u8 data) := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,card,eq⟩ := region b 9880#usize 10120#usize 240 (by simp) (by simp; omega)
  have es : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  intro claims
  refine ordinary_frame _ claims 32#u8 data 240 (by decide) rfl (by simpa [Sequential.pieces] using eq.symm) ?_ (by decide)
  rw [eq]
  simpa [slice,List.drop_take,List.drop_drop,List.take_take] using
    checked_window _ _ 460 240 valid.2.1 (by decide)

theorem frame33 (b data : Slice U8) (valid : wireChecks (bytes b.val))
    (read : sectionAt b 10120#usize 10392#usize = Result.ok data) :
    ∀ claims, frameBytes (bytes b.val) claims 33 = some (frame 33#u8 data) := by
  have len := valid.1.1
  rw [bytes_length] at len
  obtain ⟨s,e,card,eq⟩ := region b 10120#usize 10392#usize 272 (by simp) (by simp; omega)
  have es : s = data := by rw [← Result.ok.injEq,← e]; exact read
  subst s
  intro claims
  have valid33 : wordsOK ((bytes data.val).drop 32) 240 := by
    rw [eq]
    simpa [slice,List.drop_take,List.drop_drop,List.take_take] using
      checked_window _ _ 0 240 valid.2.2 (by decide)
  have p : pieces (bytes b.val) claims 33 272 = bytes data.val := eq.symm
  simp [frameBytes,show shape 33 = some ([],272) by rfl,p,valid33,bytes_length,card,frame]

theorem frame35 (x claims : Bytes) :
    frameBytes x claims 35 = some (frame 35#u8 (Array.to_slice (Std.Array.empty U8))) := by
  apply ordinary_frame _ claims 35#u8 _ 0 (by decide) rfl rfl _ (by decide)
  exact ⟨rfl,by intro i hi; omega⟩

#print axioms frame30
#print axioms frame31
#print axioms frame32
#print axioms frame33
#print axioms frame35
end
end V2.Refine
