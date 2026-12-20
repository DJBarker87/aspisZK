import AcceptedLog
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict

theorem join_words {x : Bytes} (k : ℕ) (a : wordsOK (x.take (4*k)) (4*k))
    (b : wordsOK (x.drop (4*k)) (4*k)) : wordsOK x (8*k) := by
  constructor
  · have h := a.1
    have e := b.1
    rw [List.length_take] at h
    rw [List.length_drop] at e
    omega
  intro i hi
  by_cases h : i < k
  · have y := a.2 i (by omega)
    rw [show x.take (4*k) = slice x 0 (4*k) by simp [slice],slice_word _ _ _ _ (by omega),
      Nat.zero_add] at y
    exact y
  · have y := b.2 (i-k) (by omega)
    simpa only [Payload.word,List.getElem?_drop,Nat.add_assoc,
      show 4*k+4*(i-k) = 4*i by omega,← Nat.add_assoc] using y

theorem certificate_words (x : Bytes) (ok : WellFormed x) : wordsOK x 80 :=
  join_words 10 (join_words 5 ok.1.2.1 ok.1.2.2) (join_words 5 ok.2.2.1 ok.2.2.2)

def certPart (x : Bytes) (i : ℕ) := slice (slice x 64472 480) (80*i) 80

theorem certificate_frame (x claims : Bytes) (i : ℕ) (hi : i < 6)
    (ok : WellFormed (certPart x i)) :
    frameBytes x claims (50+i) = some ([0,(210+i).toUInt8] ++ le32 80 ++ certPart x i) := by
  have fr : shape (50+i) = some ([],80) := by
    simp only [shape]; split_ifs <;> first | omega | rfl
  have pa : pieces x claims (50+i) 80 = certPart x i := by
    rw [Sequential.pieces,ite_eq_right (by omega)]
    all_goals try omega
    have he : (50+i) - 50 = i := by omega
    change (if 50 ≤ 50+i then slice x (64472+80*(50+i-50)) 80 else []) = _
    rw [ite_eq_left (by omega),he]
    simp only [certPart,slice,List.drop_take,List.drop_drop,List.take_take,
      Nat.min_eq_left (show 80 ≤ 480-80*i by omega)]
  have good := certificate_words _ ok
  simp [frameBytes,fr,pa,good,good.1,show 50+i ≠ 33 by omega,show ¬ 50+i ≤ 27 by omega,
    ← Nat.add_assoc]

#print axioms join_words
#print axioms certificate_words
#print axioms certificate_frame
end
end V2.Refine
