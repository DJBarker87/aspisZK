import RoundFrames
import Encode
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict


theorem encoded_word (x : U32) : Payload.word (le32 x.val) 0 = x.val := by
  have w := codec_u32_from_le_bytes (core.num.U32.to_le_bytes x)
  rw [codec_u32_roundtrip,word_bytes] at w
  exact w.symm

theorem five_words (x : Quintic) (i : ℕ) (hi : i < 5) :
    Payload.word (encodedF x) (4*i) = (limb x i).val := by
  rw [← encoded_word]
  interval_cases i <;> rfl

theorem checked_encoding (x : Quintic) (hx : CanonF x) :
    wordsOK (encodedF x) 20 ∧ readF (encodedF x) 0 = absF x := by
  constructor
  · refine ⟨rfl,?_⟩
    intro i hi
    change i < 5 at hi
    rw [five_words x i hi]
    obtain ⟨a,b,c,d,e⟩ := hx
    interval_cases i <;> assumption
  · apply Payload.quinticBasis.injective
    rw [coordinates,readF,Equiv.apply_symm_apply]
    funext i
    rw [Nat.mul_zero,Nat.zero_add,five_words x i.val i.isLt]
    rfl

def encPair (x : Decic) := encodedF x.lo ++ encodedF x.hi

theorem split_equal (x y : Bytes) (n : ℕ) (len : x.length = n) :
    (x ++ y).take n = x ∧ (x ++ y).drop n = y := by subst n; simp

theorem checked_enc_pair (x : Decic) (hx : CanonG x) :
    validPair (encPair x) ∧ readG (encPair x) 0 = absG x := by
  obtain ⟨l,r⟩ := split_equal (encodedF x.lo) (encodedF x.hi) 20 rfl
  obtain ⟨a,b⟩ := checked_encoding _ hx.1
  obtain ⟨c,d⟩ := checked_encoding _ hx.2
  unfold encPair
  rw [validPair,read_pair,l,r,b,d]
  exact ⟨⟨rfl,a,c⟩,rfl⟩

theorem claim_words (x y : Decic) (hx : CanonG x) (hy : CanonG y) :
    let data := encPair x ++ encPair y
    wordsOK data 80 ∧ readG data 0 = absG x ∧ readG data 1 = absG y := by
  obtain ⟨l,r⟩ := split_equal (encPair x) (encPair y) 40 rfl
  obtain ⟨a,b⟩ := checked_enc_pair _ hx
  obtain ⟨c,d⟩ := checked_enc_pair _ hy
  refine ⟨certificate_words _ (by unfold WellFormed; rw [l,r]; exact ⟨a,c⟩),?_,?_⟩
  · rw [← read_window _ 0,slice,Nat.mul_zero,List.drop_zero,l,b]
  · rw [← read_window _ 1,slice,Nat.mul_one,r,List.take_of_length_le c.1.le,d]

#print axioms encoded_word
#print axioms five_words
#print axioms checked_encoding
#print axioms split_equal
#print axioms checked_enc_pair
#print axioms claim_words
end
end V2.Refine
