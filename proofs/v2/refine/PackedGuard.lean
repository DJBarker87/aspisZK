import ExactChunks
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
open V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section
open AspisV2.aspis_r1_cost_probe.f5w24_format

def clean (x : U64) := x.val.testBit 31 = false ∧ x.val.testBit 63 = false
def plusPair (w : U64) := core.num.U64.wrapping_add w scan_words_canonical.ONES

theorem clean_or (x y : U64) : clean (x ||| y) ↔ clean x ∧ clean y := by
  simp [clean,UScalar.val_or]
  tauto

theorem clean_mask (x : U64) :
    (x &&& scan_words_canonical.HIGHS) = 0#u64 ↔ clean x := by
  have eq (u : U64) : u = 0#u64 ↔ u.val = 0 :=
    ⟨fun h => congrArg UScalar.val h,fun h => UScalar.val_eq_imp _ _ h⟩
  rw [eq,UScalar.val_and,scan_words_canonical.HIGHS]
  change x.val &&& (2^31 ||| 2^63) = 0 ↔ _
  constructor
  · intro h
    have test (i : ℕ) := congrArg (fun n => Nat.testBit n i) h
    have a := test 31
    have b := test 63
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_self,
      Bool.true_or,Bool.or_true,Bool.and_true,Nat.zero_testBit] at a b
    exact ⟨a,b⟩
  · rintro ⟨l,h⟩
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow]
    by_cases a : 31 = i
    · subst i; simp [l]
    by_cases b : 63 = i
    · subst i; simp [h]
    simp [a,b]

theorem clean_pair (w : U64) (x y : ℕ) (lo : x < 4294967296) (hi : y < 4294967296)
    (eq : w.val = x + 4294967296*y) :
    (clean w ∧ clean (plusPair w)) ↔ x < p ∧ y < p := by
  have plus : (plusPair w).val = (x+4294967296*y+4294967297) % 18446744073709551616 := by
    change (U64.wrapping_add w scan_words_canonical.ONES).val = _
    rw [U64.wrapping_add_val_eq,UScalar.size_def,scan_words_canonical.ONES,eq]
    rfl
  simp only [clean,plus,eq,Nat.testBit_eq_decide_div_mod_eq,Nat.reducePow,
    decide_eq_false_iff_not,p]
  omega

#print axioms clean_or
#print axioms clean_mask
#print axioms clean_pair
end
end V2.Refine
