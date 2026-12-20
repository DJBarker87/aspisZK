import Hash
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
noncomputable section
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open AspisV2.aspis_r1_cost_probe.f5w24_one_tx AspisV2.aspis_r1_cost_probe.f5w24_verify
open AspisV2.aspis_r1_cost_probe.f5w24_format

open AspisV2.aspis_core.field.quintic

def correction (a : U64) := U64.wrapping_shr (U64.wrapping_add (fold64 a) 1#u64) 31#u32
def digit (a : U64) := UScalar.cast .U32
  (U64.wrapping_sub (fold64 a) (U64.wrapping_mul (correction a) P_U64))
def carry (a : U64) := U64.wrapping_add (U64.wrapping_shr a 31#u32) (correction a)

theorem carry_digit (a : U64) (ha : a.val < 2^48) :
    CanonM31 (digit a) ∧ (carry a).val < 2^18 ∧
      a.val = (digit a).val + 2147483647 * (carry a).val := by
  have f := fold_val a
  unfold mersenneFold at f
  have t : (fold64 a).val + (1#u64).val < 18446744073709551616 := by
    rw [UScalar.ofNatCore_val_eq]
    omega
  have e : (correction a).val = ((fold64 a).val+1)/2147483648 := by
    rw [correction,u64_shr31_value,u64_add_no_wrap _ _ t,UScalar.ofNatCore_val_eq]
  have c : (carry a).val = a.val / 2147483648 + (correction a).val := by
    rw [carry,u64_add_no_wrap,u64_shr31_value]
    rw [u64_shr31_value]
    omega
  have m : (U64.wrapping_mul (correction a) P_U64).val = (correction a).val * 2147483647 := by
    have hp : P_U64.val = 2147483647 := by rw [P_U64]; rfl
    rw [u64_mul_no_wrap,hp]
    rw [hp]
    omega
  have s : (U64.wrapping_sub (fold64 a) (U64.wrapping_mul (correction a) P_U64)).val =
      (fold64 a).val - (correction a).val * 2147483647 := by
    rw [u64_sub_no_wrap,m]
    omega
  have r : (digit a).val = (fold64 a).val - (correction a).val * 2147483647 := by
    rw [digit,UScalar.cast_val_mod_pow_of_inBounds_eq,s]
    rw [s]
    change _ < 4294967296
    omega
  have d : (digit a).val < 2147483647 := by omega
  exact ⟨d,by omega,by omega⟩

def weighted (x : Bytes) (i n : ℕ) :=
  ∑ j : Fin n, (x[i+j.val]?.getD 0).toNat * 256^j.val

theorem weighted_byte (x : Bytes) (i n : ℕ) :
    weighted x i (n+1) = (x[i]?.getD 0).toNat + 256 * weighted x (i+1) n := by
  rw [weighted,Fin.sum_univ_succ,weighted,Finset.mul_sum]
  simp only [Fin.val_zero,Nat.add_zero,pow_zero,mul_one,Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [show i+(j.val+1) = i+1+j.val by omega,pow_succ]
  ring

theorem weighted_word (x : Bytes) (i n : ℕ) :
    weighted x i (n+4) = Payload.word x i + 4294967296 * weighted x (i+4) n := by
  rw [weighted_byte,weighted_byte,weighted_byte,weighted_byte,Payload.word]
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega

theorem digest_number (b : Block) :
    (value b).val = weighted (bytes b.val) 0 32 := by
  unfold value digest
  rw [finFunctionFinEquiv_apply]
  rfl

#print axioms carry_digit
#print axioms weighted_byte
#print axioms weighted_word
#print axioms digest_number
end
end V2.Refine
