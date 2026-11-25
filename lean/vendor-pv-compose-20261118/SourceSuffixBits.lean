import SourceSparseSuffix
import SourcePortScalars

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis
noncomputable section
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩
local instance : DecidableEq K := Classical.decEq _

def suffixBit (coordinates : Slice K) (i : Nat) : Nat :=
  if coordinates.val[i]! = aspis_core.field.QM31.ONE then 1 else 0

def sparseSuffixNat (coordinates : Slice K) : Nat → Nat :=
  evaluationPrefix (fun i n => 2*n + suffixBit coordinates i) 0

theorem suffix_bit_lt (coordinates : Slice K) (i : Nat) : suffixBit coordinates i < 2 := by
  unfold suffixBit
  split <;> omega

theorem suffix_nat_bound (coordinates : Slice K) (n : Nat) : sparseSuffixNat coordinates n < 2^n := by
  induction n with
  | zero => simp [sparseSuffixNat,evaluationPrefix]
  | succ n ih =>
    have hb := suffix_bit_lt coordinates n
    simpa only [sparseSuffixNat,evaluationPrefix,Nat.pow_succ] using
      (show 2*sparseSuffixNat coordinates n+suffixBit coordinates n < 2^n*2 by omega)

theorem native_append_bit (word64 : PlatformWord64) (s : Usize) (bit : Bool)
    (hs : s.val < 1024) :
    ((Usize.wrapping_shl s 1#u32) ||| core.convert.num.FromUsizeBool.from bit).val =
      2*s.val+(if bit then 1 else 0) := by
  have hshift : (Usize.wrapping_shl s 1#u32).val = 2*s.val := by
    unfold Usize.wrapping_shl
    rw [PVSourcePort.wrapping_shl_nat]
    have hbits : UScalarTy.Usize.numBits = 64 := by simp [UScalarTy.numBits,word64]
    have h1 : (1#u32).val = 1 := rfl
    rw [hbits,h1]
    change (s.val*2)%2^64 = 2*s.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hor : ∀ a b : Usize, (a ||| b).val = a.val ||| b.val :=
    fun a b => BitVec.toNat_or _ _
  rw [hor,hshift]
  cases bit with
  | false => simp [core.convert.num.FromUsizeBool.from]
  | true =>
    have h1 : (core.convert.num.FromUsizeBool.from true).val = 1 := by
      change (1#usize).val = 1
      scalar_tac
    rw [h1]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide : 1 < 2^1) s.val).symm

theorem sparse_suffix_word_value (word64 : PlatformWord64) (coordinates : Slice K)
    (n : Nat) (hn : n ≤ 10) :
    (sparseSuffixWord coordinates n).val = sparseSuffixNat coordinates n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hprev := ih (by omega)
    have hbound : (sparseSuffixWord coordinates n).val < 1024 := by
      rw [hprev]
      have hb := suffix_nat_bound coordinates n
      have hp : 2^n ≤ 1024 := Nat.pow_le_pow_of_le (a := 2) (n := n) (m := 10) (by omega) (by omega)
      omega
    change ((Usize.wrapping_shl (sparseSuffixWord coordinates n) 1#u32) |||
      core.convert.num.FromUsizeBool.from (decide (coordinates.val[n]! = aspis_core.field.QM31.ONE))).val =
        2*sparseSuffixNat coordinates n+suffixBit coordinates n
    rw [native_append_bit word64 _ _ hbound,hprev]
    simp [suffixBit]

theorem append_div_pow (a b k : Nat) (hb : b < 2) :
    (2*a+b)/2^(k+1) = a/2^k := by
  rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,← Nat.div_div_eq_div_mul]
  have hd : (2*a+b)/2 = a := by omega
  rw [hd]

/-- Every suffix bit is identified, not just its numerical bound. -/
theorem sparse_suffix_nat_bit (coordinates : Slice K) (n i : Nat) (hi : i < n) :
    sparseSuffixNat coordinates n / 2^(n-1-i) % 2 = suffixBit coordinates i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hb := suffix_bit_lt coordinates n
    change (2*sparseSuffixNat coordinates n+suffixBit coordinates n)/2^(n+1-1-i)%2 = _
    by_cases heq : i = n
    · subst i
      simp only [Nat.add_sub_cancel_right,Nat.sub_self,Nat.pow_zero,Nat.div_one]
      omega
    · have hit : i < n := by omega
      have hexp : n+1-1-i = (n-1-i)+1 := by omega
      rw [hexp,append_div_pow _ _ _ hb]
      exact ih hit

#print axioms suffix_nat_bound
#print axioms native_append_bit
#print axioms sparse_suffix_word_value
#print axioms append_div_pow
#print axioms sparse_suffix_nat_bit
end
end PVSim.SourceGuard
