import InternalSum
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


def firstTerm (a : U64) (q : U32) :=
  U64.wrapping_sub (U64.wrapping_add a (U64.wrapping_mul 2#u64 P_U64))
    (U64.wrapping_mul 2#u64 (UScalar.cast .U64 q))

def shiftedTerm (sh : U32) (a : U64) (q : U32) :=
  U64.wrapping_add a (U64.wrapping_shl (UScalar.cast .U64 q) sh)

def Diagonal (f : U64 → U32 → U64) (t : M) :=
  ∀ (a : U64) (q : U32), a.val ≤ 24*2147483647 → CanonM31 q →
    ∃ v, red1 (f a q) = Result.ok v ∧ CanonM31 v ∧ absM31 v = (a.val : M) + t * absM31 q

theorem first_term : Diagonal firstTerm (-2) := by
  intro a q ha hq
  have qsmall : q.val < 2147483647 := hq
  have cast : (UScalar.cast .U64 q).val = q.val := core.convert.num.FromU64U32.from_val_eq q
  have val : (firstTerm a q).val = a.val + 2*p - 2*q.val := by
    have hp : (U64.wrapping_mul 2#u64 P_U64).val = 2*p := by rw [P_U64]; decide
    have h : (U64.wrapping_mul 2#u64 (UScalar.cast .U64 q)).val = 2*q.val := by
      rw [u64_mul_no_wrap _ _ (by rw [cast,UScalar.ofNatCore_val_eq]; omega),cast]; rfl
    have sum := u64_add_no_wrap a (U64.wrapping_mul 2#u64 P_U64) (by rw [hp]; change a.val + 2*2147483647 < _; omega)
    rw [firstTerm,u64_sub_no_wrap _ _ (by rw [sum,hp,h]; change _ ≤ a.val + 2*2147483647; omega),sum,hp,h]
  have le : 2*q.val ≤ a.val + 2*p := by change _ ≤ a.val + 2*2147483647; omega
  obtain ⟨v,run,cv,eq⟩ := red1_refines (firstTerm a q) (by
    rw [val]; change a.val + 2*2147483647 - _ ≤ _; omega)
  refine ⟨v,run,cv,?_⟩
  rw [eq,val,Nat.cast_sub le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_self]
  simp [absM31,sub_eq_add_neg]

theorem shifted_term (sh : U32) (small : sh.val ≤ 22) :
    Diagonal (shiftedTerm sh) (2^sh.val) := by
  intro a q ha hq
  have bound : q.val * 2^sh.val ≤ 2147483647 * 4194304 :=
    Nat.mul_le_mul (show q.val ≤ 2147483647 from Nat.le_of_lt hq)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
  have val : (U64.wrapping_shl (UScalar.cast .U64 q) sh).val = q.val * 2^sh.val := by
    change ((UScalar.cast .U64 q).bv <<< (sh.val % 64)).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.mod_eq_of_lt (show sh.val < 64 by omega),Nat.shiftLeft_eq]
    change ((UScalar.cast .U64 q).val * 2^sh.val) % 18446744073709551616 = _
    rw [show (UScalar.cast .U64 q).val = q.val from core.convert.num.FromU64U32.from_val_eq q,
      Nat.mod_eq_of_lt (by omega)]
  have sum : (shiftedTerm sh a q).val = a.val + q.val * 2^sh.val := by
    rw [shiftedTerm,u64_add_no_wrap _ _ (by rw [val]; omega),val]
  obtain ⟨v,run,cv,eq⟩ := red1_refines (shiftedTerm sh a q) (by rw [sum]; omega)
  exact ⟨v,run,cv,by rw [eq,sum,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]; rfl⟩

#print axioms first_term
#print axioms shifted_term
end
end V2.Refine
