import AspisPoolHashArithmeticCells3

/-! Four-word scalar matrix semantics, proved once with symbolic inputs. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
attribute [local step] reduce_exact3

def modWord3 (n : Nat) : U32 := UScalar.ofNatCore (n%2147483647) (by
  have := Nat.mod_lt n (by decide : 0 < 2147483647)
  norm_num [UScalarTy.numBits]
  omega)

def matResult3 (a b c d : U32) : Array U32 4#usize :=
  Array.make 4#usize [modWord3 (2*a.val+3*b.val+c.val+d.val),
    modWord3 (a.val+2*b.val+3*c.val+d.val),modWord3 (a.val+b.val+2*c.val+3*d.val),
    modWord3 (3*a.val+b.val+c.val+2*d.val)]

@[step] theorem mat_exact3 (a b c d : U32) (ha : Canon a) (hb : Canon b) (hc : Canon c) (hd : Canon d) :
    aspis_statement.poseidon2.mat4_lazy_values a b c d ⦃ fun out => out = matResult3 a b c d ⦄ := by
  unfold aspis_statement.poseidon2.mat4_lazy_values
  step*
  apply Aeneas.Std.Array.ext
  simp only [matResult3,Array.make_val,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals apply UScalar.eq_of_val_eq
  all_goals norm_num [Canon,modWord3,UScalar.ofNatCore_val_eq,U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,
    UScalar.cast_val_eq,U64.size,U64.numBits,UScalar.size,UScalarTy.numBits] at *
  all_goals try simp (disch := omega) only [Nat.mod_eq_of_lt] at *
  all_goals simp_all only [UScalar.cast_val_eq,U64.wrapping_add_val_eq,U64.wrapping_mul_val_eq,
    U64.size,U64.numBits,UScalar.size,UScalarTy.numBits]
  all_goals omega

#print axioms mat_exact3
end AspisRefine.PoolHash3
end
