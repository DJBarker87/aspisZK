import AspisPoolHashTreeLoops2

/-! Exact scalar residues for small arithmetic certificates. These reuse
the accepted field refinements and do not identify a hash with a model. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisV8R15.ExactTowerBase

 theorem field_residue3 (z : U32) (n : Nat) (canonical : Canon z)
    (residue : AspisRefine.absM31 z = (n : M31Exact)) : z.val = n % 2147483647 := by
  have value := congrArg ZMod.val residue
  simpa only [AspisRefine.absM31,ZMod.val_natCast,Nat.mod_eq_of_lt canonical] using value

 theorem pool_reduce_same3 (x : U64) :
    aspis_core.field.reduce_u64 x = AspisX1.aspis_core.field.reduce_u64 x := by
  unfold aspis_core.field.reduce_u64 AspisX1.aspis_core.field.reduce_u64
  rw [show aspis_core.field.P = AspisX1.aspis_core.field.P from by
    unfold aspis_core.field.P AspisX1.aspis_core.field.P
    rfl]

 theorem reduce_exact3 (x : U64) :
    aspis_core.field.M31.reduce_u62 x ⦃ fun z => Canon z ∧ z.val = x.val % 2147483647 ⦄ := by
  obtain ⟨z,he,hz,residue⟩ := AspisRefine.reduce_u64_refines x
  simp only [aspis_core.field.M31.reduce_u62,pool_reduce_same3,he,bind_ok,spec_ok]
  exact ⟨hz,field_residue3 z x.val hz residue⟩

 theorem add_exact3 (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.add x y ⦃ fun z => Canon z ∧ z.val = (x.val+y.val)%2147483647 ⦄ := by
  obtain ⟨z,he,hz,residue⟩ := AspisRefine.m31_add_refines x y hx hy
  have same : aspis_core.field.M31.add x y = AspisX1.aspis_core.field.M31.add x y := by
    unfold aspis_core.field.M31.add AspisX1.aspis_core.field.M31.add
    rw [show aspis_core.field.P = AspisX1.aspis_core.field.P from by
      unfold aspis_core.field.P AspisX1.aspis_core.field.P
      rfl]
  rw [same,he,spec_ok]
  refine ⟨hz,field_residue3 z _ hz ?_⟩
  simpa only [AspisRefine.absM31,Nat.cast_add] using residue

 theorem mul_exact3 (x y : U32) (hx : Canon x) (hy : Canon y) :
    aspis_core.field.M31.mul x y ⦃ fun z => Canon z ∧ z.val = (x.val*y.val)%2147483647 ⦄ := by
  obtain ⟨z,he,hz,residue⟩ := AspisRefine.m31_mul_refines x y hx hy
  have same : aspis_core.field.M31.mul x y = AspisX1.aspis_core.field.M31.mul x y := by
    unfold aspis_core.field.M31.mul AspisX1.aspis_core.field.M31.mul
    have red : aspis_core.field.reduce_u64 = AspisX1.aspis_core.field.reduce_u64 := by
      funext a
      exact pool_reduce_same3 a
    rw [red]
  rw [same,he,spec_ok]
  refine ⟨hz,field_residue3 z _ hz ?_⟩
  simpa only [AspisRefine.absM31,Nat.cast_mul] using residue

attribute [local -step] AspisRefine.PoolHash1.mul_spec
attribute [local step] mul_exact3

 theorem pow5_exact3 (x : U32) (hx : Canon x) :
    aspis_statement.poseidon2.pow5 x ⦃ fun z => Canon z ∧
      z.val = (((x.val*x.val)%2147483647 * ((x.val*x.val)%2147483647))%2147483647*x.val)%2147483647 ⦄ := by
  unfold aspis_statement.poseidon2.pow5
  step*
  all_goals simp_all

#print axioms field_residue3
#print axioms pool_reduce_same3
#print axioms reduce_exact3
#print axioms add_exact3
#print axioms mul_exact3
#print axioms pow5_exact3
end AspisRefine.PoolHash3
end
