import Sums
import Multiply
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound
open AspisV2.aspis_core.field.quintic AspisV2.aspis_r1_cost_probe
noncomputable section

abbrev Multiplier := AspisV2.aspis_core.field.quintic.Prepared

def built (b : Multiplier) :=
  CanonF b.value ∧
  CanonM31 b.m1 ∧ CanonM31 b.m2 ∧ CanonM31 b.m3 ∧ CanonM31 b.m4 ∧
  CanonM31 b.s0 ∧ CanonM31 b.s1 ∧ CanonM31 b.s2 ∧ CanonM31 b.s3 ∧
  absM31 b.m1 = 6*absM31 (limb b.value 1) ∧ absM31 b.m2 = 6*absM31 (limb b.value 2) ∧
  absM31 b.m3 = 6*absM31 (limb b.value 3) ∧ absM31 b.m4 = 6*absM31 (limb b.value 4) ∧
  absM31 b.s0 = absM31 (limb b.value 0) + absM31 (limb b.value 4) ∧
  absM31 b.s1 = absM31 (limb b.value 1) + absM31 b.m2 ∧
  absM31 b.s2 = absM31 (limb b.value 2) + absM31 b.m3 ∧
  absM31 b.s3 = absM31 (limb b.value 3) + absM31 b.m4

theorem limb_fit {x : U32} (h : CanonM31 x) :
    Fits (UScalar.cast .U64 x) 2147483647 (absM31 x) := by
  have e : (UScalar.cast .U64 x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
  rw [Fits,e]
  exact ⟨Nat.le_of_lt h,rfl⟩

theorem six_limb {x : U32} (h : CanonM31 x) :
    ∃ z, red1 (U64.wrapping_mul 6#u64 (UScalar.cast .U64 x)) = Result.ok z ∧
      CanonM31 z ∧ absM31 z = 6*absM31 x := by
  have t := limb_fit h
  exact reduce_fit (six_fit ⟨le_trans t.1 (by decide),t.2⟩) (by decide)

theorem build_multiplier (y : Quintic) (hy : CanonF y) :
    ∃ b, aspis_core.field.quintic.Prepared.new y = Result.ok b ∧ b.value = y ∧ built b := by
  obtain ⟨a,c,d,e,f⟩ := hy
  obtain ⟨m1,h1,c1,r1⟩ := six_limb c
  obtain ⟨m2,h2,c2,r2⟩ := six_limb d
  obtain ⟨m3,h3,c3,r3⟩ := six_limb e
  obtain ⟨m4,h4,c4,r4⟩ := six_limb f
  obtain ⟨s0,g0,k0,t0⟩ := reduce_fit (sum_fit (limb_fit a) (limb_fit f) (by decide)) (by decide)
  obtain ⟨s1,g1,k1,t1⟩ := reduce_fit (sum_fit (limb_fit c) (limb_fit c2) (by decide)) (by decide)
  obtain ⟨s2,g2,k2,t2⟩ := reduce_fit (sum_fit (limb_fit d) (limb_fit c3) (by decide)) (by decide)
  obtain ⟨s3,g3,k3,t3⟩ := reduce_fit (sum_fit (limb_fit e) (limb_fit c4) (by decide)) (by decide)
  refine ⟨⟨y,m1,m2,m3,m4,s0,s1,s2,s3⟩,?_,rfl,⟨a,c,d,e,f⟩,c1,c2,c3,c4,k0,k1,k2,k3,
    r1,r2,r3,r4,t0,t1,t2,t3⟩
  simp only [aspis_core.field.quintic.Prepared.new,idx0,idx1,idx2,idx3,idx4,bind_ok,
    bind_lift,h1,h2,h3,h4,g0,g1,g2,g3]

#print axioms limb_fit
#print axioms six_limb
#print axioms build_multiplier
end
end V2.Refine
