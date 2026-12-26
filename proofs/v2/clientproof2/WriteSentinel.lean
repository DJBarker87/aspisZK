import WriteValues
namespace V2.ClientProof.Matrix
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open V2.Funds.BoundedCollision
open Perm (StateCanonical)
open V2.ClientProof.Interval (inc number more ended)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem half (e : U32) : (U32.wrapping_shr e 1#u32).val = e.val / 2 := by
  change (e.bv >>> (1 : Nat)).toNat = e.bv.toNat / 2
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem power (e x a : U32) (cx : x.val < P24) (ca : a.val < P24) :
    ∃ y, m31_inv_24_loop x a e = .ok y ∧ y.val < P24 ∧
      (y.val : M24) = a.val * (x.val : M24)^e.val := by
  unfold m31_inv_24_loop
  rw [loop.eq_1]
  by_cases h : e > 0#u32
  · have ne : 0 < e.val := h
    have mul : aspis_core.field.M31.mul = AspisV2Pool.aspis_core.field.M31.mul := by
      with_unfolding_all rfl
    obtain ⟨b,hb,cb,eb⟩ := Perm.m31_mul_spec cx cx
    obtain ⟨u,hu,cu,eu⟩ : ∃ u, (if (e &&& 1#u32) = 1#u32 then
          AspisV2Pool.aspis_core.field.M31.mul a x else Result.ok a) = .ok u ∧ u.val < P24 ∧
          (u.val : M24) = a.val * (x.val : M24)^(e.val % 2) := by
      split
      · next odd =>
          have m := congrArg UScalar.val odd
          simp at m
          rw [m,pow_one]
          exact Perm.m31_mul_spec ca cx
      next even =>
        have m : e.val % 2 ≠ 1 := fun eq => even (UScalar.eq_of_val_eq (by simp [eq]))
        rw [show e.val % 2 = 0 by omega,pow_zero,mul_one]
        exact ⟨a,rfl,ca,rfl⟩
    obtain ⟨y,hy,cy,ey⟩ := power (U32.wrapping_shr e 1#u32) b u cb cu
    unfold m31_inv_24_loop at hy
    refine ⟨y,?_,cy,?_⟩
    · simp only [m31_inv_24_loop.body,h,ite_true,lift,mul,bind_ok,hu,hb]
      simpa only [m31_inv_24_loop.body,lift,mul,bind_ok] using hy
    rw [ey,eb,eu,half,← pow_two,← pow_mul,mul_assoc,← pow_add,Nat.mod_add_div]
  have z : e.val = 0 := Nat.eq_zero_of_not_pos h
  exact ⟨a,by simp only [m31_inv_24_loop.body,h,ite_false,bind_ok],ca,by rw [z,pow_zero,mul_one]⟩
termination_by e.val
decreasing_by rw [half]; omega

theorem inverse (x : U32) (cx : x.val < P24) :
    ∃ y, m31_inv_24 x = .ok y ∧ y.val < P24 ∧ (y.val : M24) = (x.val : M24)^(P24-2) := by
  have hp : aspis_core.field.P.val = P24 := by with_unfolding_all rfl
  obtain ⟨y,h,c,e⟩ := power (U32.wrapping_sub aspis_core.field.P 2#u32) x
    aspis_core.field.M31.ONE cx (by with_unfolding_all decide)
  refine ⟨y,by simp only [m31_inv_24,lift,bind_ok,h],c,?_⟩
  have one : aspis_core.field.M31.ONE.val = 1 := by with_unfolding_all rfl
  rw [e,one,Nat.cast_one,one_mul,U32.wrapping_sub,difference _ _ (by rw [hp]; decide),hp]
  rfl

theorem sentinelRow : SENTINEL_ROW_24 = .ok 1019#usize := by
  obtain ⟨x,hx,n⟩ := fromSpec (UScalar.mul_spec (x := 63#usize) (y := 16#usize) (by scalar_tac))
  obtain ⟨y,hy,m⟩ := fromSpec (UScalar.add_spec (x := x) (y := 11#usize) (by scalar_tac))
  unfold SENTINEL_ROW_24
  rw [hx,bind_ok,hy]
  exact congrArg Result.ok (UScalar.val_eq_imp y _ (by rw [m,n]; rfl))

theorem sentinels (t : CTrace) (a b : U32) (g : Good t) (ca : a.val < P24) (cb : b.val < P24) :
    ∃ u, write_sentinels_24 t a b = .ok u ∧ Good u := by
  obtain ⟨_,ha,da,_⟩ := inverse a ca
  obtain ⟨_,hb,db,_⟩ := inverse b cb
  obtain ⟨_,_,p0,q0,g0,_⟩ := put t.state 0#usize 1019#usize _ g.1 (by decide) (by decide) ca
  obtain ⟨_,_,p1,q1,g1,_⟩ := put _ 1#usize 1019#usize _ g0 (by decide) (by decide) da
  obtain ⟨_,_,p2,q2,g2,_⟩ := put _ 2#usize 1019#usize _ g1 (by decide) (by decide) cb
  obtain ⟨_,_,p3,q3,g3,_⟩ := put _ 3#usize 1019#usize _ g2 (by decide) (by decide) db
  simp only [write_sentinels_24,sentinelRow,ha,hb,uncurry,bind_ok,p0,q0,p1,q1,p2,q2,p3,q3]
  exact ⟨_,rfl,g3,g.2⟩

#print axioms inverse
#print axioms sentinels
end V2.ClientProof.Matrix
