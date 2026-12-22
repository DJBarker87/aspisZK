import DomainPairs
noncomputable section
namespace V2.ClientProof.Domain
open Aeneas Aeneas.Std AspisV2Client f5w24_prover aspis_core.field
open V2.ClientProof.Interval (inc number more ended returned)
open V2.ClientProof.Matrix (Range)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

-- Specialise the arithmetic inductions from prover-refine3/LazyCoinsAndSetup
-- to the PIN-5 client translation.
theorem reduce_u64_ok (x : U64) :
    ∃ r : U32, aspis_core.field.reduce_u64 x = Result.ok r := by
  unfold aspis_core.field.reduce_u64
  simp only [lift, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_add_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.add a b = Result.ok r := by
  unfold aspis_core.field.M31.add
  simp only [lift, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_sub_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.sub a b = Result.ok r := by
  unfold aspis_core.field.M31.sub
  simp only [lift, bind_ok]
  split_ifs <;> exact ⟨_, rfl⟩

theorem m31_mul_ok (a b : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.mul a b = Result.ok r := by
  unfold aspis_core.field.M31.mul
  simp only [lift, bind_ok]
  obtain ⟨r, hr⟩ := reduce_u64_ok (U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b))
  exact ⟨r, by rw [hr, bind_ok]⟩

theorem m31_double_ok (a : aspis_core.field.M31) :
    ∃ r, aspis_core.field.M31.double a = Result.ok r :=
  m31_add_ok a a

theorem cm31_mul_ok (x y : aspis_core.field.CM31) :
    ∃ r, aspis_core.field.CM31.mul x y = Result.ok r := by
  unfold aspis_core.field.CM31.mul
  obtain ⟨m0, hm0⟩ := m31_mul_ok x.a y.a
  obtain ⟨m1, hm1⟩ := m31_mul_ok x.b y.b
  obtain ⟨m2, hm2⟩ := reduce_u64_ok
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a) (core.convert.num.FromU64U32.from y.b)))
  obtain ⟨ma, hma⟩ := m31_sub_ok m0 m1
  obtain ⟨m3, hm3⟩ := m31_sub_ok m2 m0
  obtain ⟨m4, hm4⟩ := m31_sub_ok m3 m1
  refine ⟨{ a := ma, b := m4 }, ?_⟩
  simp only [hm0, hm1, bind_ok, lift, aspis_core.field.M31.reduce_u64, hm2, hma, hm3, hm4]

theorem cm31_square_ok (x : aspis_core.field.CM31) :
    ∃ r, aspis_core.field.CM31.square x = Result.ok r := by
  unfold aspis_core.field.CM31.square
  obtain ⟨m, hm⟩ := reduce_u64_ok
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_sub
        (U64.wrapping_add (core.convert.num.FromU64U32.from x.a) (core.convert.num.FromU64U32.from aspis_core.field.P))
        (core.convert.num.FromU64U32.from x.b)))
  obtain ⟨m1, hm1⟩ := m31_mul_ok x.a x.b
  obtain ⟨m2, hm2⟩ := m31_double_ok m1
  refine ⟨{ a := m, b := m2 }, ?_⟩
  simp only [lift, bind_ok, aspis_core.field.M31.reduce_u64, hm, hm1, hm2]

theorem cm31_pow_loop_ok :
    ∀ (n : ℕ) (exp : U64) (_ : exp.val ≤ n) (base acc : aspis_core.field.CM31),
      ∃ r, aspis_core.field.CM31.pow_loop exp base acc = Result.ok r := by
  intro n; induction n with
  | zero =>
    intro exp hexp base acc
    have h0 : ¬ (exp > 0#u64) := by change ¬ ((0#u64).val < exp.val); have : (0#u64).val = 0 := rfl; omega
    refine ⟨acc, ?_⟩
    unfold aspis_core.field.CM31.pow_loop; rw [loop]
    simp [aspis_core.field.CM31.pow_loop.body, h0]
  | succ n ih =>
    intro exp hexp base acc
    by_cases hgt : exp > 0#u64
    · have hpos : 0 < exp.val := by change (0#u64).val < exp.val at hgt; have : (0#u64).val = 0 := rfl; omega
      have hacc1 : ∃ acc1, (if (exp &&& 1#u64) = 1#u64 then aspis_core.field.CM31.mul acc base else Result.ok acc) = Result.ok acc1 := by
        split_ifs
        · exact cm31_mul_ok acc base
        · exact ⟨acc, rfl⟩
      obtain ⟨acc1, hacc1_eq⟩ := hacc1
      obtain ⟨base1, hbase1_eq⟩ := cm31_square_ok base
      let exp1 := U64.wrapping_shr exp 1#u32
      have hexp1 : exp1.val = exp.val / 2 := by
        change (exp.bv.ushiftRight (1 % 64)).toNat = _
        rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      obtain ⟨r, hr⟩ := ih exp1 (by omega) base1 acc1
      refine ⟨r, ?_⟩
      unfold aspis_core.field.CM31.pow_loop at hr ⊢
      rw [loop]
      have hbody : aspis_core.field.CM31.pow_loop.body exp base acc = Result.ok (.cont (exp1, base1, acc1)) := by
        unfold aspis_core.field.CM31.pow_loop.body
        simp only [hgt, ↓reduceIte, lift, bind_ok, hacc1_eq, hbase1_eq]; rfl
      dsimp only; rw [hbody, bind_ok]; exact hr
    · refine ⟨acc, ?_⟩
      unfold aspis_core.field.CM31.pow_loop; rw [loop]
      simp [aspis_core.field.CM31.pow_loop.body, hgt]

theorem cm31_pow_ok (g : aspis_core.field.CM31) (exp : U64) :
    ∃ r, aspis_core.field.CM31.pow g exp = Result.ok r :=
  cm31_pow_loop_ok exp.val exp le_rfl g aspis_core.field.CM31.ONE


theorem square (v : U32) :
    ∃ m t x, M31.mul v v = .ok m ∧ M31.double m = .ok t ∧ M31.sub t M31.ONE = .ok x := by
  obtain ⟨m,h⟩ := m31_mul_ok v v
  obtain ⟨t,k⟩ := m31_double_ok m
  obtain ⟨x,g⟩ := m31_sub_ok t M31.ONE
  exact ⟨m,t,x,h,k,g⟩

#print axioms cm31_pow_ok
end V2.ClientProof.Domain
