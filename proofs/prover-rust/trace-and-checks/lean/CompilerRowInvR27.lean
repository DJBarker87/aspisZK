import CompilerRowM31Val27
import CompilerRowOccFree27
import Mathlib.NumberTheory.FermatPsp
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

theorem urem_val27 {ty : UScalarTy} (x y z : UScalar ty) (hy : 0 < y.val) (h : x % y = ok z) :
    z.val = x.val % y.val := by
  have hs := UScalar.rem_spec x (y := y) (by omega)
  rw [h] at hs
  have he := (Aeneas.Std.WP.spec_ok z).mp hs
  exact he

theorem shr1_val27 (e : U64) : (U64.wrapping_shr e 1#u32).val = e.val / 2 := by
  change (e.bv.ushiftRight (1 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem and1_val27 (e : U64) : (e &&& 1#u64).val = e.val % 2 := by
  rw [UScalar.val_and]
  change e.val &&& 1 = _
  exact Nat.and_one_is_mod _

theorem mulmod_val27 (a b c : U64) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : U64.wrapping_mul a b % UScalar.cast .U64 aspis_core.field.P = ok c) :
    c.val = a.val * b.val % 2147483647 := by
  have hP : (UScalar.cast .U64 aspis_core.field.P).val = 2147483647 := by
    rw [U32.cast_U64_val_eq]; exact P_val27
  rw [urem_val27 _ _ c (by rw [hP]; omega) h, hP, U64.wrapping_mul_val_eq, UScalar.size_def]
  have : a.val * b.val < 18446744073709551616 := by
    have := Nat.mul_lt_mul'' ha hb; omega
  change a.val * b.val % 18446744073709551616 % 2147483647 = _
  rw [Nat.mod_eq_of_lt this]

theorem invr_loop27 (T : Nat) :
    ∀ (s : U64 × U64 × U64), s.1.val < 2147483647 → s.2.2.val < 2147483647 →
      s.2.2.val * s.1.val ^ s.2.1.val % 2147483647 = T →
      I1.Returns (fun y : U64 => y.val = T) (inv_r_loop s.1 s.2.1 s.2.2) := by
  intro s hb ha hi
  unfold inv_r_loop
  refine I1.loop_return_invariant
    (fun s : U64 × U64 × U64 => inv_r_loop.body s.1 s.2.1 s.2.2)
    (fun s : U64 × U64 × U64 => s.1.val < 2147483647 ∧ s.2.2.val < 2147483647 ∧
      s.2.2.val * s.1.val ^ s.2.1.val % 2147483647 = T)
    (fun y : U64 => y.val = T) ?_ s ⟨hb, ha, hi⟩
  rintro ⟨b, e, acc⟩ ⟨hb, ha, hi⟩ r hr
  dsimp only at hb ha hi
  unfold inv_r_loop.body at hr
  by_cases he : e > 0#u64
  · simp only [he, ↓reduceIte, lift, bind_ok] at hr
    have ev : 0 < e.val := by simpa [UScalar.lt_equiv] using he
    have hand := and1_val27 e
    obtain ⟨acc1, hacc1, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨b1, hb1, hr⟩ := I1.bind_returns _ _ _ hr
    have vb1 := mulmod_val27 b b b1 hb hb (by simpa only [lift, bind_ok] using hb1)
    cases Result.ok_injective hr
    have vE : (U64.wrapping_shr e 1#u32).val = e.val / 2 := shr1_val27 e
    have b1lt : b1.val < 2147483647 := by rw [vb1]; exact Nat.mod_lt _ (by omega)
    by_cases hodd : (e &&& 1#u64) = 1#u64
    · simp only [hodd, ↓reduceIte] at hacc1
      have va := mulmod_val27 acc b acc1 ha hb hacc1
      have a1lt : acc1.val < 2147483647 := by rw [va]; exact Nat.mod_lt _ (by omega)
      have hoddv : e.val % 2 = 1 := by
        have := congrArg UScalar.val hodd
        rw [hand] at this; simpa using this
      refine ⟨b1lt, a1lt, ?_⟩
      show acc1.val * b1.val ^ (U64.wrapping_shr e 1#u32).val % 2147483647 = T
      rw [vE, ← hi]
      obtain ⟨k, hk⟩ : ∃ k, e.val = 2 * k + 1 := ⟨e.val / 2, by omega⟩
      have hk2 : e.val / 2 = k := by omega
      rw [hk2, hk, va, vb1]
      have m1 : (acc.val * b.val % 2147483647) ≡ acc.val * b.val [MOD 2147483647] := Nat.mod_modEq _ _
      have m2 : (b.val * b.val % 2147483647) ^ k ≡ (b.val * b.val) ^ k [MOD 2147483647] :=
        (Nat.mod_modEq _ _).pow k
      have := m1.mul m2
      have e1 : acc.val * b.val * (b.val * b.val) ^ k = acc.val * b.val ^ (2 * k + 1) := by ring
      rw [e1] at this
      exact this
    · simp only [hodd, ↓reduceIte] at hacc1
      have hacc := Result.ok_injective hacc1
      subst hacc
      have hevenv : e.val % 2 = 0 := by
        have h1 : ¬ (e.val % 2 = 1) := fun hh => hodd (UScalar.eq_of_val_eq (by rw [hand, hh]; rfl))
        omega
      refine ⟨b1lt, ha, ?_⟩
      show acc.val * b1.val ^ (U64.wrapping_shr e 1#u32).val % 2147483647 = T
      rw [vE, ← hi]
      obtain ⟨k, hk⟩ : ∃ k, e.val = 2 * k := ⟨e.val / 2, by omega⟩
      have hk2 : e.val / 2 = k := by omega
      rw [hk2, hk, vb1]
      have m2 : (b.val * b.val % 2147483647) ^ k ≡ (b.val * b.val) ^ k [MOD 2147483647] :=
        (Nat.mod_modEq _ _).pow k
      have := (Nat.ModEq.refl acc.val).mul m2
      have e1 : acc.val * (b.val * b.val) ^ k = acc.val * b.val ^ (2 * k) := by ring
      rw [e1] at this
      exact this
  · simp only [he, ↓reduceIte] at hr
    cases Result.ok_injective hr
    have e0 : e.val = 0 := by
      have : ¬ (0 < e.val) := fun hh => he (by simpa [UScalar.lt_equiv] using hh)
      omega
    show acc.val = T
    rw [e0] at hi
    simpa [Nat.mod_eq_of_lt ha] using hi

theorem invr_spec27 (x y : U32) (hx : x.val < 2147483647) (hx0 : x.val ≠ 0)
    (h : inv_r x = ok y) : y.val < 2147483647 ∧ x.val * y.val % 2147483647 = 1 := by
  unfold inv_r at h
  simp only [lift, bind_ok] at h
  obtain ⟨b, hbq, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨acc, hacc, h⟩ := I1.bind_returns _ _ _ h
  have hP : (UScalar.cast .U64 aspis_core.field.P).val = 2147483647 := by
    rw [U32.cast_U64_val_eq]; exact P_val27
  have vb : b.val = x.val := by
    rw [urem_val27 _ _ b (by rw [hP]; omega) hbq, hP, U32.cast_U64_val_eq]
    exact Nat.mod_eq_of_lt hx
  have ve : (UScalar.cast .U64 (U32.wrapping_sub aspis_core.field.P 2#u32)).val = 2147483645 := by
    rw [U32.cast_U64_val_eq, I1.sub32_no_wrap _ _ (by rw [P_val27]; decide), P_val27]
    rfl
  have hl := invr_loop27 (x.val ^ 2147483645 % 2147483647) (b, UScalar.cast .U64 (U32.wrapping_sub aspis_core.field.P 2#u32), 1#u64) (by rw [vb]; exact hx) (by show (1#u64).val < 2147483647; decide)
    (by
      show 1 * b.val ^ (UScalar.cast .U64 (U32.wrapping_sub aspis_core.field.P 2#u32)).val % 2147483647 = _
      rw [ve, vb]; simp) acc hacc
  have yv := Result.ok_injective h
  have accv : acc.val = x.val ^ 2147483645 % 2147483647 := hl
  have acclt : acc.val < 2147483647 := by rw [accv]; exact Nat.mod_lt _ (by omega)
  have hn : acc.val < 2^UScalarTy.U32.numBits := by
    change acc.val < 4294967296; omega
  have yval : y.val = acc.val := by
    rw [← yv]; exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 acc hn
  rw [yval]
  refine ⟨acclt, ?_⟩
  rw [accv]
  have cop : Nat.Coprime 2147483647 x.val :=
    (Nat.Prime.coprime_iff_not_dvd prime_m31_27).2 (fun hd => hx0 (Nat.eq_zero_of_dvd_of_lt hd hx))
  have ft := Nat.ModEq.pow_totient cop.symm
  rw [Nat.totient_prime prime_m31_27] at ft
  have c1 : x.val * (x.val ^ 2147483645 % 2147483647) ≡ x.val * x.val ^ 2147483645 [MOD 2147483647] :=
    (Nat.ModEq.refl x.val).mul (Nat.mod_modEq _ _)
  have e1 : x.val * x.val ^ 2147483645 = x.val ^ (2147483647 - 1) := by
    rw [← pow_succ']
  have := c1.trans (e1 ▸ ft)
  simpa [Nat.ModEq] using this

#print axioms invr_spec27
end I2
