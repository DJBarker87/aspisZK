import model5.QuinticFG

/-!
# `Prepared` and `ScalarDot` Refinement for Frozen PIN-3 `FGProver`

Refines `Prepared.new`, `Prepared.mul`, `ScalarDot.new`, `ScalarDot.push`, and
`ScalarDot.finish` in `FGProver.Funs` (`54792cd6`), which are used by
`recipient_salt_offsets_24` and `recipient_salt_offsets_from_powers`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace V2Model.Model5.FGArith
open Aeneas Aeneas.Std FGProver V2.Sound
open FGProver.aspis_core.field FGProver.aspis_core.field.quintic
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ### `Prepared.new` and `Prepared.mul` -/

def built (b : Prepared) : Prop :=
  CanonF b.value ∧
  CanonM31 b.m1 ∧ CanonM31 b.m2 ∧ CanonM31 b.m3 ∧ CanonM31 b.m4 ∧
  CanonM31 b.s0 ∧ CanonM31 b.s1 ∧ CanonM31 b.s2 ∧ CanonM31 b.s3 ∧
  absM31 b.m1 = 6 * absM31 (limb b.value 1) ∧ absM31 b.m2 = 6 * absM31 (limb b.value 2) ∧
  absM31 b.m3 = 6 * absM31 (limb b.value 3) ∧ absM31 b.m4 = 6 * absM31 (limb b.value 4) ∧
  absM31 b.s0 = absM31 (limb b.value 0) + absM31 (limb b.value 4) ∧
  absM31 b.s1 = absM31 (limb b.value 1) + absM31 b.m2 ∧
  absM31 b.s2 = absM31 (limb b.value 2) + absM31 b.m3 ∧
  absM31 b.s3 = absM31 (limb b.value 3) + absM31 b.m4

private theorem limb_fit {x : U32} (h : CanonM31 x) :
    Fits (UScalar.cast .U64 x) 2147483647 (absM31 x) := by
  have e : (UScalar.cast .U64 x).val = x.val := core.convert.num.FromU64U32.from_val_eq x
  rw [Fits, e]
  exact ⟨Nat.le_of_lt h, rfl⟩

private theorem six_limb {x : U32} (h : CanonM31 x) :
    ∃ z, red1 (U64.wrapping_mul 6#u64 (UScalar.cast .U64 x)) = Result.ok z ∧
      CanonM31 z ∧ absM31 z = 6 * absM31 x := by
  have t := limb_fit h
  exact reduce_fit (six_fit ⟨le_trans t.1 (by decide), t.2⟩) (by decide)

theorem build_multiplier (y : Quintic) (hy : CanonF y) :
    ∃ b, Prepared.new y = Result.ok b ∧ b.value = y ∧ built b := by
  obtain ⟨a, c, d, e, f⟩ := hy
  obtain ⟨m1, h1, c1, r1⟩ := six_limb c
  obtain ⟨m2, h2, c2, r2⟩ := six_limb d
  obtain ⟨m3, h3, c3, r3⟩ := six_limb e
  obtain ⟨m4, h4, c4, r4⟩ := six_limb f
  obtain ⟨s0, g0, k0, t0⟩ := reduce_fit (sum_fit (limb_fit a) (limb_fit f) (by decide)) (by decide)
  obtain ⟨s1, g1, k1, t1⟩ := reduce_fit (sum_fit (limb_fit c) (limb_fit c2) (by decide)) (by decide)
  obtain ⟨s2, g2, k2, t2⟩ := reduce_fit (sum_fit (limb_fit d) (limb_fit c3) (by decide)) (by decide)
  obtain ⟨s3, g3, k3, t3⟩ := reduce_fit (sum_fit (limb_fit e) (limb_fit c4) (by decide)) (by decide)
  refine ⟨⟨y, m1, m2, m3, m4, s0, s1, s2, s3⟩, ?_, rfl, ⟨a, c, d, e, f⟩, c1, c2, c3, c4,
    k0, k1, k2, k3, r1, r2, r3, r4, t0, t1, t2, t3⟩
  simp only [Prepared.new, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift,
    h1, h2, h3, h4, g0, g1, g2, g3]

private abbrev wide (a b : U32) : U64 :=
  U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 b)

private def dotRaw (x : Quintic) (a b c d e : U32) : U64 :=
  U64.wrapping_add
    (fold64 (U64.wrapping_add (U64.wrapping_add (wide (limb x 0) a)
      (wide (limb x 1) b)) (wide (limb x 2) c)))
    (fold64 (U64.wrapping_add (wide (limb x 3) d) (wide (limb x 4) e)))

private def dotValue (x : Quintic) (a b c d e : M) : M :=
  absM31 (limb x 0) * a + absM31 (limb x 1) * b + absM31 (limb x 2) * c +
    (absM31 (limb x 3) * d + absM31 (limb x 4) * e)

private theorem dot_fit {x : Quintic} (hx : CanonF x) {a b c d e : U32}
    (ha : CanonM31 a) (hb : CanonM31 b) (hc : CanonM31 c) (hd : CanonM31 d) (he : CanonM31 e) :
    Fits (dotRaw x a b c d e) (10737418238 + 10737418238)
      (dotValue x (absM31 a) (absM31 b) (absM31 c) (absM31 d) (absM31 e)) := by
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have hleft := fold_fit (sum_fit (sum_fit (product_fit x0 ha) (product_fit x1 hb)
    (by decide)) (product_fit x2 hc) (by decide))
  have hright := fold_fit (sum_fit (product_fit x3 hd) (product_fit x4 he) (by decide))
  exact sum_fit hleft hright (by decide)

private theorem prepared_dot_product (x : Quintic) (a b c d e : M) :
    eval5 (dotValue x a (6 * e) (6 * d) (6 * c) (6 * b))
      (dotValue x b (a + e) (d + 6 * e) (c + 6 * d) (b + 6 * c))
      (dotValue x c b (a + e) (d + 6 * e) (c + 6 * d))
      (dotValue x d c b (a + e) (d + 6 * e))
      (dotValue x e d c b (a + e)) =
      absF x * eval5 a b c d e := by
  rw [absF, ← eval5_mul]
  unfold dotValue
  congr 1 <;> ring

theorem prepared_mul (b : Prepared) (x : Quintic) (h : built b) (hx : CanonF x) :
    ∃ z, Prepared.mul b x = Result.ok z ∧ CanonF z ∧ absF z = absF x * absF b.value := by
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, m1, m2, m3, m4, s0, s1, s2, s3, r1, r2, r3, r4, t0, t1, t2, t3⟩ := h
  obtain ⟨z0, e0, c0, u0⟩ := reduce_fit (dot_fit hx a0 m4 m3 m2 m1) (by decide)
  obtain ⟨z1, e1, c1, u1⟩ := reduce_fit (dot_fit hx a1 s0 s3 s2 s1) (by decide)
  obtain ⟨z2, e2, c2, u2⟩ := reduce_fit (dot_fit hx a2 a1 s0 s3 s2) (by decide)
  obtain ⟨z3, e3, c3, u3⟩ := reduce_fit (dot_fit hx a3 a2 a1 s0 s3) (by decide)
  obtain ⟨z4, e4, c4, u4⟩ := reduce_fit (dot_fit hx a4 a3 a2 a1 s0) (by decide)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨c0, c1, c2, c3, c4⟩, ?_⟩
  · unfold dotRaw wide at e0 e1 e2 e3 e4
    simp only [Prepared.mul, idx0, idx1, idx2, idx3, idx4, bind_ok, bind_lift, fold_eq,
      e0, e1, e2, e3, e4, five]
  · rw [abs_five, u0, u1, u2, u3, u4, t0, t1, t2, t3, r1, r2, r3, r4, prepared_dot_product]
    rfl

/-! ### `ScalarDot` refinement -/

def DotInv (s : ScalarDot) (n : ℕ) (B : ℕ) (v : F) : Prop :=
  s.count.val = n ∧
  (∀ i < 5, (limb s.sums i).val ≤ B) ∧
  eval5 ((limb s.sums 0).val : M) ((limb s.sums 1).val : M) ((limb s.sums 2).val : M)
    ((limb s.sums 3).val : M) ((limb s.sums 4).val : M) = v

theorem scalarDot_new_inv :
    ∃ s, ScalarDot.new = Result.ok s ∧ DotInv s 0 0 0 := by
  refine ⟨⟨Array.repeat 5#usize 0#u64, 0#usize⟩, rfl, rfl, ?_, ?_⟩
  · intro i hi
    unfold limb
    interval_cases i <;> decide
  · unfold limb eval5
    simp [Array.repeat_val]

private theorem u64_write_at (a : Array U64 5#usize) (i : Usize) (v : U64) (hi : i.val < 5) :
    Array.update a i v = Result.ok (Aeneas.Std.Array.set a i v) := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [Array.update, Aeneas.Std.Array.set, List.getElem?_eq_getElem hlen]

private theorem u64_limb_set_eq (a : Array U64 5#usize) (i : Usize) (v : U64) (hi : i.val < 5) :
    limb (Aeneas.Std.Array.set a i v) i.val = v := by
  have hlen : i.val < a.val.length := by rw [a.property]; exact hi
  simp [limb, Aeneas.Std.Array.set_val_eq, List.getElem?_set_self hlen]

private theorem u64_limb_set_ne (a : Array U64 5#usize) (i : Usize) (v : U64) (j : ℕ)
    (hij : i.val ≠ j) :
    limb (Aeneas.Std.Array.set a i v) j = limb a j := by
  simp [limb, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne hij]

private theorem usize_and3_eq_zero_iff (c : Usize) :
    (c &&& 3#usize) = 0#usize ↔ c.val % 4 = 0 := by
  have hbv : (c &&& 3#usize).val = c.val % 4 := by
    have h1 : (c &&& 3#usize).val = c.val &&& (3#usize).val := by
      cases c with | mk bv =>
      change (bv &&& (3#usize).bv).toNat = bv.toNat &&& (3#usize).bv.toNat
      exact BitVec.toNat_and bv (3#usize).bv
    rw [h1, UScalar.ofNatCore_val_eq, Nat.and_two_pow_sub_one_eq_mod c.val 2]
  constructor
  · intro h; rw [← hbv, h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; rw [hbv]; exact h

theorem scalarDot_push_inv (s : ScalarDot) (x : Quintic) (y : M31)
    {n B : ℕ} {v : F} (hs : DotInv s n B v) (hx : CanonF x) (hy : CanonM31 y)
    (hn : n < 100) (hB : B + 4611686009837453316 < 18446744073709551616) :
    ∃ s', ScalarDot.push s x y = Result.ok s' ∧
      DotInv s' (n + 1)
        (if (n + 1) % 4 = 0 then 10737418238 else B + 4611686009837453316)
        (v + absF x * algebraMap M F (absM31 y)) := by
  obtain ⟨hcnt, hbd, hev⟩ := hs
  obtain ⟨x0, x1, x2, x3, x4⟩ := hx
  have wfit : ∀ i < 5, Fits (U64.wrapping_add (limb s.sums i) (wide (limb x i) y))
      (B + 4611686009837453316) (((limb s.sums i).val : M) + absM31 (limb x i) * absM31 y) := by
    intro i hi
    have hsi : Fits (limb s.sums i) B ((limb s.sums i).val : M) := ⟨hbd i hi, rfl⟩
    have hxi : CanonM31 (limb x i) := by interval_cases i <;> assumption
    exact sum_fit hsi (product_fit hxi hy) hB
  let w0 := U64.wrapping_add (limb s.sums 0) (wide (limb x 0) y)
  let w1 := U64.wrapping_add (limb s.sums 1) (wide (limb x 1) y)
  let w2 := U64.wrapping_add (limb s.sums 2) (wide (limb x 2) y)
  let w3 := U64.wrapping_add (limb s.sums 3) (wide (limb x 3) y)
  let w4 := U64.wrapping_add (limb s.sums 4) (wide (limb x 4) y)
  have h100 : (100 : ℕ) < 2 ^ UScalarTy.Usize.numBits := by
    cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
  let c1 := Usize.wrapping_add s.count 1#usize
  have hcnt1 : c1.val = n + 1 := by
    rw [show c1 = Usize.wrapping_add s.count 1#usize from rfl,
      Usize.wrapping_add_val_eq, UScalar.size_def, UScalar.ofNatCore_val_eq, hcnt]
    exact Nat.mod_eq_of_lt (by omega)
  have ha_eq : ∀ a : Array U64 5#usize, ∀ u0 u1 u2 u3 u4 : U64,
      Aeneas.Std.Array.set (Aeneas.Std.Array.set (Aeneas.Std.Array.set
      (Aeneas.Std.Array.set (Aeneas.Std.Array.set a 0#usize u0) 1#usize u1)
        2#usize u2) 3#usize u3) 4#usize u4 = five u0 u1 u2 u3 u4 := by
    intro a u0 u1 u2 u3 u4
    apply Aeneas.Std.Array.ext
    rw [← expand_five a]
    simp only [five, Aeneas.Std.Array.set_val_eq, Array.make_val, UScalar.ofNatCore_val_eq]
    rfl
  have hmut : ∀ a : Array U64 5#usize, Array.index_mut_usize a 4#usize =
      Result.ok (limb a 4, Aeneas.Std.Array.set a 4#usize) := fun a => by
    simp [Array.index_mut_usize, idx4]
  have hstep :
      ScalarDot.push s x y =
        if (c1 &&& 3#usize) = 0#usize then
          Result.ok ⟨five (fold64 w0) (fold64 w1) (fold64 w2) (fold64 w3) (fold64 w4), c1⟩
        else Result.ok ⟨five w0 w1 w2 w3 w4, c1⟩ := by
    unfold ScalarDot.push
    simp only [idx0, idx1, idx2, idx3, idx4, hmut, bind_ok, bind_lift,
      u64_write_at _ 0#usize _ (by decide), u64_write_at _ 1#usize _ (by decide),
      u64_write_at _ 2#usize _ (by decide), u64_write_at _ 3#usize _ (by decide),
      u64_limb_set_ne _ 0#usize _ 1 (by decide), u64_limb_set_ne _ 0#usize _ 2 (by decide),
      u64_limb_set_ne _ 0#usize _ 3 (by decide), u64_limb_set_ne _ 0#usize _ 4 (by decide),
      u64_limb_set_ne _ 1#usize _ 2 (by decide), u64_limb_set_ne _ 1#usize _ 3 (by decide),
      u64_limb_set_ne _ 1#usize _ 4 (by decide), u64_limb_set_ne _ 2#usize _ 3 (by decide),
      u64_limb_set_ne _ 2#usize _ 4 (by decide), u64_limb_set_ne _ 3#usize _ 4 (by decide)]
    change (if (c1 &&& 3#usize) = 0#usize then _ else _) = _
    split_ifs with hf
    · rw [ha_eq]
      simp only [u64_write_at _ 4#usize _ (by decide), bind_ok, fold_eq, ha_eq]
      rfl
    · rw [ha_eq]
  have hev_add : eval5
      (((limb s.sums 0).val : M) + absM31 (limb x 0) * absM31 y)
      (((limb s.sums 1).val : M) + absM31 (limb x 1) * absM31 y)
      (((limb s.sums 2).val : M) + absM31 (limb x 2) * absM31 y)
      (((limb s.sums 3).val : M) + absM31 (limb x 3) * absM31 y)
      (((limb s.sums 4).val : M) + absM31 (limb x 4) * absM31 y) =
      v + absF x * algebraMap M F (absM31 y) := by
    rw [eval5_add, hev]
    congr 1
    simp only [absF, eval5, map_mul]; ring
  rw [hstep]
  have hiff : (c1 &&& 3#usize) = 0#usize ↔ (n + 1) % 4 = 0 := by
    rw [usize_and3_eq_zero_iff, hcnt1]
  by_cases hmod : (n + 1) % 4 = 0
  · rw [ite_eq_left (hiff.mpr hmod), ite_eq_left hmod]
    refine ⟨_, rfl, hcnt1, ?_, ?_⟩
    · intro i hi
      have hfi := fold_fit (wfit i hi)
      have hli : limb (five (fold64 w0) (fold64 w1) (fold64 w2) (fold64 w3) (fold64 w4)) i =
          fold64 (U64.wrapping_add (limb s.sums i) (wide (limb x i) y)) := by
        interval_cases i <;> rfl
      rw [hli]; exact hfi.1
    · change eval5 ((fold64 w0).val : M) ((fold64 w1).val : M) ((fold64 w2).val : M)
        ((fold64 w3).val : M) ((fold64 w4).val : M) = _
      rw [(fold_fit (wfit 0 (by decide))).2, (fold_fit (wfit 1 (by decide))).2,
        (fold_fit (wfit 2 (by decide))).2, (fold_fit (wfit 3 (by decide))).2,
        (fold_fit (wfit 4 (by decide))).2, hev_add]
  · rw [ite_eq_right (mt hiff.mp hmod), ite_eq_right hmod]
    refine ⟨_, rfl, hcnt1, ?_, ?_⟩
    · intro i hi
      have hli : limb (five w0 w1 w2 w3 w4) i =
          U64.wrapping_add (limb s.sums i) (wide (limb x i) y) := by
        interval_cases i <;> rfl
      rw [hli]; exact (wfit i hi).1
    · change eval5 (w0.val : M) (w1.val : M) (w2.val : M) (w3.val : M) (w4.val : M) = _
      rw [(wfit 0 (by decide)).2, (wfit 1 (by decide)).2, (wfit 2 (by decide)).2,
        (wfit 3 (by decide)).2, (wfit 4 (by decide)).2, hev_add]

theorem red_u64_spec (x : U64) :
    ∃ z, red_u64 x = Result.ok z ∧ CanonM31 z ∧ absM31 z = (x.val : M) := by
  have h1 : Fits (fold64 x) 10737418238 (x.val : M) := fold_fit ⟨le_refl x.val, rfl⟩
  obtain ⟨z, ez, cz, rz⟩ := reduce_fit h1 (by decide)
  refine ⟨z, ?_, cz, rz⟩
  unfold red_u64
  rw [fold_eq, bind_ok]
  exact ez

theorem scalarDot_finish_inv (s : ScalarDot) {n B : ℕ} {v : F} (hs : DotInv s n B v) :
    ∃ z, ScalarDot.finish s = Result.ok z ∧ CanonF z ∧ absF z = v := by
  obtain ⟨_, _, hev⟩ := hs
  obtain ⟨z0, e0, h0, r0⟩ := red_u64_spec (limb s.sums 0)
  obtain ⟨z1, e1, h1, r1⟩ := red_u64_spec (limb s.sums 1)
  obtain ⟨z2, e2, h2, r2⟩ := red_u64_spec (limb s.sums 2)
  obtain ⟨z3, e3, h3, r3⟩ := red_u64_spec (limb s.sums 3)
  obtain ⟨z4, e4, h4, r4⟩ := red_u64_spec (limb s.sums 4)
  refine ⟨five z0 z1 z2 z3 z4, ?_, ⟨h0, h1, h2, h3, h4⟩, ?_⟩
  · simp only [ScalarDot.finish, idx0, idx1, idx2, idx3, idx4, e0, e1, e2, e3, e4, bind_ok, five]
  · rw [abs_five, r0, r1, r2, r3, r4, hev]

#print axioms build_multiplier
#print axioms prepared_mul
#print axioms scalarDot_new_inv
#print axioms scalarDot_push_inv
#print axioms red_u64_spec
#print axioms scalarDot_finish_inv
end
end V2Model.Model5.FGArith
