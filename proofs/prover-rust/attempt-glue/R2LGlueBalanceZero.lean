import R2LGlueBalanceOk
import R2LGlueActiveRowMasks
import R2LEffectsGmSourceD
import R2LExitsInactiveBalance
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open PTOP.R2L.Material PTOP.R2L.Gm PTOP.R2L.Exits

/-!
# Inactive-Row Balance Guarantees (Discharging Exits #3b, #7, #8, #9, #10, #11)

Proves:
- `balanceM31Table_inactive_sum_zero`: any `M31` column balanced by `balanceM31Table` has
  `prover.inactive_sum_m31 balanced masks = ok M31.ZERO` (discharges #7 `c1BalanceFailed` and
  #8 `maskBalanceFailed` via `count_inactive_balanced_c1_16` / `count_inactive_balanced_mask_only_10`).
- `balanceTable_inactive_sum_zero`: any `QM31` column balanced by `balanceTable` has
  `prover.inactive_sum_k balanced masks = ok QM31.ZERO` (discharges #10 `gBalanceFailed` and
  #11 `h1BalanceFailed`).
- `balanceZeroFactorD_ok_and_zero`: for `masks = COPY_ACTIVE_ROW_MASKS`, `balanceZeroFactorD`
  ALWAYS succeeds on a length-1024 canonical `sampled : Vec QM31`, preserves length `1024` and
  canonicality, and produces `prover.inactive_sum_k (Vec.deref d_vec) masks = ok QM31.ZERO`
  (discharges #3b `balanceZeroFactorD` failure and #9 `dBalanceFailed`).
-/

abbrev pM31 : Nat := 2147483647

def CanonM31 (x : aspis_core.field.M31) : Prop := x.val < pM31

def CanonQM31 (q : aspis_core.field.QM31) : Prop :=
  CanonM31 q.c0.a ∧ CanonM31 q.c0.b ∧ CanonM31 q.c1.a ∧ CanonM31 q.c1.b

theorem m31_zero_val : aspis_core.field.M31.ZERO.val = 0 := by
  unfold aspis_core.field.M31.ZERO; rfl

theorem m31_zero_canon : CanonM31 aspis_core.field.M31.ZERO := by
  unfold CanonM31 pM31; rw [m31_zero_val]; decide

theorem qm31_zero_canon : CanonQM31 aspis_core.field.QM31.ZERO := by
  unfold CanonQM31 aspis_core.field.QM31.ZERO
  exact ⟨by unfold CanonM31 pM31; decide, by unfold CanonM31 pM31; decide,
    by unfold CanonM31 pM31; decide, by unfold CanonM31 pM31; decide⟩

theorem mem_of_mem_set {α : Type} {l : List α} {i : Nat} {a x : α}
    (h : x ∈ l.set i a) : x ∈ l ∨ x = a := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  by_cases hji : j = i
  · subst hji; right; simp
  · left
    have hlt : j < l.length := by simpa using hj
    rw [List.getElem_set_ne (Ne.symm hji)]
    exact List.getElem_mem hlt

private theorem m31_add_canon (a b : aspis_core.field.M31)
    (ha : CanonM31 a) (hb : CanonM31 b) :
    ∃ c, aspis_core.field.M31.add a b = ok c ∧
      c.val = (a.val + b.val) % pM31 ∧ CanonM31 c := by
  unfold aspis_core.field.M31.add
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hpv : (2147483647#u32).val = 2147483647 := rfl
  have hadd : (Std.U32.wrapping_add a b).val = a.val + b.val := by
    change (a.val + b.val) % (2 ^ 32) = a.val + b.val
    exact Nat.mod_eq_of_lt (by unfold CanonM31 pM31 at ha hb; omega)
  simp only [lift, bind_ok]
  by_cases hge : Std.U32.wrapping_add a b ≥ aspis_core.field.P
  · have hge_nat : 2147483647 ≤ a.val + b.val := by
      have := (UScalar.le_equiv _ _).mp hge
      rw [hp, hpv, hadd] at this; exact this
    have hsub : (Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P).val =
        a.val + b.val - 2147483647 := by
      have h1 : (Std.U32.wrapping_sub (Std.U32.wrapping_add a b) aspis_core.field.P).val =
          (2 ^ 32 - aspis_core.field.P.val + (Std.U32.wrapping_add a b).val) % 2 ^ 32 :=
        BitVec.toNat_sub (Std.U32.wrapping_add a b).bv aspis_core.field.P.bv
      rw [h1, hp, hpv, hadd]
      unfold CanonM31 pM31 at ha hb; omega
    refine ⟨_, by rw [if_pos hge], ?_, ?_⟩
    · rw [hsub]; unfold pM31; unfold CanonM31 pM31 at ha hb; omega
    · unfold CanonM31 pM31 at ha hb ⊢; rw [hsub]; omega
  · have hlt_nat : a.val + b.val < 2147483647 := by
      have : ¬ (aspis_core.field.P.val ≤ (Std.U32.wrapping_add a b).val) :=
        fun h => hge ((UScalar.le_equiv _ _).mpr h)
      rw [hp, hpv, hadd] at this; omega
    refine ⟨_, by rw [if_neg hge], ?_, ?_⟩
    · rw [hadd]; unfold pM31; exact (Nat.mod_eq_of_lt hlt_nat).symm
    · unfold CanonM31 pM31; rw [hadd]; exact hlt_nat

private theorem m31_sub_zero_canon (s : aspis_core.field.M31) (hs : CanonM31 s) :
    ∃ r, aspis_core.field.M31.sub aspis_core.field.M31.ZERO s = ok r ∧
      (r.val + s.val) % pM31 = 0 ∧ CanonM31 r := by
  unfold aspis_core.field.M31.sub
  have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
  have hpv : (2147483647#u32).val = 2147483647 := rfl
  have hz : aspis_core.field.M31.ZERO.val = 0 := m31_zero_val
  have h1 : (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P).val = 2147483647 := by
    change (aspis_core.field.M31.ZERO.val + aspis_core.field.P.val) % 2 ^ 32 = 2147483647
    rw [hz, hp, hpv]
  have h2 : (Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s).val =
      2147483647 - s.val := by
    rw [show (Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s).val =
        (2 ^ 32 - s.val + (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P).val) % 2 ^ 32 from
        BitVec.toNat_sub _ _, h1]
    unfold CanonM31 pM31 at hs; omega
  simp only [lift, bind_ok]
  by_cases hs0 : s.val = 0
  · have hge : Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s ≥
        aspis_core.field.P := (UScalar.le_equiv _ _).mpr (by rw [h2, hp, hpv, hs0])
    have hsub : (Std.U32.wrapping_sub
        (Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s)
        aspis_core.field.P).val = 0 := by
      rw [show (Std.U32.wrapping_sub _ aspis_core.field.P).val =
          (2 ^ 32 - aspis_core.field.P.val +
            (Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s).val) % 2 ^ 32
          from BitVec.toNat_sub _ _, h2, hp, hpv, hs0]; decide
    refine ⟨_, by rw [if_pos hge], ?_, ?_⟩
    · rw [hsub, hs0]; rfl
    · unfold CanonM31 pM31; rw [hsub]; decide
  · have hnotge : ¬ (Std.U32.wrapping_sub (Std.U32.wrapping_add aspis_core.field.M31.ZERO aspis_core.field.P) s ≥
        aspis_core.field.P) := by
      intro hge
      have := (UScalar.le_equiv _ _).mp hge
      rw [h2, hp, hpv] at this; omega
    refine ⟨_, by rw [if_neg hnotge], ?_, ?_⟩
    · rw [h2]; unfold pM31; unfold CanonM31 pM31 at hs; omega
    · unfold CanonM31 pM31 at hs ⊢; rw [h2]; omega

theorem qm31_add_canon (a b : aspis_core.field.QM31)
    (ha : CanonQM31 a) (hb : CanonQM31 b) :
    ∃ c, aspis_core.field.QM31.add a b = ok c ∧
      c.c0.a.val = (a.c0.a.val + b.c0.a.val) % pM31 ∧
      c.c0.b.val = (a.c0.b.val + b.c0.b.val) % pM31 ∧
      c.c1.a.val = (a.c1.a.val + b.c1.a.val) % pM31 ∧
      c.c1.b.val = (a.c1.b.val + b.c1.b.val) % pM31 ∧
      CanonQM31 c := by
  obtain ⟨r0a, h0a, v0a, c0a⟩ := m31_add_canon a.c0.a b.c0.a ha.1 hb.1
  obtain ⟨r0b, h0b, v0b, c0b⟩ := m31_add_canon a.c0.b b.c0.b ha.2.1 hb.2.1
  obtain ⟨r1a, h1a, v1a, c1a⟩ := m31_add_canon a.c1.a b.c1.a ha.2.2.1 hb.2.2.1
  obtain ⟨r1b, h1b, v1b, c1b⟩ := m31_add_canon a.c1.b b.c1.b ha.2.2.2 hb.2.2.2
  refine ⟨{ c0 := { a := r0a, b := r0b }, c1 := { a := r1a, b := r1b } }, ?_, v0a, v0b, v1a, v1b,
    ⟨c0a, c0b, c1a, c1b⟩⟩
  unfold aspis_core.field.QM31.add aspis_core.field.CM31.add
  simp [h0a, h0b, h1a, h1b]

theorem qm31_sub_zero_canon (s : aspis_core.field.QM31) (hs : CanonQM31 s) :
    ∃ r, aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO s = ok r ∧
      (r.c0.a.val + s.c0.a.val) % pM31 = 0 ∧
      (r.c0.b.val + s.c0.b.val) % pM31 = 0 ∧
      (r.c1.a.val + s.c1.a.val) % pM31 = 0 ∧
      (r.c1.b.val + s.c1.b.val) % pM31 = 0 ∧
      CanonQM31 r := by
  obtain ⟨r0a, h0a, v0a, c0a⟩ := m31_sub_zero_canon s.c0.a hs.1
  obtain ⟨r0b, h0b, v0b, c0b⟩ := m31_sub_zero_canon s.c0.b hs.2.1
  obtain ⟨r1a, h1a, v1a, c1a⟩ := m31_sub_zero_canon s.c1.a hs.2.2.1
  obtain ⟨r1b, h1b, v1b, c1b⟩ := m31_sub_zero_canon s.c1.b hs.2.2.2
  refine ⟨{ c0 := { a := r0a, b := r0b }, c1 := { a := r1a, b := r1b } }, ?_, v0a, v0b, v1a, v1b,
    ⟨c0a, c0b, c1a, c1b⟩⟩
  unfold aspis_core.field.QM31.sub aspis_core.field.CM31.sub aspis_core.field.QM31.ZERO
  have hm0 : (0#u32 : aspis_core.field.M31) = aspis_core.field.M31.ZERO := by
    unfold aspis_core.field.M31.ZERO; rfl
  simp only [hm0, h0a, h0b, h1a, h1b, bind_ok]

theorem usize_add_one_lt (_platform : I1.PlatformWord64) (row : Usize) (h : row.val < 1024) :
    (Std.Usize.wrapping_add row 1#usize).val = row.val + 1 :=
  PlatformWord.usize_wrapping_add_one row (by omega)

theorem u32_add_one_lt (bit : U32) (h : bit.val < 1024) :
    (Std.U32.wrapping_add bit 1#u32).val = bit.val + 1 := by
  change (bit.val + 1) % (2 ^ 32) = bit.val + 1
  exact Nat.mod_eq_of_lt (by omega)

theorem mask_bit_check_eq (_platform : I1.PlatformWord64)
    (masks : Array U16 64#usize) (row : Usize) (bit : U32)
    (hrow : row.val < 1024) (hbit : bit.val = row.val) :
    let i1 := Std.Usize.wrapping_shr row 4#u32
    let i3 := bit &&& 15#u32
    let i4 := Std.U16.wrapping_shl 1#u16 i3
    ∃ i2, Array.index_usize masks i1 = ok i2 ∧
      (((i2 &&& i4) = 0#u16) ↔ !Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)) := by
  intro i1 i3 i4
  have hi1_val : i1.val = row.val / 16 := by
    have hshr := PlatformWord.usize_wrapping_shr_val row 4#u32 (by decide)
    have h4 : (4#u32).val = 4 := rfl
    rw [h4] at hshr
    exact hshr
  have h64 : (64#usize).val = 64 := rfl
  have hi1_lt : i1.val < masks.val.length := by rw [masks.property, h64, hi1_val]; omega
  obtain ⟨i2, hi2, hi2_eq⟩ := I2.spec_to_ok29 (Array.index_usize_spec masks i1 hi1_lt)
  have hi2_val : i2 = masks.val[row.val / 16]! := by
    rw [hi2_eq, List.getElem!_eq_getElem?_getD, ← hi1_val, List.getElem?_eq_getElem hi1_lt]; rfl
  refine ⟨i2, hi2, ?_⟩
  have hi3_val : i3.val = row.val % 16 := by
    have h15 : (15#u32).val = 15 := rfl
    have hand : i3.val = bit.val &&& (15#u32).val := BitVec.toNat_and bit.bv (15#u32).bv
    rw [hand, hbit, h15]
    simpa using Nat.and_two_pow_sub_one_eq_mod row.val 4
  have hi4_val : i4.val = 1 <<< (row.val % 16) := by
    have hlt16 : row.val % 16 < 16 := Nat.mod_lt _ (by decide)
    have hsh : i4.val = ((1#u16).bv <<< (i3.val % 16)).toNat := rfl
    rw [hsh, BitVec.toNat_shiftLeft, hi3_val, Nat.mod_eq_of_lt hlt16]
    have h1v : (1#u16).bv.toNat = 1 := rfl
    rw [h1v]
    have hpow : 1 <<< (row.val % 16) < 2 ^ 16 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_lt_pow_right (by decide) hlt16
    exact Nat.mod_eq_of_lt hpow
  have hand_val : (i2 &&& i4).val = i2.val &&& (1 <<< (row.val % 16)) := by
    have := BitVec.toNat_and i2.bv i4.bv
    rw [← hi4_val]; exact this
  have hzero_iff : (i2 &&& i4) = 0#u16 ↔ (i2 &&& i4).val = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; exact h
  rw [hzero_iff, hand_val, hi2_val]
  have htb : (masks.val[row.val / 16]!).val &&& (1 <<< (row.val % 16)) = 0 ↔
      Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = false := by
    constructor
    · intro h0
      have := congrArg (fun x => Nat.testBit x (row.val % 16)) h0
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, le_refl, decide_true, Nat.sub_self,
        Bool.true_and, Nat.zero_testBit] at this
      have ht10 : Nat.testBit 1 0 = true := rfl
      rw [ht10, Bool.and_true] at this
      exact this
    · intro hfalse
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
      by_cases hk : k = row.val % 16
      · subst hk; rw [hfalse]; simp
      · by_cases hle : row.val % 16 ≤ k
        · have hnz : k - row.val % 16 ≠ 0 := by omega
          have ht1 : Nat.testBit 1 (k - row.val % 16) = false := by
            cases hm : k - row.val % 16 with
            | zero => omega
            | succ m => exact Nat.testBit_lt_two_pow (by
                calc 1 < 2 ^ 1 := by decide
                _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega))
          rw [ht1]; simp
        · simp [hle]
  rw [htb]
  cases Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) <;> simp

/-- Pure Nat sum of `f (values[r])` over `r ∈ [start, start+n)` with `pred r = true`. -/
def natSumFrom {A : Type} [Inhabited A] (f : A → Nat) (values : List A) (pred : Nat → Bool) :
    Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, r, acc =>
    let acc1 := if pred r then (acc + f values[r]!) % pM31 else acc
    natSumFrom f values pred n (r + 1) acc1

theorem natSumFrom_succ_true {A : Type} [Inhabited A] (f : A → Nat) (values : List A)
    (pred : Nat → Bool) (m r acc : Nat) (h : pred r = true) :
    natSumFrom f values pred (m + 1) r acc =
      natSumFrom f values pred m (r + 1) ((acc + f values[r]!) % pM31) := by
  simp [natSumFrom, h]

theorem natSumFrom_succ_false {A : Type} [Inhabited A] (f : A → Nat) (values : List A)
    (pred : Nat → Bool) (m r acc : Nat) (h : pred r = false) :
    natSumFrom f values pred (m + 1) r acc =
      natSumFrom f values pred m (r + 1) acc := by
  simp [natSumFrom, h]

theorem natSumFrom_congr_pred {A : Type} [Inhabited A] (f : A → Nat) (values : List A)
    (p1 p2 : Nat → Bool) :
    ∀ n r acc, (∀ i, r ≤ i → i < r + n → p1 i = p2 i) →
      natSumFrom f values p1 n r acc = natSumFrom f values p2 n r acc := by
  intro n
  induction n with
  | zero => intro r acc _; rfl
  | succ m ih =>
    intro r acc h
    have hr := h r (le_refl _) (by omega)
    cases h1 : p1 r
    · have h2 : p2 r = false := hr ▸ h1
      rw [natSumFrom_succ_false _ _ _ _ _ _ h1, natSumFrom_succ_false _ _ _ _ _ _ h2]
      exact ih (r + 1) acc (fun i hlo hhi => h i (by omega) (by omega))
    · have h2 : p2 r = true := hr ▸ h1
      rw [natSumFrom_succ_true _ _ _ _ _ _ h1, natSumFrom_succ_true _ _ _ _ _ _ h2]
      exact ih (r + 1) _ (fun i hlo hhi => h i (by omega) (by omega))

theorem natSumFrom_mod {A : Type} [Inhabited A] (f : A → Nat) (values : List A) (pred : Nat → Bool) :
    ∀ n r acc, acc < pM31 →
      natSumFrom f values pred n r acc < pM31 ∧
      natSumFrom f values pred n r acc =
        (acc + natSumFrom f values pred n r 0) % pM31 := by
  intro n
  induction n with
  | zero =>
    intro r acc hacc
    exact ⟨hacc, by simp [natSumFrom, Nat.mod_eq_of_lt hacc]⟩
  | succ m ih =>
    intro r acc hacc
    simp only [natSumFrom]
    by_cases hp : pred r = true
    · simp only [hp, ↓reduceIte]
      have h1 : (acc + f values[r]!) % pM31 < pM31 := Nat.mod_lt _ (by decide)
      have h0 : (0 + f values[r]!) % pM31 < pM31 := Nat.mod_lt _ (by decide)
      have ih1 := ih (r + 1) ((acc + f values[r]!) % pM31) h1
      have ih0 := ih (r + 1) ((0 + f values[r]!) % pM31) h0
      refine ⟨ih1.1, ?_⟩
      rw [ih1.2, ih0.2]
      calc ((acc + f values[r]!) % pM31 + natSumFrom f values pred m (r + 1) 0) % pM31
          = (acc + f values[r]! + natSumFrom f values pred m (r + 1) 0) % pM31 := by
              rw [Nat.mod_add_mod]
        _ = (acc + (f values[r]! + natSumFrom f values pred m (r + 1) 0)) % pM31 := by
              rw [Nat.add_assoc]
        _ = (acc + ((0 + f values[r]!) % pM31 + natSumFrom f values pred m (r + 1) 0) % pM31) % pM31 := by
              rw [Nat.zero_add, Nat.mod_add_mod, Nat.add_mod_mod]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih (r + 1) acc hacc

theorem natSumFrom_set_dep {A : Type} [Inhabited A] (f : A → Nat) (values : List A)
    (active : Nat → Bool) (dep : Nat) (repl : A)
    (hdep_lt : dep < values.length) (hdep_inact : active dep = false) :
    ∀ n r,
      natSumFrom f (values.set dep repl) (fun i => !active i) n r 0 =
        ((if r ≤ dep ∧ dep < r + n then f repl else 0) +
          natSumFrom f values (fun i => !active i && decide (i ≠ dep)) n r 0) % pM31 := by
  intro n
  induction n with
  | zero =>
    intro r
    have hnot : ¬ (r ≤ dep ∧ dep < r) := by omega
    simp [natSumFrom, hnot]
  | succ m ih =>
    intro r
    by_cases hrd : r = dep
    · subst hrd
      have hnot_in : ¬ (r + 1 ≤ r ∧ r < r + 1 + m) := by omega
      have hin : r ≤ r ∧ r < r + (m + 1) := by omega
      have hget : (values.set r repl)[r]! = repl := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hdep_lt]; rfl
      have hp1 : (!active r) = true := by simp [hdep_inact]
      have hp2 : (!active r && decide (r ≠ r)) = false := by simp
      rw [natSumFrom_succ_true _ _ _ _ _ _ hp1, natSumFrom_succ_false _ _ _ _ _ _ hp2, hget]
      rw [(natSumFrom_mod f (values.set r repl) (fun i => !active i) m (r + 1) ((0 + f repl) % pM31)
        (Nat.mod_lt _ (by decide))).2]
      rw [ih (r + 1), if_pos hin, if_neg hnot_in]
      simp only [Nat.zero_add, Nat.mod_add_mod, Nat.add_mod_mod]
    · have hget : (values.set dep repl)[r]! = values[r]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hrd),
          ← List.getElem!_eq_getElem?_getD]
      have hiff_in : (r ≤ dep ∧ dep < r + (m + 1)) ↔ (r + 1 ≤ dep ∧ dep < r + 1 + m) := by omega
      by_cases hact : active r = true
      · have hp1 : (!active r) = false := by simp [hact]
        have hp2 : (!active r && decide (r ≠ dep)) = false := by simp [hact]
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp1, natSumFrom_succ_false _ _ _ _ _ _ hp2]
        rw [ih (r + 1)]
        simp only [hiff_in]
      · have hactf : active r = false := Bool.eq_false_iff.mpr hact
        have hp1 : (!active r) = true := by simp [hactf]
        have hp2 : (!active r && decide (r ≠ dep)) = true := by simp [hactf, hrd]
        rw [natSumFrom_succ_true _ _ _ _ _ _ hp1, natSumFrom_succ_true _ _ _ _ _ _ hp2, hget]
        rw [(natSumFrom_mod f (values.set dep repl) (fun i => !active i) m (r + 1)
          ((0 + f values[r]!) % pM31) (Nat.mod_lt _ (by decide))).2]
        rw [(natSumFrom_mod f values (fun i => !active i && decide (i ≠ dep)) m (r + 1)
          ((0 + f values[r]!) % pM31) (Nat.mod_lt _ (by decide))).2]
        rw [ih (r + 1)]
        simp only [hiff_in]
        let t := if r + 1 ≤ dep ∧ dep < r + 1 + m then f repl else 0
        let s := natSumFrom f values (fun i => !active i && decide (i ≠ dep)) m (r + 1) 0
        change ((0 + f values[r]!) % pM31 + (t + s) % pM31) % pM31 =
          (t + ((0 + f values[r]!) % pM31 + s) % pM31) % pM31
        simp only [Nat.zero_add, Nat.mod_add_mod, Nat.add_mod_mod]
        congr 1; omega

/-- `prover.inactive_sum_m31_loop` computes `natSumFrom` modulo `pM31`. -/
private theorem inactive_sum_m31_loop_val (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ x ∈ values.val, CanonM31 x)
    (masks : Array U16 64#usize) :
    ∀ n (sum : aspis_core.field.M31) (row : Usize) (bit : U32),
      row.val + n = 1024 → bit.val = row.val → CanonM31 sum →
      ∃ res, prover.inactive_sum_m31_loop values masks sum row bit = ok res ∧
        CanonM31 res ∧
        res.val = natSumFrom (fun x : aspis_core.field.M31 => x.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.val := by
  intro n
  induction n with
  | zero =>
    intro sum row bit hrow _ hcs
    have hnot : ¬ (row < Slice.len values) := by
      change ¬ (row.val < values.val.length); omega
    refine ⟨sum, ?_, hcs, rfl⟩
    unfold prover.inactive_sum_m31_loop
    rw [loop]
    have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
        ok (ControlFlow.done sum) := by
      unfold prover.inactive_sum_m31_loop.body
      simp [hnot]
    simp [hbody, bind_ok]
  | succ m ih =>
    intro sum row bit hrow hbit hcs
    have hlt : row < Slice.len values := by
      change row.val < values.val.length; omega
    obtain ⟨i2, hi2, hchk⟩ := mask_bit_check_eq platform masks row bit (by omega) hbit
    have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : values.val[row.val]! = values.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hcv : CanonM31 (values.val[row.val]'(by omega)) :=
      hcanon _ (List.getElem_mem _)
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hbit1 := u32_add_one_lt bit (by omega)
    by_cases hpred : !Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true
    · have h0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) = 0#u16 := hchk.mpr hpred
      obtain ⟨sum1, hadd, hsum1_val, hcs1⟩ := m31_add_canon sum (values.val[row.val]'(by omega)) hcs hcv
      obtain ⟨res, hloop, hcr, hrv⟩ :=
        ih sum1 (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs1
      refine ⟨res, ?_, hcr, ?_⟩
      · unfold prover.inactive_sum_m31_loop
        rw [loop]
        have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum1, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_m31_loop.body
          simp only [if_pos hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, if_pos h0, hget_v, hadd]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← hsum1_val, ← hrow1, ← hrv]
    · have hpredf : (!Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)) = false :=
        Bool.eq_false_iff.mpr hpred
      have hne0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) ≠ 0#u16 :=
        fun h0 => hpred (hchk.mp h0)
      obtain ⟨res, hloop, hcr, hrv⟩ :=
        ih sum (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs
      refine ⟨res, ?_, hcr, ?_⟩
      · unfold prover.inactive_sum_m31_loop
        rw [loop]
        have hbody : prover.inactive_sum_m31_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_m31_loop.body
          simp only [if_pos hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, if_neg hne0]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← hrv]

/-- `prover.inactive_sum_k_loop` computes componentwise `natSumFrom` modulo `pM31`. -/
theorem inactive_sum_k_loop_val (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ q ∈ values.val, CanonQM31 q)
    (masks : Array U16 64#usize) :
    ∀ n (sum : aspis_core.field.QM31) (row : Usize) (bit : U32),
      row.val + n = 1024 → bit.val = row.val → CanonQM31 sum →
      ∃ res, prover.inactive_sum_k_loop values masks sum row bit = ok res ∧
        CanonQM31 res ∧
        res.c0.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.a.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.c0.a.val ∧
        res.c0.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.b.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.c0.b.val ∧
        res.c1.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.a.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.c1.a.val ∧
        res.c1.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.b.val) values.val
          (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n row.val sum.c1.b.val := by
  intro n
  induction n with
  | zero =>
    intro sum row bit hrow _ hcs
    have hnot : ¬ (row < Slice.len values) := by
      change ¬ (row.val < values.val.length); omega
    refine ⟨sum, ?_, hcs, rfl, rfl, rfl, rfl⟩
    unfold prover.inactive_sum_k_loop
    rw [loop]
    have hbody : prover.inactive_sum_k_loop.body values masks sum row bit =
        ok (ControlFlow.done sum) := by
      unfold prover.inactive_sum_k_loop.body
      simp [hnot]
    simp [hbody, bind_ok]
  | succ m ih =>
    intro sum row bit hrow hbit hcs
    have hlt : row < Slice.len values := by
      change row.val < values.val.length; omega
    obtain ⟨i2, hi2, hchk⟩ := mask_bit_check_eq platform masks row bit (by omega) hbit
    have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_bang : values.val[row.val]! = values.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hcv : CanonQM31 (values.val[row.val]'(by omega)) :=
      hcanon _ (List.getElem_mem _)
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hbit1 := u32_add_one_lt bit (by omega)
    by_cases hpred : !Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16) = true
    · have h0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) = 0#u16 := hchk.mpr hpred
      obtain ⟨sum1, hadd, v0a, v0b, v1a, v1b, hcs1⟩ :=
        qm31_add_canon sum (values.val[row.val]'(by omega)) hcs hcv
      obtain ⟨res, hloop, hcr, r0a, r0b, r1a, r1b⟩ :=
        ih sum1 (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs1
      refine ⟨res, ?_, hcr, ?_, ?_, ?_, ?_⟩
      · unfold prover.inactive_sum_k_loop
        rw [loop]
        have hbody : prover.inactive_sum_k_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum1, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_k_loop.body
          simp only [if_pos hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, if_pos h0, hget_v, hadd]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← v0a, ← hrow1, ← r0a]
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← v0b, ← hrow1, ← r0b]
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← v1a, ← hrow1, ← r1a]
      · rw [natSumFrom_succ_true _ _ _ _ _ _ hpred, hget_bang, ← v1b, ← hrow1, ← r1b]
    · have hpredf : (!Nat.testBit (masks.val[row.val / 16]!).val (row.val % 16)) = false :=
        Bool.eq_false_iff.mpr hpred
      have hne0 : (i2 &&& Std.U16.wrapping_shl 1#u16 (bit &&& 15#u32)) ≠ 0#u16 :=
        fun h0 => hpred (hchk.mp h0)
      obtain ⟨res, hloop, hcr, r0a, r0b, r1a, r1b⟩ :=
        ih sum (Std.Usize.wrapping_add row 1#usize) (Std.U32.wrapping_add bit 1#u32)
          (by rw [hrow1]; omega) (by rw [hbit1, hrow1, hbit]) hcs
      refine ⟨res, ?_, hcr, ?_, ?_, ?_, ?_⟩
      · unfold prover.inactive_sum_k_loop
        rw [loop]
        have hbody : prover.inactive_sum_k_loop.body values masks sum row bit =
            ok (ControlFlow.cont (sum, Std.Usize.wrapping_add row 1#usize,
              Std.U32.wrapping_add bit 1#u32)) := by
          unfold prover.inactive_sum_k_loop.body
          simp only [if_pos hlt, lift, bind_ok]
          rw [hi2]; simp only [bind_ok, if_neg hne0]
        simp only [hbody, bind_ok]
        exact hloop
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← r0a]
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← r0b]
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← r1a]
      · rw [natSumFrom_succ_false _ _ _ _ _ _ hpredf, ← hrow1, ← r1b]

private theorem tableSum_m31_val (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ x ∈ values.val, CanonM31 x)
    (active : Array Bool 1024#usize) (dep : Usize) :
    ∀ n (sum : aspis_core.field.M31) (row : Usize),
      row.val + n = 1024 → CanonM31 sum →
      ∃ out, tableSum aspis_core.field.M31.add values active dep n sum row = ok out ∧
        CanonM31 out ∧
        out.val = natSumFrom (fun x : aspis_core.field.M31 => x.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.val := by
  intro n
  induction n with
  | zero => intro sum row _ hcs; exact ⟨sum, rfl, hcs, rfl⟩
  | succ m ih =>
    intro sum row hrow hcs
    have h1024 : (1024#usize).val = 1024 := rfl
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
    have hget_a : Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_ab : active.val[row.val]! = active.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hne_iff : (row != dep) = decide (row.val ≠ dep.val) := by
      by_cases h : row.val = dep.val
      · have heq : row = dep := UScalar.eq_of_val_eq h
        simp [heq, h]
      · have hne : row ≠ dep := fun heq => h (congrArg UScalar.val heq)
        simp [hne, h]
    cases ha : active.val[row.val]'(by omega)
    · by_cases hrd : row.val ≠ dep.val
      · have hne_t : (row != dep) = true := by rw [hne_iff]; simp [hrd]
        have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
          unfold Slice.index_usize
          rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
        have hget_vb : values.val[row.val]! = values.val[row.val]'(by omega) := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hcv : CanonM31 (values.val[row.val]'(by omega)) := hcanon _ (List.getElem_mem _)
        obtain ⟨sum1, hadd, hsum1_val, hcs1⟩ := m31_add_canon sum (values.val[row.val]'(by omega)) hcs hcv
        obtain ⟨out, hout, hco, hov⟩ := ih sum1 (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs1
        refine ⟨out, ?_, hco, ?_⟩
        · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, Bool.false_eq_true,
            ↓reduceIte, hne_t, hget_v, hadd]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← hsum1_val, ← hrow1, ← hov]
      · have hne_f : (row != dep) = false := by rw [hne_iff]; simp [hrd]
        obtain ⟨out, hout, hco, hov⟩ := ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
        refine ⟨out, ?_, hco, ?_⟩
        · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, Bool.false_eq_true,
            ↓reduceIte, hne_f]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← hov]
    · obtain ⟨out, hout, hco, hov⟩ := ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
      refine ⟨out, ?_, hco, ?_⟩
      · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, ↓reduceIte]; exact hout
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← hov]

/-- Discharges #7 (`c1BalanceFailed`) & #8 (`maskBalanceFailed`): any length-1024 canonical `M31`
slice balanced by `balanceM31Table` has `prover.inactive_sum_m31 balanced masks = ok M31.ZERO`. -/
theorem balanceM31Table_inactive_sum_zero (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.M31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ x ∈ values.val, CanonM31 x)
    (dep : Usize) (hdep : dep.val < 1024)
    (active : Array Bool 1024#usize) (masks : Array U16 64#usize)
    (hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16))
    (hinact : active.val[dep.val]! = false) :
    ∃ balanced, balanceM31Table values dep active = ok (.Ok (), balanced) ∧
      balanced.val.length = 1024 ∧
      (∀ x ∈ balanced.val, CanonM31 x) ∧
      prover.inactive_sum_m31 balanced masks = ok aspis_core.field.M31.ZERO := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen, h1024])
  have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
  have hget_a : Array.index_usize active dep = ok false := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dep.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  obtain ⟨sum, hsum, hcs, hsum_val⟩ := tableSum_m31_val platform values hvlen hcanon active dep
    1024 aspis_core.field.M31.ZERO 0#usize (by simp) m31_zero_canon
  obtain ⟨repl, hrepl, hrepl_sum, hcr⟩ := m31_sub_zero_canon sum hcs
  have hdep_v : dep.val < values.val.length := by omega
  obtain ⟨balanced, hupd, hbal_val⟩ : ∃ balanced, Slice.update values dep repl = ok balanced ∧
      balanced.val = values.val.set dep.val repl := by
    obtain ⟨u, hu, hu_val⟩ := I2.spec_to_ok29 (Slice.update_spec values dep repl hdep_v)
    exact ⟨u, hu, by simp [hu_val]⟩
  have hbal_len : balanced.val.length = 1024 := by rw [hbal_val, List.length_set, hvlen]
  have hbal_canon : ∀ x ∈ balanced.val, CanonM31 x := by
    intro x hx
    rw [hbal_val] at hx
    rcases mem_of_mem_set hx with hmem | rfl
    · exact hcanon x hmem
    · exact hcr
  obtain ⟨res, hloop, hcr_res, hres_val⟩ :=
    inactive_sum_m31_loop_val platform balanced hbal_len hbal_canon masks
      1024 aspis_core.field.M31.ZERO 0#usize 0#u32 (by simp) (by simp) m31_zero_canon
  have hpred_eq : ∀ n r, r + n = 1024 →
      natSumFrom (fun x : aspis_core.field.M31 => x.val) balanced.val
        (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n r 0 =
      natSumFrom (fun x : aspis_core.field.M31 => x.val) balanced.val
        (fun i => !active.val[i]!) n r 0 := fun n r hr =>
    natSumFrom_congr_pred _ _ _ _ n r 0 (fun i _ hhi => by rw [← hmatch i (by omega)])
  have hres0 : res.val = 0 := by
    rw [hres_val]
    have h0u : (0#usize).val = 0 := rfl
    rw [h0u, m31_zero_val, hpred_eq 1024 0 (by omega), hbal_val,
      natSumFrom_set_dep (fun x : aspis_core.field.M31 => x.val) values.val
        (fun i => active.val[i]!) dep.val repl hdep_v hinact 1024 0]
    have hin : 0 ≤ dep.val ∧ dep.val < 0 + 1024 := by omega
    simp only [hin, ↓reduceIte]
    rw [h0u, m31_zero_val] at hsum_val
    rw [← hsum_val]
    exact hrepl_sum
  have hres_eq : res = aspis_core.field.M31.ZERO := UScalar.eq_of_val_eq (by rw [hres0, m31_zero_val])
  refine ⟨balanced, ?_, hbal_len, hbal_canon, ?_⟩
  · unfold balanceM31Table
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hget_a]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [hsum]; simp only [bind_ok]
    rw [hrepl]; simp only [bind_ok]
    rw [hupd]; simp only [bind_ok]
  · unfold prover.inactive_sum_m31
    rw [hloop, hres_eq]

private theorem tableSum_qm31_val (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ q ∈ values.val, CanonQM31 q)
    (active : Array Bool 1024#usize) (dep : Usize) :
    ∀ n (sum : aspis_core.field.QM31) (row : Usize),
      row.val + n = 1024 → CanonQM31 sum →
      ∃ out, tableSum aspis_core.field.QM31.add values active dep n sum row = ok out ∧
        CanonQM31 out ∧
        out.c0.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.a.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c0.a.val ∧
        out.c0.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c0.b.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c0.b.val ∧
        out.c1.a.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.a.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c1.a.val ∧
        out.c1.b.val = natSumFrom (fun q : aspis_core.field.QM31 => q.c1.b.val) values.val
          (fun i => !active.val[i]! && decide (i ≠ dep.val)) n row.val sum.c1.b.val := by
  intro n
  induction n with
  | zero => intro sum row _ hcs; exact ⟨sum, rfl, hcs, rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    intro sum row hrow hcs
    have h1024 : (1024#usize).val = 1024 := rfl
    have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
    have hget_a : Array.index_usize active row = ok (active.val[row.val]'(by omega)) := by
      unfold Array.index_usize
      rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have hget_ab : active.val[row.val]! = active.val[row.val]'(by omega) := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    have hrow1 := usize_add_one_lt platform row (by omega)
    have hne_iff : (row != dep) = decide (row.val ≠ dep.val) := by
      by_cases h : row.val = dep.val
      · have heq : row = dep := UScalar.eq_of_val_eq h
        simp [heq, h]
      · have hne : row ≠ dep := fun heq => h (congrArg UScalar.val heq)
        simp [hne, h]
    cases ha : active.val[row.val]'(by omega)
    · by_cases hrd : row.val ≠ dep.val
      · have hne_t : (row != dep) = true := by rw [hne_iff]; simp [hrd]
        have hget_v : Slice.index_usize values row = ok (values.val[row.val]'(by omega)) := by
          unfold Slice.index_usize
          rw [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
        have hget_vb : values.val[row.val]! = values.val[row.val]'(by omega) := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
        have hcv : CanonQM31 (values.val[row.val]'(by omega)) := hcanon _ (List.getElem_mem _)
        obtain ⟨sum1, hadd, v0a, v0b, v1a, v1b, hcs1⟩ :=
          qm31_add_canon sum (values.val[row.val]'(by omega)) hcs hcv
        obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
          ih sum1 (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs1
        refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
        · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, Bool.false_eq_true,
            ↓reduceIte, hne_t, hget_v, hadd]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v0a, ← hrow1, ← r0a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v0b, ← hrow1, ← r0b]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v1a, ← hrow1, ← r1a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = true := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_true _ _ _ _ _ _ hp, hget_vb, ← v1b, ← hrow1, ← r1b]
      · have hne_f : (row != dep) = false := by rw [hne_iff]; simp [hrd]
        obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
          ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
        refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
        · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, Bool.false_eq_true,
            ↓reduceIte, hne_f]; exact hout
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0b]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1a]
        · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
            rw [hget_ab, ha]; simp [hrd]
          rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1b]
    · obtain ⟨out, hout, hco, r0a, r0b, r1a, r1b⟩ :=
        ih sum (Std.Usize.wrapping_add row 1#usize) (by rw [hrow1]; omega) hcs
      refine ⟨out, ?_, hco, ?_, ?_, ?_, ?_⟩
      · unfold tableSum; rw [hget_a]; simp only [bind_ok, ha, tableStep, ↓reduceIte]; exact hout
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0a]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r0b]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1a]
      · have hp : (!active.val[row.val]! && decide (row.val ≠ dep.val)) = false := by
          rw [hget_ab, ha]; simp
        rw [natSumFrom_succ_false _ _ _ _ _ _ hp, ← hrow1, ← r1b]

theorem qm31_eq_zero_of_vals (q : aspis_core.field.QM31)
    (h0a : q.c0.a.val = 0) (h0b : q.c0.b.val = 0)
    (h1a : q.c1.a.val = 0) (h1b : q.c1.b.val = 0) :
    q = aspis_core.field.QM31.ZERO := by
  cases q with | mk c0 c1 =>
  cases c0 with | mk a0 b0 =>
  cases c1 with | mk a1 b1 =>
  have e0a : a0 = 0#u32 := UScalar.eq_of_val_eq h0a
  have e0b : b0 = 0#u32 := UScalar.eq_of_val_eq h0b
  have e1a : a1 = 0#u32 := UScalar.eq_of_val_eq h1a
  have e1b : b1 = 0#u32 := UScalar.eq_of_val_eq h1b
  subst e0a; subst e0b; subst e1a; subst e1b; unfold aspis_core.field.QM31.ZERO; rfl

/-- Discharges #10 (`gBalanceFailed`) & #11 (`h1BalanceFailed`): any length-1024 canonical `QM31`
slice balanced by `balanceTable` has `prover.inactive_sum_k balanced masks = ok QM31.ZERO`. -/
theorem balanceTable_inactive_sum_zero (platform : I1.PlatformWord64)
    (values : Slice aspis_core.field.QM31) (hvlen : values.val.length = 1024)
    (hcanon : ∀ q ∈ values.val, CanonQM31 q)
    (dep : Usize) (hdep : dep.val < 1024)
    (active : Array Bool 1024#usize) (masks : Array U16 64#usize)
    (hmatch : ∀ r < 1024, active.val[r]! = Nat.testBit (masks.val[r / 16]!).val (r % 16))
    (hinact : active.val[dep.val]! = false) :
    ∃ balanced, balanceTable values dep active = ok (.Ok (), balanced) ∧
      balanced.val.length = 1024 ∧
      (∀ q ∈ balanced.val, CanonQM31 q) ∧
      prover.inactive_sum_k balanced masks = ok aspis_core.field.QM31.ZERO := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have h0u : (0#usize).val = 0 := rfl
  have hlen_eq : Slice.len values = 1024#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hvlen, h1024])
  have hlen_a : active.val.length = 1024 := by rw [active.property, h1024]
  have hget_a : Array.index_usize active dep = ok false := by
    unfold Array.index_usize
    rw [Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by omega)]
    have : active.val[dep.val]'(by omega) = false := by
      simpa [List.getElem!_eq_getElem?_getD, hlen_a, hdep] using hinact
    rw [this]
  obtain ⟨sum, hsum, hcs, s0a, s0b, s1a, s1b⟩ := tableSum_qm31_val platform values hvlen hcanon active dep
    1024 aspis_core.field.QM31.ZERO 0#usize (by simp) qm31_zero_canon
  obtain ⟨repl, hrepl, r0a, r0b, r1a, r1b, hcr⟩ := qm31_sub_zero_canon sum hcs
  have hdep_v : dep.val < values.val.length := by omega
  obtain ⟨balanced, hupd, hbal_val⟩ : ∃ balanced, Slice.update values dep repl = ok balanced ∧
      balanced.val = values.val.set dep.val repl := by
    obtain ⟨u, hu, hu_val⟩ := I2.spec_to_ok29 (Slice.update_spec values dep repl hdep_v)
    exact ⟨u, hu, by simp [hu_val]⟩
  have hbal_len : balanced.val.length = 1024 := by rw [hbal_val, List.length_set, hvlen]
  have hbal_canon : ∀ q ∈ balanced.val, CanonQM31 q := by
    intro q hq
    rw [hbal_val] at hq
    rcases mem_of_mem_set hq with hmem | rfl
    · exact hcanon q hmem
    · exact hcr
  obtain ⟨res, hloop, _, res0a, res0b, res1a, res1b⟩ :=
    inactive_sum_k_loop_val platform balanced hbal_len hbal_canon masks
      1024 aspis_core.field.QM31.ZERO 0#usize 0#u32 (by simp) (by simp) qm31_zero_canon
  have hpred_eq : ∀ (f : aspis_core.field.QM31 → Nat) n r, r + n = 1024 →
      natSumFrom f balanced.val (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) n r 0 =
      natSumFrom f balanced.val (fun i => !active.val[i]!) n r 0 := fun f n r hr =>
    natSumFrom_congr_pred _ _ _ _ n r 0 (fun i _ hhi => by rw [← hmatch i (by omega)])
  have hcomp_zero : ∀ (f : aspis_core.field.QM31 → Nat) (sv : Nat),
      sv = natSumFrom f values.val (fun i => !active.val[i]! && decide (i ≠ dep.val)) 1024 0 0 →
      (f repl + sv) % pM31 = 0 →
      natSumFrom f balanced.val (fun i => !Nat.testBit (masks.val[i / 16]!).val (i % 16)) 1024 0 0 = 0 := by
    intro f sv hsv hzr
    rw [hpred_eq f 1024 0 (by omega), hbal_val,
      natSumFrom_set_dep f values.val (fun i => active.val[i]!) dep.val repl hdep_v hinact 1024 0]
    have hin : 0 ≤ dep.val ∧ dep.val < 0 + 1024 := by omega
    simp only [hin, ↓reduceIte, ← hsv]
    exact hzr
  have hz0a : aspis_core.field.QM31.ZERO.c0.a.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz0b : aspis_core.field.QM31.ZERO.c0.b.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz1a : aspis_core.field.QM31.ZERO.c1.a.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  have hz1b : aspis_core.field.QM31.ZERO.c1.b.val = 0 := by unfold aspis_core.field.QM31.ZERO; rfl
  rw [h0u, hz0a] at s0a res0a
  rw [h0u, hz0b] at s0b res0b
  rw [h0u, hz1a] at s1a res1a
  rw [h0u, hz1b] at s1b res1b
  have hres_eq : res = aspis_core.field.QM31.ZERO := qm31_eq_zero_of_vals res
    (by rw [res0a]; exact hcomp_zero _ sum.c0.a.val s0a r0a)
    (by rw [res0b]; exact hcomp_zero _ sum.c0.b.val s0b r0b)
    (by rw [res1a]; exact hcomp_zero _ sum.c1.a.val s1a r1a)
    (by rw [res1b]; exact hcomp_zero _ sum.c1.b.val s1b r1b)
  refine ⟨balanced, ?_, hbal_len, hbal_canon, ?_⟩
  · unfold balanceTable
    simp only [hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [hget_a]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    rw [hsum]; simp only [bind_ok]
    rw [hrepl]; simp only [bind_ok]
    rw [hupd]; simp only [bind_ok]
  · unfold prover.inactive_sum_k
    rw [hloop, hres_eq]


#print axioms balanceM31Table_inactive_sum_zero
#print axioms balanceTable_inactive_sum_zero

end PTOP.R2L.Glue
