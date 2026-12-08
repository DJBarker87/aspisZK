import PlatformWord
import R2LS8Interface
import R2LS8WideArith

/-!
# Base-p Digit Conversion & `decode8` Specs (`R2LS8BaseP`)

Pure arithmetic and emitted-loop specifications for `sampler.qm31_div_pass`,
`sampler.low_base_p_digits`, `sampler.decode8`, and `sampler.add_small_base_p_loop`.
Keeps `2147483647 ^ 8` symbolic everywhere (no kernel reduction of large powers).
-/

noncomputable section
namespace PTOP.R2L.S8

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PVSim PVSim.Prelude PVSim.Causal PVSim.Semantic
open PTOP.R2L PTOP.R2L.C PTOP.R2L.X8 PTOP.R2L.S57

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev PM31 : Nat := 2147483647
abbrev B32 : Nat := 2 ^ 32

def limbsVal (a : Array U32 8#usize) : Nat :=
  ∑ i : Fin 8, (a.val[i.val]!).val * B32 ^ i.val

def basePVal (d : Array U32 8#usize) : Nat :=
  ∑ i : Fin 8, (d.val[i.val]!).val * PM31 ^ i.val

theorem bind_pair_ok {α β γ : Type} {m : Result (α × β)} {a : α} {b : β}
    (f : α → β → Result γ) (hm : m = ok (a, b)) :
    (do let (x, y) ← m; f x y) = f a b := by
  rw [hm, bind_ok]; rfl

private theorem array_update_eq {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α)
    (hi : i.val < a.val.length) :
    Array.update a i v = ok (a.set i v) := by
  obtain ⟨a', ha', heq⟩ := I2.spec_to_ok29 (Array.update_spec a i v (by simpa [Array.length] using hi))
  rw [ha', heq]

private theorem array_set_val {α : Type} {n : Usize} (a : Array α n) (i : Usize) (v : α) :
    (a.set i v).val = a.val.set i.val v :=
  Array.set_val_eq a i v

private theorem pm31_eq : (core.convert.num.FromU64U32.from aspis_core.field.P).val = PM31 := by
  unfold core.convert.num.FromU64U32.from aspis_core.field.P PM31
  decide

private theorem u64_div_p_val (v : U64) :
    ∃ q : U64, v / core.convert.num.FromU64U32.from aspis_core.field.P = ok q ∧
      q.val = v.val / PM31 := by
  have hne : ((core.convert.num.FromU64U32.from aspis_core.field.P).bv != 0) = true := by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P; decide
  refine ⟨⟨v.bv / (core.convert.num.FromU64U32.from aspis_core.field.P).bv⟩, ?_, ?_⟩
  · simp only [HDiv.hDiv, UScalar.div, hne, ↓reduceIte]; rfl
  · change (v.bv / (core.convert.num.FromU64U32.from aspis_core.field.P).bv).toNat = v.val / PM31
    rw [BitVec.toNat_udiv, show (core.convert.num.FromU64U32.from aspis_core.field.P).bv.toNat = PM31 from pm31_eq]
    rfl

private theorem u64_rem_p_val (v : U64) :
    ∃ r : U64, v % core.convert.num.FromU64U32.from aspis_core.field.P = ok r ∧
      r.val = v.val % PM31 := by
  have hne : ((core.convert.num.FromU64U32.from aspis_core.field.P).val != 0) = true := by
    unfold core.convert.num.FromU64U32.from aspis_core.field.P; decide
  refine ⟨⟨v.bv % (core.convert.num.FromU64U32.from aspis_core.field.P).bv⟩, ?_, ?_⟩
  · simp only [HMod.hMod, UScalar.rem, hne, ↓reduceIte]; rfl
  · change (v.bv % (core.convert.num.FromU64U32.from aspis_core.field.P).bv).toNat = v.val % PM31
    rw [BitVec.toNat_umod, show (core.convert.num.FromU64U32.from aspis_core.field.P).bv.toNat = PM31 from pm31_eq]
    rfl

private theorem nat_lor_mul_two_pow_eq_add :
    ∀ (n x y : Nat), y < 2 ^ n → (x * 2 ^ n ||| y) = x * 2 ^ n + y := by
  intro n
  induction n with
  | zero =>
    intro x y hy
    have hy0 : y = 0 := by omega
    subst hy0; simp
  | succ n ih =>
    intro x y hy
    have hy' : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at hy; omega
    have hdiv : (x * 2 ^ (n + 1) ||| y) / 2 = (x * 2 ^ (n + 1) / 2) ||| (y / 2) := by
      have hs : ∀ a : Nat, a / 2 = a >>> 1 := fun a => by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [hs, hs, hs, Nat.shiftRight_or_distrib]
    have hmod : (x * 2 ^ (n + 1) ||| y) % 2 = (x * 2 ^ (n + 1) % 2) ||| (y % 2) := by
      have htb := Nat.testBit_or (x * 2 ^ (n + 1)) y 0
      simp only [Nat.testBit_zero] at htb
      have ha : (x * 2 ^ (n + 1)) % 2 = 0 ∨ (x * 2 ^ (n + 1)) % 2 = 1 := by omega
      have hb : y % 2 = 0 ∨ y % 2 = 1 := by omega
      have hc : (x * 2 ^ (n + 1) ||| y) % 2 = 0 ∨ (x * 2 ^ (n + 1) ||| y) % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
        simp [ha, hb, hc] at htb ⊢
    have hpow : x * 2 ^ (n + 1) = 2 * (x * 2 ^ n) := by rw [Nat.pow_succ]; ring
    have h1 : x * 2 ^ (n + 1) / 2 = x * 2 ^ n := by rw [hpow, Nat.mul_div_right _ (by decide)]
    have h2 : x * 2 ^ (n + 1) % 2 = 0 := by rw [hpow, Nat.mul_mod_right]
    rw [h1] at hdiv
    rw [h2, Nat.zero_or] at hmod
    have hih := ih x (y / 2) hy'
    have hdm := Nat.div_add_mod (x * 2 ^ (n + 1) ||| y) 2
    have hdm_y := Nat.div_add_mod y 2
    omega

private theorem u64_shl32_or_u32 (rem : U64) (w : U32) (hrem : rem.val < PM31) :
    ((U64.wrapping_shl rem 32#u32) ||| core.convert.num.FromU64U32.from w).val =
      rem.val * B32 + w.val := by
  have hw : w.val < 2 ^ 32 := w.hBounds
  have hP : PM31 = 2147483647 := rfl
  have h1 : (U64.wrapping_shl rem 32#u32).val = rem.val * 2 ^ 32 := by
    have hlt : rem.bv.toNat * 2 ^ 32 < 2 ^ 64 := by change rem.val * 2 ^ 32 < 2 ^ 64; omega
    have hmod32 : (32#u32).bv.toNat % 64 = 32 := rfl
    change (rem.bv <<< ((32#u32).bv.toNat % 64)).toNat = rem.bv.toNat * 2 ^ 32
    rw [hmod32, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hlt
  have h2 : (core.convert.num.FromU64U32.from w).val = w.val := by
    change (BitVec.setWidth 64 w.bv).toNat = w.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by change w.val < 2 ^ 64; omega)
  change ((U64.wrapping_shl rem 32#u32).bv ||| (core.convert.num.FromU64U32.from w).bv).toNat = rem.val * B32 + w.val
  rw [BitVec.toNat_or]
  have h1' : (U64.wrapping_shl rem 32#u32).bv.toNat = rem.val * 2 ^ 32 := h1
  have h2' : (core.convert.num.FromU64U32.from w).bv.toNat = w.val := h2
  rw [h1', h2']
  exact nat_lor_mul_two_pow_eq_add 32 rem.val w.val hw

private theorem u32_from_le_bytes_val (b0 b1 b2 b3 : U8) :
    (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val)) := by
  let n := b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val))
  have hb0 : b0.val < 256 := b0.bv.isLt
  have hb1 : b1.val < 256 := b1.bv.isLt
  have hb2 : b2.val < 256 := b2.bv.isLt
  have hb3 : b3.val < 256 := b3.bv.isLt
  have hn_lt : n < 2 ^ 32 := by dsimp [n]; omega
  have hbv : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv =
      BitVec.ofNat 32 n := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmk : (Array.make 4#usize [b0, b1, b2, b3]).val = [b0, b1, b2, b3] := rfl
    have hcast : (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv =
        BitVec.cast (by simp [hmk]) (BitVec.fromLEBytes (List.map U8.bv (Array.make 4#usize [b0, b1, b2, b3]).val)) := rfl
    rw [hcast, BitVec.getElem_cast, ← getElem!_pos _ i (by simp [hi]), BitVec.fromLEBytes_getElem!,
      hmk, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
    have htest : ∀ (x y : Nat) (k : Nat), k < 8 →
        (x + 256 * y).testBit k = x.testBit k := fun x y k hk => by
      rw [Nat.testBit, Nat.testBit, show (256 : Nat) = 2 ^ 8 by norm_num]
      have hdiv : (x + 2 ^ 8 * y) / 2 ^ k = x / 2 ^ k + 2 ^ (8 - k) * y := by
        have hpow : 2 ^ 8 = 2 ^ k * 2 ^ (8 - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
      have heven : 2 ∣ 2 ^ (8 - k) * y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      obtain ⟨q, hq⟩ := heven
      simp [Nat.and_one_is_mod, hq, Nat.add_mul_mod_self_left]
    have hdiv8 : ∀ (x y : Nat), x < 256 → (x + 256 * y) / 256 = y := fun x y hx => by
      rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hx, Nat.zero_add]
    have htb_shift : ∀ (m r : Nat), m.testBit (r + 8) = (m / 256).testBit r := fun m r => by
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_add, Nat.div_div_eq_div_mul, show (2 : Nat) ^ 8 = 256 by norm_num, Nat.mul_comm]
    have hq_cases : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases hq_cases with hq | hq | hq | hq
    · have hi8 : i < 8 := by omega
      have hmod : i % 8 = i := Nat.mod_eq_of_lt hi8
      rw [hq, hmod]
      change b0.bv.toNat.testBit i = n.testBit i
      dsimp [n]
      rw [htest b0.val _ i hi8]
      rfl
    · have hi1 : i = (i % 8) + 8 := by omega
      have hlt8 : i % 8 < 8 := Nat.mod_lt i (by omega)
      rw [hq]
      change b1.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi1, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, htest b1.val _ (i % 8) hlt8]
      exact congrArg b1.bv.toNat.testBit (by omega)
    · have hi2 : i = (i % 8 + 8) + 8 := by omega
      have hlt8 : i % 8 < 8 := Nat.mod_lt i (by omega)
      rw [hq]
      change b2.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi2, htb_shift, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, hdiv8 b1.val _ hb1, htest b2.val _ (i % 8) hlt8]
      exact congrArg b2.bv.toNat.testBit (by omega)
    · have hi3 : i = ((i % 8 + 8) + 8) + 8 := by omega
      rw [hq]
      change b3.bv.toNat.testBit (i % 8) = n.testBit i
      rw [hi3, htb_shift, htb_shift, htb_shift]
      dsimp [n]
      rw [hdiv8 b0.val _ hb0, hdiv8 b1.val _ hb1, hdiv8 b2.val _ hb2]
      exact congrArg b3.bv.toNat.testBit (by omega)
  show (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toNat = n
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]

private theorem qm31_div_pass_loop_spec (_platform : I1.PlatformWord64) :
    ∀ (k : Nat) (rank : Array U32 8#usize) (rem : U64) (j : Usize),
      j.val = k → k ≤ 8 → rem.val < PM31 →
      ∃ q r, sampler.qm31_div_pass_loop rank rem j = ok (q, r) ∧
        r.val < PM31 ∧
        (∀ i : Nat, k ≤ i → i < 8 → q.val[i]! = rank.val[i]!) ∧
        (∑ i : Fin 8, if i.val < k then (rank.val[i.val]!).val * B32 ^ i.val else 0) +
          rem.val * B32 ^ k =
        (∑ i : Fin 8, if i.val < k then (q.val[i.val]!).val * B32 ^ i.val else 0) * PM31 + r.val := by
  intro k
  induction k with
  | zero =>
    intro rank rem j hj _ hrem
    have h0v : (0#usize).val = 0 := rfl
    have hnot : ¬ (j > 0#usize) := by intro h; change (0#usize).val < j.val at h; omega
    have hbody : sampler.qm31_div_pass_loop.body rank rem j = ok (.done (rank, rem)) := by
      unfold sampler.qm31_div_pass_loop.body; simp only [hnot, ↓reduceIte]
    unfold sampler.qm31_div_pass_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨rank, rem, rfl, hrem, fun _ _ _ => rfl, ?_⟩
    simp
  | succ k ih =>
    intro rank rem j hj hk hrem
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h8v : (8#usize).val = 8 := rfl
    have hgt : j > 0#usize := by change (0#usize).val < j.val; omega
    have hj1 : (Usize.wrapping_sub j 1#usize).val = k := by
      rw [PlatformWord.usize_wrapping_sub_val j 1#usize (by omega), h1v, hj]; omega
    have hidx : Array.index_usize rank (Usize.wrapping_sub j 1#usize) = ok rank.val[k]! := by
      have hl : (Usize.wrapping_sub j 1#usize).val < rank.val.length := by rw [rank.property, h8v, hj1]; omega
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29
        (Array.index_usize_spec rank (Usize.wrapping_sub j 1#usize) (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos rank.val _ hl, hj1]
    let dividend := (U64.wrapping_shl rem 32#u32) ||| core.convert.num.FromU64U32.from rank.val[k]!
    have hdiv_val : dividend.val = rem.val * B32 + (rank.val[k]!).val :=
      u64_shl32_or_u32 rem rank.val[k]! hrem
    obtain ⟨i4, hi4, hi4_val⟩ := u64_div_p_val dividend
    obtain ⟨rem1, hrem1, hrem1_val⟩ := u64_rem_p_val dividend
    have hi4_lt : i4.val < B32 := by
      rw [hi4_val, hdiv_val]
      have hw : (rank.val[k]!).val < B32 := rank.val[k]!.hBounds
      have : rem.val * B32 + (rank.val[k]!).val < PM31 * B32 := by nlinarith
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hi5_val : (UScalar.cast .U32 i4).val = i4.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hi4_lt
    have hupd : Array.update rank (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 i4) =
        ok (rank.set (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 i4)) :=
      array_update_eq rank _ _ (by rw [rank.property, h8v, hj1]; omega)
    have hbody : sampler.qm31_div_pass_loop.body rank rem j =
        ok (.cont (rank.set (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 i4), rem1, Usize.wrapping_sub j 1#usize)) := by
      unfold sampler.qm31_div_pass_loop.body
      dsimp only [dividend] at hi4 hrem1
      simp only [hgt, ↓reduceIte, hidx, hi4, hupd, hrem1, lift, bind_tc_eq, bind_ok]
    unfold sampler.qm31_div_pass_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    let rank1 := rank.set (Usize.wrapping_sub j 1#usize) (UScalar.cast .U32 i4)
    have hrem1_lt : rem1.val < PM31 := by rw [hrem1_val]; exact Nat.mod_lt _ (by decide)
    obtain ⟨q, r, hloop, hr_lt, hq_pres, hq_eq⟩ := ih rank1 rem1 (Usize.wrapping_sub j 1#usize) hj1 (by omega) hrem1_lt
    have hr1_val : rank1.val = rank.val.set k (UScalar.cast .U32 i4) := by
      dsimp [rank1]; rw [array_set_val, hj1]
    have hq_k : (q.val[k]!).val = i4.val := by
      rw [hq_pres k (le_refl k) (by omega), hr1_val,
          getElem!_pos _ k (by rw [List.length_set, rank.property, h8v]; omega),
          List.getElem_set_self (by rw [List.length_set, rank.property, h8v]; omega), hi5_val]
    refine ⟨q, r, hloop, hr_lt, ?_, ?_⟩
    · intro i hi1 hi2
      rw [hq_pres i (by omega) hi2, hr1_val,
          getElem!_pos _ i (by rw [List.length_set, rank.property, h8v]; omega),
          List.getElem_set_ne (by omega), ← getElem!_pos rank.val i (by rw [rank.property, h8v]; omega)]
    · have hsum_r : (∑ i : Fin 8, if i.val < k + 1 then (rank.val[i.val]!).val * B32 ^ i.val else 0) =
          (∑ i : Fin 8, if i.val < k then (rank1.val[i.val]!).val * B32 ^ i.val else 0) +
          (rank.val[k]!).val * B32 ^ k := by
        let kFin : Fin 8 := ⟨k, by omega⟩
        have hsp : ∀ i : Fin 8,
            (if i.val < k + 1 then (rank.val[i.val]!).val * B32 ^ i.val else 0) =
            (if i.val < k then (rank1.val[i.val]!).val * B32 ^ i.val else 0) +
            (if i = kFin then (rank.val[k]!).val * B32 ^ k else 0) := by
          intro i
          by_cases h1 : i.val < k
          · have hne : i ≠ kFin := fun h => by have := congrArg Fin.val h; dsimp [kFin] at this; omega
            have hget : rank1.val[i.val]! = rank.val[i.val]! := by
              rw [hr1_val, getElem!_pos _ _ (by rw [List.length_set, rank.property, h8v]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos rank.val i.val (by rw [rank.property, h8v]; omega)]
            simp only [h1, show i.val < k + 1 by omega, hne, ↓reduceIte, Nat.add_zero]
            rw [hget]
          · by_cases h2 : i = kFin
            · subst h2; simp [kFin]
            · have h3 : ¬ (i.val < k + 1) := by intro h; exact h2 (Fin.ext (show i.val = k by omega))
              simp [h1, h2, h3]
        rw [Finset.sum_congr rfl (fun i _ => hsp i), Finset.sum_add_distrib]
        simp [kFin]
      have hsum_q : (∑ i : Fin 8, if i.val < k + 1 then (q.val[i.val]!).val * B32 ^ i.val else 0) =
          (∑ i : Fin 8, if i.val < k then (q.val[i.val]!).val * B32 ^ i.val else 0) +
          i4.val * B32 ^ k := by
        let kFin : Fin 8 := ⟨k, by omega⟩
        have hsp : ∀ i : Fin 8,
            (if i.val < k + 1 then (q.val[i.val]!).val * B32 ^ i.val else 0) =
            (if i.val < k then (q.val[i.val]!).val * B32 ^ i.val else 0) +
            (if i = kFin then i4.val * B32 ^ k else 0) := by
          intro i
          by_cases h1 : i.val < k
          · have hne : i ≠ kFin := fun h => by have := congrArg Fin.val h; dsimp [kFin] at this; omega
            simp only [h1, show i.val < k + 1 by omega, hne, ↓reduceIte, Nat.add_zero]
          · by_cases h2 : i = kFin
            · subst h2
              simp only [show kFin.val < k + 1 by dsimp [kFin]; omega,
                show ¬ (kFin.val < k) by dsimp [kFin]; omega, ↓reduceIte, Nat.zero_add]
              dsimp [kFin]; rw [hq_k]
            · have h3 : ¬ (i.val < k + 1) := by intro h; exact h2 (Fin.ext (show i.val = k by omega))
              simp [h1, h2, h3]
        rw [Finset.sum_congr rfl (fun i _ => hsp i), Finset.sum_add_distrib]
        simp [kFin]
      have hdm : dividend.val = i4.val * PM31 + rem1.val := by
        rw [hi4_val, hrem1_val]; exact (Nat.div_add_mod' dividend.val PM31).symm
      rw [hsum_r, hsum_q]
      have h1 : rem.val * B32 ^ (k + 1) + (rank.val[k]!).val * B32 ^ k =
          (i4.val * PM31 + rem1.val) * B32 ^ k := by
        rw [← hdm, hdiv_val, Nat.pow_succ]; ring
      nlinarith

private theorem qm31_div_pass_spec (platform : I1.PlatformWord64) (rank : Array U32 8#usize) :
    ∃ q d, sampler.qm31_div_pass rank = ok (q, d) ∧
      d.val < PM31 ∧
      limbsVal rank = limbsVal q * PM31 + d.val := by
  have h8v : (8#usize).val = 8 := rfl
  have hP : PM31 = 2147483647 := rfl
  obtain ⟨q, r, hloop, hr_lt, _, heq⟩ :=
    qm31_div_pass_loop_spec platform 8 rank 0#u64 8#usize h8v (le_refl 8) (by decide)
  have hd_val : (UScalar.cast .U32 r).val = r.val := by
    have hr32 : r.bv.toNat < 2 ^ 32 := by change r.val < 2 ^ 32; omega
    simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hr32
  refine ⟨q, UScalar.cast .U32 r, ?_, by omega, ?_⟩
  · unfold sampler.qm31_div_pass
    rw [bind_pair_ok _ hloop]
    simp only [lift, bind_ok]
  · rw [hd_val]
    have h1 : (∑ i : Fin 8, if i.val < 8 then (rank.val[i.val]!).val * B32 ^ i.val else 0) = limbsVal rank := by
      unfold limbsVal; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    have h2 : (∑ i : Fin 8, if i.val < 8 then (q.val[i.val]!).val * B32 ^ i.val else 0) = limbsVal q := by
      unfold limbsVal; apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
    rw [h1, h2] at heq
    have hz : (0#u64).val = 0 := rfl
    rw [hz, Nat.zero_mul, Nat.add_zero] at heq
    exact heq

private theorem rank_eq_limbs_sum (s : State) :
    ∑ k : Fin 8, ((s ⟨4 * k.val, by omega⟩).val + 256 * (s ⟨4 * k.val + 1, by omega⟩).val +
      65536 * (s ⟨4 * k.val + 2, by omega⟩).val + 16777216 * (s ⟨4 * k.val + 3, by omega⟩).val) * B32 ^ k.val =
    PVSim.Semantic.rank s := by
  have hrank_sum : ∀ (m : Nat), m ≤ 32 →
      (List.range m).foldr (fun i n => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val + 256 * n) 0 =
      ∑ i : Fin 32, if i.val < m then (s i).val * 256 ^ i.val else 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      have hfold_add : ∀ (l : List Nat) (c : Nat),
          l.foldr (fun i n => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val + 256 * n) c =
          l.foldr (fun i n => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val + 256 * n) 0 + c * 256 ^ l.length := by
        intro l; induction l with
        | nil => intro c; simp
        | cons a tl ihl =>
          intro c
          simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
          rw [ihl c, ihl 0]; ring
      rw [hfold_add, List.length_range, ih (by omega), Nat.mul_zero, Nat.add_zero]
      have hmFin : (⟨m % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = ⟨m, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hmFin]
      let mFin : Fin 32 := ⟨m, by omega⟩
      have hsp : ∀ i : Fin 32,
          (if i.val < m + 1 then (s i).val * 256 ^ i.val else 0) =
          (if i.val < m then (s i).val * 256 ^ i.val else 0) +
          (if i = mFin then (s mFin).val * 256 ^ m else 0) := by
        intro i
        by_cases h1 : i.val < m
        · have hne : i ≠ mFin := fun h => by have := congrArg Fin.val h; dsimp [mFin] at this; omega
          simp [h1, show i.val < m + 1 by omega, hne]
        · by_cases h2 : i = mFin
          · subst h2; simp [mFin]
          · have h3 : ¬ (i.val < m + 1) := by intro h; exact h2 (Fin.ext (show i.val = m by omega))
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun i _ => hsp i), Finset.sum_add_distrib]
      simp [mFin]
  unfold PVSim.Semantic.rank
  rw [hrank_sum 32 (le_refl 32)]
  have h32 : (∑ i : Fin 32, if i.val < 32 then (s i).val * 256 ^ i.val else 0) =
      ∑ i : Fin 32, (s i).val * 256 ^ i.val := by
    apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
  rw [h32]
  have hsplit4 : ∀ (m : Nat) (g : Fin (4 * m) → Nat),
      (∑ i : Fin (4 * m), g i) =
      ∑ k : Fin m, (g ⟨4 * k.val, by omega⟩ + g ⟨4 * k.val + 1, by omega⟩ +
        g ⟨4 * k.val + 2, by omega⟩ + g ⟨4 * k.val + 3, by omega⟩) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro g
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (fun i => g ⟨i.val, by omega⟩)]
      have heq4 : (∑ i : Fin (4 * (m + 1)), g i) = ∑ i : Fin (4 * m + 4), g ⟨i.val, by omega⟩ :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ (fun _ => rfl)
      rw [heq4, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [hsplit4 8 (fun i => (s i).val * 256 ^ i.val)]
  apply Finset.sum_congr rfl
  intro k _
  have hb32 : B32 ^ k.val = 256 ^ (4 * k.val) := by
    rw [show B32 = 256 ^ 4 by decide, ← Nat.pow_mul, Nat.mul_comm]
  rw [hb32, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring

private theorem low_base_p_digits_loop0_spec (platform : I1.PlatformWord64) (s : State) :
    ∀ (rem : Nat) (rank : Array U32 8#usize) (i : Usize),
      i.val + rem = 8 →
      (∀ k : Fin 8, k.val < i.val →
        (rank.val[k.val]!).val =
          (s ⟨4 * k.val, by omega⟩).val + 256 * (s ⟨4 * k.val + 1, by omega⟩).val +
          65536 * (s ⟨4 * k.val + 2, by omega⟩).val + 16777216 * (s ⟨4 * k.val + 3, by omega⟩).val) →
      ∃ out, sampler.low_base_p_digits_loop0 (sourceState s) rank i = ok out ∧
        limbsVal out = PVSim.Semantic.rank s := by
  intro rem
  induction rem with
  | zero =>
    intro rank i hir hinv
    have h8v : (8#usize).val = 8 := rfl
    have hnot : ¬ (i < 8#usize) := by intro h; change i.val < (8#usize).val at h; omega
    have hbody : sampler.low_base_p_digits_loop0.body (sourceState s) rank i = ok (.done rank) := by
      unfold sampler.low_base_p_digits_loop0.body; simp only [hnot, ↓reduceIte]
    unfold sampler.low_base_p_digits_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨rank, rfl, ?_⟩
    have hsum : limbsVal rank =
        ∑ k : Fin 8, ((s ⟨4 * k.val, by omega⟩).val + 256 * (s ⟨4 * k.val + 1, by omega⟩).val +
          65536 * (s ⟨4 * k.val + 2, by omega⟩).val + 16777216 * (s ⟨4 * k.val + 3, by omega⟩).val) * B32 ^ k.val := by
      unfold limbsVal
      apply Finset.sum_congr rfl; intro k _
      rw [hinv k (by omega)]
    rw [hsum]
    exact rank_eq_limbs_sum s
  | succ rem ih =>
    intro rank i hir hinv
    have h4v : (4#usize).val = 4 := rfl
    have h8v : (8#usize).val = 8 := rfl
    have h32v : (32#usize).val = 32 := rfl
    have hi_lt : i.val < 8 := by omega
    have hlt : i < 8#usize := by change i.val < (8#usize).val; omega
    have hstart : (Usize.wrapping_mul 4#usize i).val = 4 * i.val := by
      rw [PlatformWord.usize_wrapping_mul_val 4#usize i (by rw [h4v]; omega), h4v]
    have hidx_byte : ∀ (off : Usize) (hoff : off.val < 4),
        Array.index_usize (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) off) =
          ok (U8.ofNatCore (s ⟨4 * i.val + off.val, by omega⟩).val (s ⟨4 * i.val + off.val, by omega⟩).isLt) := by
      intro off hoff
      have hadd : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) off).val = 4 * i.val + off.val := by
        rw [PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize i) off (by rw [hstart]; omega), hstart]
      have hl : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) off).val < (sourceState s).val.length := by
        rw [(sourceState s).property, h32v, hadd]; omega
      have hl' : (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) off).val < (sourceState s).length := by
        simpa [Array.length] using hl
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec (sourceState s) _ hl')
      rw [hx, hval]
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      have hss : ((sourceState s).val[4 * i.val + off.val]'(by rw [(sourceState s).property, h32v]; omega)).val =
          (s ⟨4 * i.val + off.val, by omega⟩).val := by
        have hm := sourceState_bytes s
        have hlen : (sourceState s).val.length = 32 := by rw [(sourceState s).property, h32v]
        have hlt32 : 4 * i.val + off.val < 32 := by omega
        have hblen : (bytes s).length = 32 := by simp [bytes]
        have hmap : ((sourceState s).val.map sourceByte)[4 * i.val + off.val]'(by rw [List.length_map, hlen]; exact hlt32) =
            (bytes s)[4 * i.val + off.val]'(by rw [hblen]; exact hlt32) := by
          simp only [hm]
        rw [List.getElem_map] at hmap
        have hb : (bytes s)[4 * i.val + off.val]'(by rw [hblen]; exact hlt32) =
            s ⟨4 * i.val + off.val, hlt32⟩ := by
          unfold bytes; rw [List.getElem_ofFn]
        rw [hb] at hmap
        have hv := congrArg Fin.val hmap
        simpa [sourceByte] using hv
      have hidx_eq : (sourceState s).val[(Usize.wrapping_add (Usize.wrapping_mul 4#usize i) off).val]'hl =
          (sourceState s).val[4 * i.val + off.val]'(by rw [(sourceState s).property, h32v]; omega) := by
        have hget : ∀ (a b : Nat) (ha : a < (sourceState s).val.length) (hb : b < (sourceState s).val.length),
            a = b → (sourceState s).val[a]'ha = (sourceState s).val[b]'hb := fun _ _ _ _ h => by subst h; rfl
        exact hget _ _ hl _ hadd
      rw [hidx_eq, hss]; simp [U8.ofNatCore]
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have hb0 : Array.index_usize (sourceState s) (Usize.wrapping_mul 4#usize i) =
        ok (U8.ofNatCore (s ⟨4 * i.val, by omega⟩).val (s ⟨4 * i.val, by omega⟩).isLt) := by
      have h := hidx_byte 0#usize (by rw [h0v]; decide)
      have hz : Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 0#usize = Usize.wrapping_mul 4#usize i := by
        apply UScalar.eq_of_val_eq
        rw [PlatformWord.usize_wrapping_add_val (Usize.wrapping_mul 4#usize i) 0#usize (by rw [hstart, h0v]; omega), h0v, Nat.add_zero]
      rw [hz] at h
      simpa [h0v] using h
    have hb1 := hidx_byte 1#usize (by rw [h1v]; decide)
    have hb2 := hidx_byte 2#usize (by rw [h2v]; decide)
    have hb3 := hidx_byte 3#usize (by rw [h3v]; decide)
    let b0 := U8.ofNatCore (s ⟨4 * i.val, by omega⟩).val (s ⟨4 * i.val, by omega⟩).isLt
    let b1 := U8.ofNatCore (s ⟨4 * i.val + 1, by omega⟩).val (s ⟨4 * i.val + 1, by omega⟩).isLt
    let b2 := U8.ofNatCore (s ⟨4 * i.val + 2, by omega⟩).val (s ⟨4 * i.val + 2, by omega⟩).isLt
    let b3 := U8.ofNatCore (s ⟨4 * i.val + 3, by omega⟩).val (s ⟨4 * i.val + 3, by omega⟩).isLt
    have hb1' : Array.index_usize (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 1#usize) = ok b1 := by
      simpa [b1, h1v] using hb1
    have hb2' : Array.index_usize (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 2#usize) = ok b2 := by
      simpa [b2, h2v] using hb2
    have hb3' : Array.index_usize (sourceState s) (Usize.wrapping_add (Usize.wrapping_mul 4#usize i) 3#usize) = ok b3 := by
      simpa [b3, h3v] using hb3
    let w := core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])
    have hw_val : w.val = (s ⟨4 * i.val, by omega⟩).val + 256 * (s ⟨4 * i.val + 1, by omega⟩).val +
        65536 * (s ⟨4 * i.val + 2, by omega⟩).val + 16777216 * (s ⟨4 * i.val + 3, by omega⟩).val := by
      have hspec := u32_from_le_bytes_val b0 b1 b2 b3
      have hbv0 : b0.val = (s ⟨4 * i.val, by omega⟩).val := by simp [b0]
      have hbv1 : b1.val = (s ⟨4 * i.val + 1, by omega⟩).val := by simp [b1]
      have hbv2 : b2.val = (s ⟨4 * i.val + 2, by omega⟩).val := by simp [b2]
      have hbv3 : b3.val = (s ⟨4 * i.val + 3, by omega⟩).val := by simp [b3]
      change (core.num.U32.from_le_bytes (Array.make 4#usize [b0, b1, b2, b3])).val = _
      rw [hspec, hbv0, hbv1, hbv2, hbv3]; ring
    have hupd : Array.update rank i w = ok (rank.set i w) :=
      array_update_eq rank i w (by rw [rank.property, h8v]; exact hi_lt)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.low_base_p_digits_loop0.body (sourceState s) rank i =
        ok (.cont (rank.set i w, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.low_base_p_digits_loop0.body
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      rw [hb0, bind_ok, hb1', bind_ok, hb2', bind_ok, hb3', bind_ok, hupd, bind_ok]
    unfold sampler.low_base_p_digits_loop0
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hr1_val : (rank.set i w).val = rank.val.set i.val w := array_set_val rank i w
    apply ih (rank.set i w) (Usize.wrapping_add i 1#usize) (by omega)
    intro k hk
    rw [hi1] at hk
    by_cases heq : k.val = i.val
    · have hget : (rank.set i w).val[k.val]! = w := by
        rw [hr1_val, heq, getElem!_pos _ _ (by rw [List.length_set, rank.property, h8v]; omega),
            List.getElem_set_self (by rw [List.length_set, rank.property, h8v]; omega)]
      rw [hget, hw_val]
      simp only [heq]
    · have hget : (rank.set i w).val[k.val]! = rank.val[k.val]! := by
        rw [hr1_val, getElem!_pos _ _ (by rw [List.length_set, rank.property, h8v]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos rank.val k.val (by rw [rank.property, h8v]; omega)]
      rw [hget]
      exact hinv k (by omega)

private theorem low_base_p_digits_loop1_spec (platform : I1.PlatformWord64) :
    ∀ (rem : Nat) (rank digits : Array U32 8#usize) (i : Usize),
      i.val + rem = 8 →
      (∀ k : Fin 8, k.val < i.val → (digits.val[k.val]!).val < PM31) →
      ∃ r' d', sampler.low_base_p_digits_loop1 rank digits i = ok (r', d') ∧
        (∀ k : Fin 8, (d'.val[k.val]!).val < PM31) ∧
        limbsVal rank * PM31 ^ i.val +
          (∑ k : Fin 8, if k.val < i.val then (digits.val[k.val]!).val * PM31 ^ k.val else 0) =
        limbsVal r' * PM31 ^ 8 + basePVal d' := by
  intro rem
  induction rem with
  | zero =>
    intro rank digits i hir hlt_d
    have h8v : (8#usize).val = 8 := rfl
    have hnot : ¬ (i < 8#usize) := by intro h; change i.val < (8#usize).val at h; omega
    have hbody : sampler.low_base_p_digits_loop1.body rank digits i = ok (.done (rank, digits)) := by
      unfold sampler.low_base_p_digits_loop1.body; simp only [hnot, ↓reduceIte]
    unfold sampler.low_base_p_digits_loop1
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    refine ⟨rank, digits, rfl, fun k => hlt_d k (by omega), ?_⟩
    have hsum : (∑ k : Fin 8, if k.val < 8 then (digits.val[k.val]!).val * PM31 ^ k.val else 0) = basePVal digits := by
      unfold basePVal; apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
    rw [show i.val = 8 by omega, hsum]
  | succ rem ih =>
    intro rank digits i hir hlt_d
    have h8v : (8#usize).val = 8 := rfl
    have hi_lt : i.val < 8 := by omega
    have hlt : i < 8#usize := by change i.val < (8#usize).val; omega
    obtain ⟨q, d, hpass, hd_lt, hpass_eq⟩ := qm31_div_pass_spec platform rank
    have hupd : Array.update digits i d = ok (digits.set i d) :=
      array_update_eq digits i d (by rw [digits.property, h8v]; exact hi_lt)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.low_base_p_digits_loop1.body rank digits i =
        ok (.cont (q, digits.set i d, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.low_base_p_digits_loop1.body
      simp only [hlt, ↓reduceIte]
      rw [bind_pair_ok _ hpass, hupd, bind_ok]
      simp only [lift, bind_ok]
    unfold sampler.low_base_p_digits_loop1
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hd1_val : (digits.set i d).val = digits.val.set i.val d := array_set_val digits i d
    obtain ⟨r', d', hloop, hd'_lt, heq⟩ := ih q (digits.set i d) (Usize.wrapping_add i 1#usize) (by omega)
      (by
        intro k hk; rw [hi1] at hk
        by_cases heq' : k.val = i.val
        · have hget : (digits.set i d).val[k.val]! = d := by
            rw [hd1_val, heq', getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                List.getElem_set_self (by rw [List.length_set, digits.property, h8v]; omega)]
          rw [hget]; exact hd_lt
        · have hget : (digits.set i d).val[k.val]! = digits.val[k.val]! := by
            rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                List.getElem_set_ne (by omega), ← getElem!_pos digits.val k.val (by rw [digits.property, h8v]; omega)]
          rw [hget]; exact hlt_d k (by omega))
    refine ⟨r', d', hloop, hd'_lt, ?_⟩
    rw [← heq, hi1]
    have hsum_next : (∑ k : Fin 8, if k.val < i.val + 1 then ((digits.set i d).val[k.val]!).val * PM31 ^ k.val else 0) =
        (∑ k : Fin 8, if k.val < i.val then (digits.val[k.val]!).val * PM31 ^ k.val else 0) +
        d.val * PM31 ^ i.val := by
      let iFin : Fin 8 := ⟨i.val, hi_lt⟩
      have hsp : ∀ k : Fin 8,
          (if k.val < i.val + 1 then ((digits.set i d).val[k.val]!).val * PM31 ^ k.val else 0) =
          (if k.val < i.val then (digits.val[k.val]!).val * PM31 ^ k.val else 0) +
          (if k = iFin then d.val * PM31 ^ i.val else 0) := by
        intro k
        by_cases h1 : k.val < i.val
        · have hne : k ≠ iFin := fun h => by have := congrArg Fin.val h; dsimp [iFin] at this; omega
          have hget : (digits.set i d).val[k.val]! = digits.val[k.val]! := by
            rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                List.getElem_set_ne (by omega), ← getElem!_pos digits.val k.val (by rw [digits.property, h8v]; omega)]
          simp only [h1, show k.val < i.val + 1 by omega, hne, ↓reduceIte, Nat.add_zero]
          rw [hget]
        · by_cases h2 : k = iFin
          · subst h2
            have hget : (digits.set i d).val[i.val]! = d := by
              rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                  List.getElem_set_self (by rw [List.length_set, digits.property, h8v]; omega)]
            simp only [show iFin.val < i.val + 1 by dsimp [iFin]; omega,
              show ¬ (iFin.val < i.val) by dsimp [iFin]; omega, ↓reduceIte, Nat.zero_add]
            dsimp [iFin]; rw [hget]
          · have h3 : ¬ (k.val < i.val + 1) := by intro h; exact h2 (Fin.ext (show k.val = i.val by omega))
            simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun k _ => hsp k), Finset.sum_add_distrib]
      simp [iFin]
    rw [hsum_next, hpass_eq, Nat.pow_succ]; ring

theorem basePVal_lt (d : Array U32 8#usize) (hd : ∀ k : Fin 8, (d.val[k.val]!).val < PM31) :
    basePVal d < PM31 ^ 8 := by
  have haux : ∀ (m : Nat), m ≤ 8 →
      (∑ k : Fin 8, if k.val < m then (d.val[k.val]!).val * PM31 ^ k.val else 0) < PM31 ^ m := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      let mFin : Fin 8 := ⟨m, by omega⟩
      have hsp : (∑ k : Fin 8, if k.val < m + 1 then (d.val[k.val]!).val * PM31 ^ k.val else 0) =
          (∑ k : Fin 8, if k.val < m then (d.val[k.val]!).val * PM31 ^ k.val else 0) +
          (d.val[m]!).val * PM31 ^ m := by
        have h1 : ∀ k : Fin 8,
            (if k.val < m + 1 then (d.val[k.val]!).val * PM31 ^ k.val else 0) =
            (if k.val < m then (d.val[k.val]!).val * PM31 ^ k.val else 0) +
            (if k = mFin then (d.val[m]!).val * PM31 ^ m else 0) := by
          intro k
          by_cases hlt : k.val < m
          · have hne : k ≠ mFin := fun h => by have := congrArg Fin.val h; dsimp [mFin] at this; omega
            simp [hlt, show k.val < m + 1 by omega, hne]
          · by_cases heq : k = mFin
            · subst heq; simp [mFin]
            · have h3 : ¬ (k.val < m + 1) := by intro h; exact heq (Fin.ext (show k.val = m by omega))
              simp [hlt, heq, h3]
        rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib]
        simp [mFin]
      rw [hsp, Nat.pow_succ]
      have hprev := ih (by omega)
      have hdm : (d.val[m]!).val + 1 ≤ PM31 := hd mFin
      have hpos : 0 < PM31 ^ m := Nat.pow_pos (by decide)
      nlinarith
  have h8 := haux 8 (le_refl 8)
  have heq : (∑ k : Fin 8, if k.val < 8 then (d.val[k.val]!).val * PM31 ^ k.val else 0) = basePVal d := by
    unfold basePVal; apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
  rw [← heq]; exact h8

theorem baseP_digit_eq (d : Array U32 8#usize) (hd : ∀ k : Fin 8, (d.val[k.val]!).val < PM31)
    (k : Fin 8) :
    (basePVal d / PM31 ^ k.val) % PM31 = (d.val[k.val]!).val := by
  let lo := ∑ j : Fin 8, if j.val < k.val then (d.val[j.val]!).val * PM31 ^ j.val else 0
  let hi := ∑ j : Fin 8, if k.val < j.val then (d.val[j.val]!).val * PM31 ^ (j.val - (k.val + 1)) else 0
  have hsplit : basePVal d = lo + (d.val[k.val]!).val * PM31 ^ k.val + hi * PM31 ^ (k.val + 1) := by
    unfold basePVal
    have hterm : ∀ j : Fin 8,
        (d.val[j.val]!).val * PM31 ^ j.val =
        (if j.val < k.val then (d.val[j.val]!).val * PM31 ^ j.val else 0) +
        (if j = k then (d.val[k.val]!).val * PM31 ^ k.val else 0) +
        (if k.val < j.val then (d.val[j.val]!).val * PM31 ^ (j.val - (k.val + 1)) else 0) * PM31 ^ (k.val + 1) := by
      intro j
      by_cases h1 : j.val < k.val
      · have hne : j ≠ k := fun h => by subst h; omega
        simp [h1, hne, show ¬ (k.val < j.val) by omega]
      · by_cases h2 : j = k
        · subst h2; simp
        · have h3 : k.val < j.val := by have : j.val ≠ k.val := fun h => h2 (Fin.ext h); omega
          simp only [h1, h2, h3, ↓reduceIte, Nat.zero_add]
          rw [Nat.mul_assoc, ← Nat.pow_add, show j.val - (k.val + 1) + (k.val + 1) = j.val by omega]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul]
    simp [lo, hi]
  have hlo_lt : lo < PM31 ^ k.val := by
    have haux : ∀ (m : Nat), m ≤ 8 →
        (∑ j : Fin 8, if j.val < m then (d.val[j.val]!).val * PM31 ^ j.val else 0) < PM31 ^ m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        let mFin : Fin 8 := ⟨m, by omega⟩
        have hsp : (∑ j : Fin 8, if j.val < m + 1 then (d.val[j.val]!).val * PM31 ^ j.val else 0) =
            (∑ j : Fin 8, if j.val < m then (d.val[j.val]!).val * PM31 ^ j.val else 0) +
            (d.val[m]!).val * PM31 ^ m := by
          have h1 : ∀ j : Fin 8,
              (if j.val < m + 1 then (d.val[j.val]!).val * PM31 ^ j.val else 0) =
              (if j.val < m then (d.val[j.val]!).val * PM31 ^ j.val else 0) +
              (if j = mFin then (d.val[m]!).val * PM31 ^ m else 0) := by
            intro j
            by_cases hlt : j.val < m
            · have hne : j ≠ mFin := fun h => by have := congrArg Fin.val h; dsimp [mFin] at this; omega
              simp [hlt, show j.val < m + 1 by omega, hne]
            · by_cases heq : j = mFin
              · subst heq; simp [mFin]
              · have h3 : ¬ (j.val < m + 1) := by intro h; exact heq (Fin.ext (show j.val = m by omega))
                simp [hlt, heq, h3]
          rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib]
          simp [mFin]
        rw [hsp, Nat.pow_succ]
        have hprev := ih (by omega)
        have hdm : (d.val[m]!).val + 1 ≤ PM31 := hd mFin
        have hpos : 0 < PM31 ^ m := Nat.pow_pos (by decide)
        nlinarith
    exact haux k.val (by omega)
  have hpos : 0 < PM31 ^ k.val := Nat.pow_pos (by decide)
  rw [hsplit, Nat.pow_succ, show lo + (d.val[k.val]!).val * PM31 ^ k.val + hi * (PM31 ^ k.val * PM31) =
      lo + ((d.val[k.val]!).val + hi * PM31) * PM31 ^ k.val by ring]
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo_lt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hd k)]

theorem low_base_p_digits_spec (platform : I1.PlatformWord64) (s : State) :
    ∃ digits q, sampler.low_base_p_digits (sourceState s) = ok (digits, q) ∧
      (∀ k : Fin 8, (digits.val[k.val]!).val < PM31) ∧
      q.val ≤ 256 ∧
      PVSim.Semantic.rank s = q.val * PM31 ^ 8 + basePVal digits := by
  have h0v : (0#usize).val = 0 := rfl
  have h8v : (8#usize).val = 8 := rfl
  obtain ⟨rank1, hloop0, hrank1⟩ :=
    low_base_p_digits_loop0_spec platform s 8 (Array.repeat 8#usize 0#u32) 0#usize (by omega)
      (fun _ hk => by omega)
  obtain ⟨rank2, digits, hloop1, hd_lt, hloop1_eq⟩ :=
    low_base_p_digits_loop1_spec platform 8 rank1 (Array.repeat 8#usize 0#u32) 0#usize (by omega)
      (fun _ hk => by omega)
  rw [h0v, Nat.pow_zero, Nat.mul_one, hrank1] at hloop1_eq
  have hsum0 : (∑ k : Fin 8, if k.val < 0 then ((Array.repeat 8#usize 0#u32).val[k.val]!).val * PM31 ^ k.val else 0) = 0 := by
    simp
  rw [hsum0, Nat.add_zero] at hloop1_eq
  have hrank_lt : PVSim.Semantic.rank s < 2 ^ 256 := by
    unfold PVSim.Semantic.rank
    have haux : ∀ (l : List Nat),
        l.foldr (fun i n => (s ⟨i % 32, Nat.mod_lt _ (by omega)⟩).val + 256 * n) 0 < 256 ^ l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.foldr_cons, List.length_cons, Nat.pow_succ]
        have hs : (s ⟨a % 32, Nat.mod_lt _ (by omega)⟩).val < 256 := (s _).isLt
        omega
    have h32 := haux (List.range 32)
    rw [List.length_range] at h32
    exact lt_of_lt_of_eq h32 (by norm_num)
  have hq_le : limbsVal rank2 ≤ 256 := by
    have h257 : 257 * PM31 ^ 8 > 2 ^ 256 := by norm_num [PM31]
    nlinarith
  have hq0 : (rank2.val[0]!).val = limbsVal rank2 := by
    have hge : ∀ i : Fin 8, 1 ≤ i.val → (rank2.val[i.val]!).val = 0 := by
      intro i hi
      by_contra hne
      have hpos : 1 ≤ (rank2.val[i.val]!).val := by omega
      have hge_b32 : B32 ≤ (rank2.val[i.val]!).val * B32 ^ i.val := by
        have hp : B32 ≤ B32 ^ i.val := by
          calc B32 = B32 ^ 1 := (Nat.pow_one _).symm
            _ ≤ B32 ^ i.val := Nat.pow_le_pow_right (by decide) hi
        nlinarith
      have hmem : (rank2.val[i.val]!).val * B32 ^ i.val ≤ limbsVal rank2 :=
        Finset.single_le_sum (f := fun j : Fin 8 => (rank2.val[j.val]!).val * B32 ^ j.val)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have : B32 > 256 := by decide
      omega
    unfold limbsVal
    rw [Fin.sum_univ_eight]
    simp only [hge 1 (by decide), hge 2 (by decide), hge 3 (by decide), hge 4 (by decide),
      hge 5 (by decide), hge 6 (by decide), hge 7 (by decide), Nat.zero_mul, Nat.add_zero,
      Fin.val_zero, Nat.pow_zero, Nat.mul_one]
  have hidx0 : Array.index_usize rank2 0#usize = ok rank2.val[0]! := by
    have hl : (0#usize).val < rank2.val.length := by rw [rank2.property, h8v, h0v]; decide
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec rank2 0#usize (by simpa [Array.length] using hl))
    rw [hx, hval, ← getElem!_pos rank2.val _ hl, h0v]
  refine ⟨digits, rank2.val[0]!, ?_, hd_lt, by omega, by rw [hq0]; exact hloop1_eq⟩
  unfold sampler.low_base_p_digits
  simp only [hloop0, bind_ok]
  rw [bind_pair_ok _ hloop1, hidx0, bind_ok]

theorem decode8_spec (_platform : I1.PlatformWord64)
    (digits : Array U32 8#usize) (hd : ∀ k : Fin 8, (digits.val[k.val]!).val < PM31) :
    ∃ w, sampler.decode8 digits = ok w ∧
      wideExactEqE5 w (fun k : Fin 8 => ⟨(digits.val[k.val]!).val, hd k⟩) := by
  have h8v : (8#usize).val = 8 := rfl
  have hidx : ∀ (i : Usize), i.val < 8 → Array.index_usize digits i = ok digits.val[i.val]! := by
    intro i hi
    have hl : i.val < digits.val.length := by rw [digits.property, h8v]; exact hi
    obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec digits i (by simpa [Array.length] using hl))
    rw [hx, hval, ← getElem!_pos digits.val _ hl]
  have hrem : ∀ (x : U32), x.val < PM31 → x % aspis_core.field.P = ok x := by
    intro x hx
    have hp : aspis_core.field.P.val = PM31 := by unfold aspis_core.field.P PM31; decide
    have hp_ne : (aspis_core.field.P.val != 0) = true := by rw [hp]; decide
    simp only [HMod.hMod, UScalar.rem, hp_ne, ↓reduceIte, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    show x.val % aspis_core.field.P.val = x.val
    rw [hp]; exact Nat.mod_eq_of_lt hx
  have hcm : ∀ (a b : U32), aspis_core.field.CM31.new a b =
      ok { a := a, b := b } := fun _ _ => rfl
  have hcanon : ∀ (a b c d : U32), a.val < PM31 → b.val < PM31 → c.val < PM31 → d.val < PM31 →
      aspis_core.field.wide_exact.canonical_qm31
        { c0 := { a := a, b := b }, c1 := { a := c, b := d } } =
      ok { c0 := { a := a, b := b }, c1 := { a := c, b := d } } := by
    intro a b c d ha hb hc hd'
    unfold aspis_core.field.wide_exact.canonical_qm31
      aspis_core.field.wide_exact.canonical_qm31.closure.Insts.CoreOpsFunctionFnTupleM31M31.call
    simp only [hrem a ha, hrem b hb, hrem c hc, hrem d hd', bind_ok]
  refine ⟨{ c0 := { c0 := { a := digits.val[0]!, b := digits.val[1]! },
                    c1 := { a := digits.val[2]!, b := digits.val[3]! } },
            c1 := { c0 := { a := digits.val[4]!, b := digits.val[5]! },
                    c1 := { a := digits.val[6]!, b := digits.val[7]! } } }, ?_, ?_⟩
  · unfold sampler.decode8 aspis_core.field.wide_exact.WideExact.new
    have h0v : (0#usize).val = 0 := rfl
    have h1v : (1#usize).val = 1 := rfl
    have h2v : (2#usize).val = 2 := rfl
    have h3v : (3#usize).val = 3 := rfl
    have h4v : (4#usize).val = 4 := rfl
    have h5v : (5#usize).val = 5 := rfl
    have h6v : (6#usize).val = 6 := rfl
    have h7v : (7#usize).val = 7 := rfl
    have h0 := hidx 0#usize (by rw [h0v]; decide)
    have h1 := hidx 1#usize (by rw [h1v]; decide)
    have h2 := hidx 2#usize (by rw [h2v]; decide)
    have h3 := hidx 3#usize (by rw [h3v]; decide)
    have h4 := hidx 4#usize (by rw [h4v]; decide)
    have h5 := hidx 5#usize (by rw [h5v]; decide)
    have h6 := hidx 6#usize (by rw [h6v]; decide)
    have h7 := hidx 7#usize (by rw [h7v]; decide)
    simp only [h0v, h1v, h2v, h3v, h4v, h5v, h6v, h7v] at h0 h1 h2 h3 h4 h5 h6 h7
    rw [h0, bind_ok, h1, bind_ok, hcm, bind_ok,
        h2, bind_ok, h3, bind_ok, hcm, bind_ok,
        h4, bind_ok, h5, bind_ok, hcm, bind_ok,
        h6, bind_ok, h7, bind_ok, hcm, bind_ok,
        hcanon _ _ _ _ (hd ⟨0, by omega⟩) (hd ⟨1, by omega⟩) (hd ⟨2, by omega⟩) (hd ⟨3, by omega⟩), bind_ok,
        hcanon _ _ _ _ (hd ⟨4, by omega⟩) (hd ⟨5, by omega⟩) (hd ⟨6, by omega⟩) (hd ⟨7, by omega⟩), bind_ok]
  · intro k; fin_cases k <;> rfl

private theorem u64_add_from_u32_val (a b : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from a) (core.convert.num.FromU64U32.from b)).val =
      a.val + b.val := by
  have hfrom_u32 : ∀ (u : U32), (core.convert.num.FromU64U32.from u).val = u.val := by
    intro u
    have hu32 : u.bv.toNat < 2 ^ 64 := lt_trans u.bv.isLt (by decide)
    change (BitVec.setWidth 64 u.bv).toNat = u.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hu32
  have ha : a.val < 2 ^ 32 := a.bv.isLt
  have hb : b.val < 2 ^ 32 := b.bv.isLt
  rw [U64.wrapping_add_val_eq, hfrom_u32, hfrom_u32]
  have hs64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by
    simp [UScalar.size, U64.size, U64.numBits, UScalarTy.numBits]
  rw [hs64]; exact Nat.mod_eq_of_lt (by omega)

theorem add_small_base_p_loop_spec (platform : I1.PlatformWord64) :
    ∀ (rem : Nat) (digits : Array U32 8#usize) (carry : U32) (i : Usize),
      i.val + rem = 8 →
      (∀ k : Fin 8, (digits.val[k.val]!).val < PM31) →
      carry.val < PM31 →
      (rem = 0 → carry.val ≤ 1) →
      ∃ out c', sampler.add_small_base_p_loop digits carry i = ok (out, c') ∧
        (∀ k : Fin 8, (out.val[k.val]!).val < PM31) ∧
        c'.val ≤ 1 ∧
        basePVal digits + carry.val * PM31 ^ i.val = basePVal out + c'.val * PM31 ^ 8 := by
  intro rem
  induction rem with
  | zero =>
    intro digits carry i hir hd hc hc0
    have h8v : (8#usize).val = 8 := rfl
    have hnot : ¬ (i < 8#usize) := by intro h; change i.val < (8#usize).val at h; omega
    have hbody : sampler.add_small_base_p_loop.body digits carry i = ok (.done (digits, carry)) := by
      unfold sampler.add_small_base_p_loop.body; simp only [hnot, ↓reduceIte]
    unfold sampler.add_small_base_p_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    exact ⟨digits, carry, rfl, hd, hc0 rfl, by rw [show i.val = 8 by omega]⟩
  | succ rem ih =>
    intro digits carry i hir hd hc _
    have h8v : (8#usize).val = 8 := rfl
    have hP : PM31 = 2147483647 := rfl
    have hi_lt : i.val < 8 := by omega
    have hlt : i < 8#usize := by change i.val < (8#usize).val; omega
    have hidx : Array.index_usize digits i = ok digits.val[i.val]! := by
      have hl : i.val < digits.val.length := by rw [digits.property, h8v]; exact hi_lt
      obtain ⟨x, hx, hval⟩ := I2.spec_to_ok29 (Array.index_usize_spec digits i (by simpa [Array.length] using hl))
      rw [hx, hval, ← getElem!_pos digits.val _ hl]
    let sum := U64.wrapping_add (core.convert.num.FromU64U32.from digits.val[i.val]!)
      (core.convert.num.FromU64U32.from carry)
    have hsum_val : sum.val = (digits.val[i.val]!).val + carry.val :=
      u64_add_from_u32_val digits.val[i.val]! carry
    obtain ⟨i5, hi5, hi5_val⟩ := u64_rem_p_val sum
    obtain ⟨i8, hi8, hi8_val⟩ := u64_div_p_val sum
    have hd_i : (digits.val[i.val]!).val < PM31 := hd ⟨i.val, hi_lt⟩
    have hi5_lt : i5.val < PM31 := by rw [hi5_val]; exact Nat.mod_lt _ (by decide)
    have hi8_le : i8.val ≤ 1 := by
      rw [hi8_val, hsum_val]
      have : (digits.val[i.val]!).val + carry.val < 2 * PM31 := by omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    have hi6_val : (UScalar.cast .U32 i5).val = i5.val := by
      have h5 : i5.bv.toNat < 2 ^ 32 := by change i5.val < 2 ^ 32; omega
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt h5
    have hadd1_val : (UScalar.cast .U32 i8).val = i8.val := by
      have h8 : i8.bv.toNat < 2 ^ 32 := by change i8.val < 2 ^ 32; omega
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt h8
    have hupd : Array.update digits i (UScalar.cast .U32 i5) = ok (digits.set i (UScalar.cast .U32 i5)) :=
      array_update_eq digits i _ (by rw [digits.property, h8v]; exact hi_lt)
    have hi1 : (Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      usize_wrapping_add_one_x8 platform i (by omega)
    have hbody : sampler.add_small_base_p_loop.body digits carry i =
        ok (.cont (digits.set i (UScalar.cast .U32 i5), UScalar.cast .U32 i8, Usize.wrapping_add i 1#usize)) := by
      unfold sampler.add_small_base_p_loop.body
      dsimp only [sum] at hi5 hi8
      simp only [hlt, ↓reduceIte, hidx, hi5, hupd, hi8, lift, bind_tc_eq, bind_ok]
    unfold sampler.add_small_base_p_loop
    rw [loop.eq_def]; dsimp only; rw [hbody, bind_ok]
    have hd1_val : (digits.set i (UScalar.cast .U32 i5)).val = digits.val.set i.val (UScalar.cast .U32 i5) :=
      array_set_val digits i _
    obtain ⟨out, c', hloop, hout_lt, hc'_le, heq⟩ :=
      ih (digits.set i (UScalar.cast .U32 i5)) (UScalar.cast .U32 i8) (Usize.wrapping_add i 1#usize)
        (by omega)
        (by
          intro k
          by_cases heq' : k.val = i.val
          · have hget : (digits.set i (UScalar.cast .U32 i5)).val[k.val]! = UScalar.cast .U32 i5 := by
              rw [hd1_val, heq', getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                  List.getElem_set_self (by rw [List.length_set, digits.property, h8v]; omega)]
            rw [hget, hi6_val]; exact hi5_lt
          · have hget : (digits.set i (UScalar.cast .U32 i5)).val[k.val]! = digits.val[k.val]! := by
              rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                  List.getElem_set_ne (by omega), ← getElem!_pos digits.val k.val (by rw [digits.property, h8v]; omega)]
            rw [hget]; exact hd k)
        (by omega) (fun _ => by omega)
    refine ⟨out, c', hloop, hout_lt, hc'_le, ?_⟩
    rw [← heq, hi1, hadd1_val]
    have hbp : basePVal (digits.set i (UScalar.cast .U32 i5)) + (digits.val[i.val]!).val * PM31 ^ i.val =
        basePVal digits + i5.val * PM31 ^ i.val := by
      unfold basePVal
      let iFin : Fin 8 := ⟨i.val, hi_lt⟩
      have hdiff : ∀ k : Fin 8,
          (((digits.set i (UScalar.cast .U32 i5)).val[k.val]!).val * PM31 ^ k.val +
            if k = iFin then (digits.val[i.val]!).val * PM31 ^ i.val else 0) =
          ((digits.val[k.val]!).val * PM31 ^ k.val +
            if k = iFin then i5.val * PM31 ^ i.val else 0) := by
        intro k
        by_cases heq' : k = iFin
        · subst heq'
          have hget : (digits.set i (UScalar.cast .U32 i5)).val[i.val]! = UScalar.cast .U32 i5 := by
            rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                List.getElem_set_self (by rw [List.length_set, digits.property, h8v]; omega)]
          simp only [↓reduceIte]
          dsimp [iFin]; rw [hget, hi6_val]; omega
        · have hne : i.val ≠ k.val := fun h => heq' (Fin.ext h.symm)
          have hget : (digits.set i (UScalar.cast .U32 i5)).val[k.val]! = digits.val[k.val]! := by
            rw [hd1_val, getElem!_pos _ _ (by rw [List.length_set, digits.property, h8v]; omega),
                List.getElem_set_ne hne, ← getElem!_pos digits.val k.val (by rw [digits.property, h8v]; omega)]
          simp only [heq', ↓reduceIte]
          rw [hget]
      have hsum_eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun k _ => hdiff k)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_eq
      exact hsum_eq
    have hdm : (digits.val[i.val]!).val + carry.val = i8.val * PM31 + i5.val := by
      rw [hi8_val, hi5_val, ← hsum_val]; exact (Nat.div_add_mod' sum.val PM31).symm
    have h1 : (digits.val[i.val]!).val * PM31 ^ i.val + carry.val * PM31 ^ i.val =
        i5.val * PM31 ^ i.val + i8.val * PM31 ^ (i.val + 1) := by
      have hmul : ((digits.val[i.val]!).val + carry.val) * PM31 ^ i.val =
          (i8.val * PM31 + i5.val) * PM31 ^ i.val := congrArg (· * PM31 ^ i.val) hdm
      rw [Nat.pow_succ]; linarith
    omega

#print axioms low_base_p_digits_spec
#print axioms decode8_spec
#print axioms add_small_base_p_loop_spec

end PTOP.R2L.S8
end
