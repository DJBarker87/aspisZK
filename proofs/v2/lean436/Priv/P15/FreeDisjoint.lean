import Priv.P14.Causal
import P6.Active

noncomputable section
namespace V2.ZK.P15
open Sound Sound.IOP Sound.IOP.Payment Honest Concrete
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint V2.ZK.Campaign.Seeded.Online.Wire.Attempted
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

/-! ### 1. Disjointness of fixed `Concrete.freeMap` from every constrained payment cell -/

theorem swapDigits_1023 : Payment.swapDigits ⟨1023, by decide⟩ = ⟨1023, by decide⟩ := by
  apply Fin.ext; decide

theorem perm_number_symm (r : Fin 1024) :
    Payment.perm (Payment.number.symm r) = Payment.number.symm (Payment.swapDigits r) := by
  simp only [Payment.perm, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem dir_eq_zero_of_constrained (u : Concrete.Free) (c : Fin 27) (r : Fin 1024)
    (hr : r.val < 1023) (hc : c.val < 27 - Concrete.width (r.val / 16) (r.val % 16)) :
    Concrete.dir u c (Payment.perm (Payment.number.symm r)) = 0 := by
  have h1023 : Payment.perm (Payment.number.symm r) ≠ Payment.number.symm ⟨1023, by decide⟩ := by
    rw [perm_number_symm]
    intro h
    have hsw : Payment.swapDigits r = ⟨1023, by decide⟩ := Payment.number.symm.injective h
    have hr' : r = ⟨1023, by decide⟩ := by
      have := congrArg Payment.swapDigits hsw
      rw [Payment.involution, swapDigits_1023] at this
      exact this
    exact (Nat.ne_of_lt hr) (congrArg Fin.val hr')
  have hu2 : Concrete.unit (Concrete.col u) 1023 c (Payment.perm (Payment.number.symm r)) = 0 := by
    unfold Concrete.unit
    by_cases hcu : c = Concrete.col u
    · subst hcu
      rw [Pi.single_eq_same]
      exact Pi.single_eq_of_ne h1023 1
    · rw [Pi.single_eq_of_ne hcu]; rfl
  have hu1 : Concrete.unit (Concrete.col u) (Concrete.coeff u) c
      (Payment.perm (Payment.number.symm r)) = 0 := by
    unfold Concrete.unit
    by_cases hcu : c = Concrete.col u
    · subst hcu
      rw [Pi.single_eq_same]
      apply Pi.single_eq_of_ne
      intro hrow
      rw [perm_number_symm] at hrow
      have hsw : Payment.swapDigits r = Concrete.coeff u := Payment.number.symm.injective hrow
      have hr_eq : r = finProdFinEquiv u.1 := by
        have := congrArg Payment.swapDigits hsw
        rw [Payment.involution, Concrete.coeff, Payment.involution] at this
        exact this
      have hrval : r.val = 16 * u.1.1.val + u.1.2.val := by
        rw [hr_eq]; simp [finProdFinEquiv]; omega
      have hdiv : r.val / 16 = u.1.1.val := by have := u.1.2.isLt; omega
      have hmod : r.val % 16 = u.1.2.val := by have := u.1.2.isLt; omega
      have hcval : (Concrete.col u).val = 27 - Concrete.width u.1.1.val u.1.2.val + u.2.val := rfl
      rw [hdiv, hmod, hcval] at hc
      omega
    · rw [Pi.single_eq_of_ne hcu]; rfl
  simp only [Concrete.dir, Pi.sub_apply, hu1]
  split_ifs
  · rw [hu2, sub_self]
  · simp

theorem freeMap_eq_zero_of_constrained (x : V M 8250) (c : Fin 27) (r : Fin 1024)
    (hr : r.val < 1023) (hc : c.val < 27 - Concrete.width (r.val / 16) (r.val % 16)) :
    Concrete.freeMap x c (Payment.perm (Payment.number.symm r)) = 0 := by
  rw [Concrete.freeMap, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro u _
  simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    dir_eq_zero_of_constrained u c r hr hc, mul_zero]

attribute [local irreducible] Concrete.freeMap Concrete.column

theorem realTrace_cell_eq (t : IOP.Witness M) (x : V M 8250) (act₁ act₂ : V F 414)
    (r c : ℕ) (hr : r < 1023) (hc : c < 27)
    (hcon : c < 27 - Concrete.width (r / 16) (r % 16)) :
    Payment.cell (Payment.base (realTrace t x act₁)) r c =
      Payment.cell (Payment.base (realTrace t 0 act₂)) r c := by
  have hr1024 : r % 1024 = r := Nat.mod_eq_of_lt (by omega)
  have hc27 : c % 27 = c := Nat.mod_eq_of_lt hc
  have hfm : Concrete.freeMap x ⟨c % 27, by omega⟩
      (Payment.perm (Payment.number.symm ⟨r % 1024, by omega⟩)) = 0 := by
    apply freeMap_eq_zero_of_constrained
    · dsimp only; omega
    · dsimp only; rw [hr1024, hc27]; exact hcon
  unfold Payment.cell Payment.base realTrace
  simp only [show (IOP.baseCol ⟨c % 27, by omega⟩).val < 27 from Nat.mod_lt c (by decide),
    dite_true, map_zero, zero_add]
  apply congrArg (algebraMap M F)
  have hcol : (⟨(IOP.baseCol ⟨c % 27, by omega⟩).val, Nat.mod_lt c (by decide)⟩ : Fin 27) = ⟨c % 27, by omega⟩ := rfl
  simp only [Pi.add_apply, hcol, hfm, zero_add]

/-! ### 2. Abstract constrained-cell congruence for all 31 AIR lanes and 133 copy edges -/

private theorem width_early_lt13 (b l : ℕ) (hb : b < 57) (hl : l < 13) :
    24 ≤ 27 - Concrete.width b l := by
  unfold Concrete.width Concrete.early
  rw [if_pos hb]
  split_ifs <;> omega

private theorem width_early_quad (b l : ℕ) (hb : b < 57) (hl1 : 2 ≤ l) (hl2 : l < 6) :
    Concrete.width b l = 0 := by
  unfold Concrete.width Concrete.early
  rw [if_pos hb, if_neg (by omega), if_pos ⟨hl1, hl2⟩]

private theorem xor12_mul16 : ∀ b : Fin 64, (16 * b.val) ^^^ 12 = 16 * b.val + 12 := by
  decide

private theorem external_congr_24 {z₁ z₂ : Payment.State} (hz : ∀ c < 24, z₁ c = z₂ c) :
    ∀ c < 24, Payment.external z₁ c = Payment.external z₂ c := by
  have hm : ∀ i < 24,
      (match i % 4 with
       | 0 => 2 * z₁ (4 * (i / 4)) + 3 * z₁ (4 * (i / 4) + 1) + z₁ (4 * (i / 4) + 2) + z₁ (4 * (i / 4) + 3)
       | 1 => z₁ (4 * (i / 4)) + 2 * z₁ (4 * (i / 4) + 1) + 3 * z₁ (4 * (i / 4) + 2) + z₁ (4 * (i / 4) + 3)
       | 2 => z₁ (4 * (i / 4)) + z₁ (4 * (i / 4) + 1) + 2 * z₁ (4 * (i / 4) + 2) + 3 * z₁ (4 * (i / 4) + 3)
       | _ => 3 * z₁ (4 * (i / 4)) + z₁ (4 * (i / 4) + 1) + z₁ (4 * (i / 4) + 2) + 2 * z₁ (4 * (i / 4) + 3)) =
      (match i % 4 with
       | 0 => 2 * z₂ (4 * (i / 4)) + 3 * z₂ (4 * (i / 4) + 1) + z₂ (4 * (i / 4) + 2) + z₂ (4 * (i / 4) + 3)
       | 1 => z₂ (4 * (i / 4)) + 2 * z₂ (4 * (i / 4) + 1) + 3 * z₂ (4 * (i / 4) + 2) + z₂ (4 * (i / 4) + 3)
       | 2 => z₂ (4 * (i / 4)) + z₂ (4 * (i / 4) + 1) + 2 * z₂ (4 * (i / 4) + 2) + 3 * z₂ (4 * (i / 4) + 3)
       | _ => 3 * z₂ (4 * (i / 4)) + z₂ (4 * (i / 4) + 1) + z₂ (4 * (i / 4) + 2) + 2 * z₂ (4 * (i / 4) + 3)) := by
    intro i hi
    rw [hz (4 * (i / 4)) (by omega), hz (4 * (i / 4) + 1) (by omega),
        hz (4 * (i / 4) + 2) (by omega), hz (4 * (i / 4) + 3) (by omega)]
  intro c hc
  unfold Payment.external
  exact congrArg₂ (· + ·) (hm c hc) (Finset.sum_congr rfl fun k _ => hm (4 * k.val + c % 4) (by omega))

private theorem full_congr_24 (rn : ℕ) {z₁ z₂ : Payment.State} (hz : ∀ c < 24, z₁ c = z₂ c) :
    ∀ c < 24, Payment.full rn z₁ c = Payment.full rn z₂ c :=
  external_congr_24 fun i hi => by simp only [hz i hi]

private theorem partialRound_congr_24 (rn : ℕ) {z₁ z₂ : Payment.State} {u₁ u₂ : F}
    (hz : ∀ c < 24, z₁ c = z₂ c) (hu : u₁ = u₂) :
    ∀ c < 24, Payment.partialRound rn z₁ u₁ c = Payment.partialRound rn z₂ u₂ c := by
  intro c hc
  unfold Payment.partialRound
  have hy : ∀ i : Fin 24,
      (if i.val = 0 then (u₁ + ((Payment.partialConstants[rn]?.getD 0 : ℕ) : F)) ^ 5 else z₁ i.val) =
      (if i.val = 0 then (u₂ + ((Payment.partialConstants[rn]?.getD 0 : ℕ) : F)) ^ 5 else z₂ i.val) := by
    intro i; split_ifs
    · rw [hu]
    · exact hz i.val i.isLt
  have hs : (∑ j : Fin 24, if j.val = 0 then (u₁ + ((Payment.partialConstants[rn]?.getD 0 : ℕ) : F)) ^ 5 else z₁ j.val) =
      (∑ j : Fin 24, if j.val = 0 then (u₂ + ((Payment.partialConstants[rn]?.getD 0 : ℕ) : F)) ^ 5 else z₂ j.val) :=
    Finset.sum_congr rfl fun j _ => hy j
  dsimp only
  by_cases hc0 : c = 0
  · rw [if_pos hc0, if_pos hc0, hs, if_pos rfl, if_pos rfl, hu]
  · rw [if_neg hc0, if_neg hc0, hs, if_neg hc0, if_neg hc0, hz c hc]

private theorem poseidon_congr (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (hr : r < 1024) (g : ℕ) :
    Payment.poseidon r (Payment.cell a₁ r) (Payment.cell a₁ (r + 1)) (Payment.cell a₁ (r ^^^ 12)) g =
    Payment.poseidon r (Payment.cell a₂ r) (Payment.cell a₂ (r + 1)) (Payment.cell a₂ (r ^^^ 12)) g := by
  unfold Payment.poseidon
  dsimp only
  by_cases hcond : r / 16 < 57 ∧ r % 16 < 11
  · rw [if_pos hcond, if_pos hcond]
    rcases hcond with ⟨hb, hl⟩
    have hz24 : ∀ c < 24, Payment.cell a₁ r c = Payment.cell a₂ r c := fun c hc =>
      hcell r c (by omega) (by omega) (lt_of_lt_of_le hc (width_early_lt13 (r / 16) (r % 16) hb (by omega)))
    have hy24 : ∀ c < 24, Payment.cell a₁ (r + 1) c = Payment.cell a₂ (r + 1) c := by
      intro c hc
      have hdiv : (r + 1) / 16 = r / 16 := by omega
      have hmod : (r + 1) % 16 = r % 16 + 1 := by omega
      exact hcell (r + 1) c (by omega) (by omega)
        (by rw [hdiv, hmod]; exact lt_of_lt_of_le hc (width_early_lt13 (r / 16) (r % 16 + 1) hb (by omega)))
    have hstep :
        (∀ c < 24, (Payment.step (r % 16) (Payment.cell a₁ r) (Payment.cell a₁ (r ^^^ 12))).1 c =
                   (Payment.step (r % 16) (Payment.cell a₂ r) (Payment.cell a₂ (r ^^^ 12))).1 c) ∧
        (∀ c < 4,  (Payment.step (r % 16) (Payment.cell a₁ r) (Payment.cell a₁ (r ^^^ 12))).2 c =
                   (Payment.step (r % 16) (Payment.cell a₂ r) (Payment.cell a₂ (r ^^^ 12))).2 c) := by
      unfold Payment.step
      by_cases h0 : r % 16 = 0
      · rw [if_pos h0, if_pos h0]
        have hx14 : ∀ c < 14, Payment.cell a₁ (r ^^^ 12) c = Payment.cell a₂ (r ^^^ 12) c := by
          intro c hc
          have h16 : r = 16 * (r / 16) := by omega
          have hxor : r ^^^ 12 = r + 12 := by
            conv_lhs => rw [h16]
            rw [xor12_mul16 ⟨r / 16, by omega⟩, ← h16]
          rw [hxor]
          have hdiv : (r + 12) / 16 = r / 16 := by omega
          have hmod : (r + 12) % 16 = 12 := by omega
          exact hcell (r + 12) c (by omega) (by omega)
            (by rw [hdiv, hmod]; exact lt_of_lt_of_le (by omega) (width_early_lt13 (r / 16) 12 hb (by decide)))
        refine ⟨full_congr_24 1 (full_congr_24 0 (external_congr_24 fun c hc => ?_)), fun _ _ => rfl⟩
        by_cases h14 : c < 14
        · rw [if_pos h14, if_pos h14, hz24 c hc, hx14 c h14]
        · rw [if_neg h14, if_neg h14, hz24 c hc]
      · rw [if_neg h0, if_neg h0]
        by_cases h1 : r % 16 = 1
        · rw [if_pos h1, if_pos h1]
          exact ⟨full_congr_24 3 (full_congr_24 2 hz24), fun _ _ => rfl⟩
        · rw [if_neg h1, if_neg h1]
          by_cases h5 : r % 16 ≤ 5
          · rw [if_pos h5, if_pos h5]
            have hz27 : ∀ c < 27, Payment.cell a₁ r c = Payment.cell a₂ r c := fun c hc =>
              hcell r c (by omega) hc (by rw [width_early_quad (r / 16) (r % 16) hb (by omega) (by omega)]; omega)
            unfold Payment.quad
            have hu := partialRound_congr_24 (4 * (r % 16 - 2)) hz24 (hz24 0 (by decide))
            have hv := partialRound_congr_24 (4 * (r % 16 - 2) + 1) hu (hz27 24 (by decide))
            have hw := partialRound_congr_24 (4 * (r % 16 - 2) + 2) hv (hz27 25 (by decide))
            have hn := partialRound_congr_24 (4 * (r % 16 - 2) + 3) hw (hz27 26 (by decide))
            refine ⟨hn, fun c _ => ?_⟩
            match c with
            | 0 => exact congrArg₂ (· - ·) (hz27 24 (by decide)) (hu 0 (by decide))
            | 1 => exact congrArg₂ (· - ·) (hz27 25 (by decide)) (hv 0 (by decide))
            | 2 => exact congrArg₂ (· - ·) (hz27 26 (by decide)) (hw 0 (by decide))
            | _ + 3 => rfl
          · rw [if_neg h5, if_neg h5]
            by_cases h8 : r % 16 ≤ 8
            · rw [if_pos h8, if_pos h8]
              have hu := partialRound_congr_24 (16 + 2 * (r % 16 - 6)) hz24 (hz24 0 (by decide))
              exact ⟨partialRound_congr_24 (16 + 2 * (r % 16 - 6) + 1) hu (hu 0 (by decide)), fun _ _ => rfl⟩
            · rw [if_neg h8, if_neg h8]
              exact ⟨full_congr_24 (4 + 2 * (r % 16 - 9) + 1) (full_congr_24 (4 + 2 * (r % 16 - 9)) hz24),
                fun _ _ => rfl⟩
    by_cases hg : g < 6
    · rw [if_pos hg, if_pos hg]
      refine congrArg₂ (· - ·) ?_ ?_
      · unfold Payment.pack; exact Finset.sum_congr rfl fun i _ => congrArg _ (hy24 (4 * g + i.val) (by omega))
      · unfold Payment.pack; exact Finset.sum_congr rfl fun i _ => congrArg _ (hstep.1 (4 * g + i.val) (by omega))
    · rw [if_neg hg, if_neg hg]
      unfold Payment.pack
      exact Finset.sum_congr rfl fun i _ => congrArg _ (by
        simp only [mul_zero, zero_add]; exact hstep.2 i.val i.isLt)
  · rw [if_neg hcond, if_neg hcond]

private theorem payment_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (hr : r < 1024) (i : ℕ) :
    Payment.payment s r (Payment.cell a₁ r) (Payment.cell a₁ (r + 1)) (Payment.cell a₁ (r ^^^ 12)) i =
    Payment.payment s r (Payment.cell a₂ r) (Payment.cell a₂ (r + 1)) (Payment.cell a₂ (r ^^^ 12)) i := by
  unfold Payment.payment
  by_cases hi24 : i < 24
  · rw [if_pos hi24, if_pos hi24]
    by_cases hocc : r = 1017 ∨ r = 1018
    · rw [if_pos hocc, if_pos hocc]
      unfold Payment.occupancy
      dsimp only
      rcases hocc with rfl | rfl
      · have hw : Concrete.width (1017 / 16) (1017 % 16) = 14 := by decide
        have hz : ∀ c < 13, Payment.cell a₁ 1017 c = Payment.cell a₂ 1017 c :=
          fun c hc => hcell 1017 c (by decide) (by omega) (by rw [hw]; omega)
        by_cases h0 : i = 0
        · rw [if_pos h0, if_pos h0, hz 0 (by decide)]
        · rw [if_neg h0, if_neg h0]
          by_cases h1 : i = 1
          · rw [if_pos h1, if_pos h1, hz 11 (by decide), hz 1 (by decide), hz 0 (by decide)]
          · rw [if_neg h1, if_neg h1]
            by_cases h13 : i < 13
            · rw [if_pos h13, if_pos h13, hz 0 (by decide), hz (i - 1) (by omega)]
            · rw [if_neg h13, if_neg h13]
              by_cases heq13 : i = 13
              · rw [if_pos heq13, if_pos heq13, if_pos rfl, if_pos rfl, hz 12 (by decide), hz 0 (by decide)]
              · rw [if_neg heq13, if_neg heq13]
      · have hw : Concrete.width (1018 / 16) (1018 % 16) = 15 := by decide
        have hz : ∀ c < 12, Payment.cell a₁ 1018 c = Payment.cell a₂ 1018 c :=
          fun c hc => hcell 1018 c (by decide) (by omega) (by rw [hw]; omega)
        by_cases h0 : i = 0
        · rw [if_pos h0, if_pos h0, hz 0 (by decide)]
        · rw [if_neg h0, if_neg h0]
          by_cases h1 : i = 1
          · rw [if_pos h1, if_pos h1, hz 11 (by decide), hz 1 (by decide), hz 0 (by decide)]
          · rw [if_neg h1, if_neg h1]
            by_cases h13 : i < 13
            · rw [if_pos h13, if_pos h13, hz 0 (by decide), hz (i - 1) (by omega)]
            · rw [if_neg h13, if_neg h13]
              by_cases heq13 : i = 13
              · rw [if_pos heq13, if_pos heq13, if_neg (by decide : (1018 : ℕ) ≠ 1017),
                    if_neg (by decide : (1018 : ℕ) ≠ 1017), hz 0 (by decide)]
              · rw [if_neg heq13, if_neg heq13]
    · rw [if_neg hocc, if_neg hocc]
      by_cases hm0 : r % 16 = 0
      · rw [if_pos hm0, if_pos hm0]
        unfold Payment.initial
        by_cases hn : Payment.node (r / 16)
        · rw [if_pos hn, if_pos hn]
          have hb : r / 16 < 57 := by unfold Payment.node at hn; omega
          have hz := hcell r i (by omega) (by omega)
            (lt_of_lt_of_le hi24 (width_early_lt13 (r / 16) (r % 16) hb (by omega)))
          by_cases hmid : 10 ≤ i ∧ i < 20
          · rw [if_pos hmid, if_pos hmid]
          · rw [if_neg hmid, if_neg hmid, hz]
        · rw [if_neg hn, if_neg hn]
          by_cases hfn : Payment.fixed s (r / 16) ∨ Payment.note s (r / 16) ∨ r / 16 = 0 ∨ r / 16 = 25
          · rw [if_pos hfn, if_pos hfn]
            have hb : r / 16 < 57 := by unfold Payment.fixed Payment.note at hfn; omega
            have hz := hcell r i (by omega) (by omega)
              (lt_of_lt_of_le hi24 (width_early_lt13 (r / 16) (r % 16) hb (by omega)))
            dsimp only; rw [hz]
          · rw [if_neg hfn, if_neg hfn]
      · rw [if_neg hm0, if_neg hm0]
  · rw [if_neg hi24, if_neg hi24]
    by_cases hi48 : i < 48
    · rw [if_pos hi48, if_pos hi48]
      by_cases hch : r / 16 < 57 ∧ r % 16 = 12 ∧ Payment.chunk s (r / 16) ≤ i - 24
      · rw [if_pos hch, if_pos hch]
        exact hcell r (i - 24) (by omega) (by omega)
          (lt_of_lt_of_le (by omega) (width_early_lt13 (r / 16) (r % 16) hch.1 (by omega)))
      · rw [if_neg hch, if_neg hch]
        by_cases hpath : 57 ≤ r / 16 ∧ r / 16 < 63 ∧ r % 4 = 1
        · rw [if_pos hpath, if_pos hpath]
          unfold Payment.path
          have hwz : Concrete.width (r / 16) (r % 16) = 16 := by
            unfold Concrete.width Concrete.middle
            rw [if_neg (by omega), if_pos hpath.2.1, if_pos (by omega)]
          have hwy : Concrete.width ((r + 1) / 16) ((r + 1) % 16) = 7 := by
            have h1 : (r + 1) / 16 = r / 16 := by omega
            have h2 : (r + 1) % 16 % 4 = 2 := by omega
            rw [h1]; unfold Concrete.width Concrete.middle
            rw [if_neg (by omega), if_pos hpath.2.1, if_neg (by omega), if_pos h2]
          have hz11 : ∀ c < 11, Payment.cell a₁ r c = Payment.cell a₂ r c :=
            fun c hc => hcell r c (by omega) (by omega) (by rw [hwz]; omega)
          have hy20 : ∀ c < 20, Payment.cell a₁ (r + 1) c = Payment.cell a₂ (r + 1) c :=
            fun c hc => hcell (r + 1) c (by omega) (by omega) (by rw [hwy]; omega)
          by_cases h0 : i - 24 = 0
          · rw [if_pos h0, if_pos h0, hz11 0 (by decide)]
          · rw [if_neg h0, if_neg h0]
            by_cases h10 : i - 24 ≤ 10
            · rw [if_pos h10, if_pos h10, hz11 0 (by decide), hy20 (i - 24 - 1) (by omega), hz11 (i - 24) (by omega)]
            · rw [if_neg h10, if_neg h10]
              by_cases h20 : i - 24 ≤ 20
              · rw [if_pos h20, if_pos h20, hz11 0 (by decide), hy20 (i - 24 - 1) (by omega), hz11 (i - 24 - 10) (by omega)]
              · rw [if_neg h20, if_neg h20]
        · rw [if_neg hpath, if_neg hpath]
    · rw [if_neg hi48, if_neg hi48]
      by_cases hi84 : i < 84
      · rw [if_pos hi84, if_pos hi84]
        by_cases hamt : r = 1008 ∨ r = 1010 ∨ r = 1012
        · rw [if_pos hamt, if_pos hamt]
          have h3 : (∀ c < 11, Payment.cell a₁ r c = Payment.cell a₂ r c) ∧
            (∀ c < 11, Payment.cell a₁ (r + 1) c = Payment.cell a₂ (r + 1) c) ∧
            (∀ c < 11, Payment.cell a₁ (r ^^^ 12) c = Payment.cell a₂ (r ^^^ 12) c) := by
            rcases hamt with rfl | rfl | rfl
            · refine ⟨fun c hc => hcell 1008 c (by decide) (by omega) (by
                  rw [show Concrete.width (1008 / 16) (1008 % 16) = 16 by decide]; omega),
                fun c hc => hcell 1009 c (by decide) (by omega) (by
                  rw [show Concrete.width (1009 / 16) (1009 % 16) = 16 by decide]; omega),
                fun c hc => by
                  rw [show (1008 : ℕ) ^^^ 12 = 1020 by decide]
                  exact hcell 1020 c (by decide) (by omega) (by
                    rw [show Concrete.width (1020 / 16) (1020 % 16) = 16 by decide]; omega)⟩
            · refine ⟨fun c hc => hcell 1010 c (by decide) (by omega) (by
                  rw [show Concrete.width (1010 / 16) (1010 % 16) = 16 by decide]; omega),
                fun c hc => hcell 1011 c (by decide) (by omega) (by
                  rw [show Concrete.width (1011 / 16) (1011 % 16) = 16 by decide]; omega),
                fun c hc => by
                  rw [show (1010 : ℕ) ^^^ 12 = 1022 by decide]
                  exact hcell 1022 c (by decide) (by omega) (by
                    rw [show Concrete.width (1022 / 16) (1022 % 16) = 16 by decide]; omega)⟩
            · refine ⟨fun c hc => hcell 1012 c (by decide) (by omega) (by
                  rw [show Concrete.width (1012 / 16) (1012 % 16) = 16 by decide]; omega),
                fun c hc => hcell 1013 c (by decide) (by omega) (by
                  rw [show Concrete.width (1013 / 16) (1013 % 16) = 16 by decide]; omega),
                fun c hc => by
                  rw [show (1012 : ℕ) ^^^ 12 = 1016 by decide]
                  exact hcell 1016 c (by decide) (by omega) (by
                    rw [show Concrete.width (1016 / 16) (1016 % 16) = 16 by decide]; omega)⟩
          have hv : ∀ j < 30,
              (if j < 10 then Payment.cell a₁ r j else if j < 20 then Payment.cell a₁ (r + 1) (j - 10) else Payment.cell a₁ (r ^^^ 12) (j - 20)) =
              (if j < 10 then Payment.cell a₂ r j else if j < 20 then Payment.cell a₂ (r + 1) (j - 10) else Payment.cell a₂ (r ^^^ 12) (j - 20)) := by
            intro j hj; split_ifs
            · exact h3.1 j (by omega)
            · exact h3.2.1 (j - 10) (by omega)
            · exact h3.2.2 (j - 20) (by omega)
          unfold Payment.amount Payment.binaryValue Payment.bits
          dsimp only
          by_cases h30 : i - 48 = 30
          · rw [if_pos h30, if_pos h30, h3.1 10 (by decide)]
            exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt))
          · rw [if_neg h30, if_neg h30]
            by_cases h31 : i - 48 = 31
            · rw [if_pos h31, if_pos h31]; exact h3.2.1 10 (by decide)
            · rw [if_neg h31, if_neg h31]
              by_cases h32 : i - 48 = 32
              · rw [if_pos h32, if_pos h32]; exact h3.2.2 10 (by decide)
              · rw [if_neg h32, if_neg h32]
                by_cases hlt : i - 48 < 30
                · rw [if_pos hlt, if_pos hlt, hv (i - 48) hlt]
                · rw [if_neg hlt, if_neg hlt]
        · rw [if_neg hamt, if_neg hamt]
          by_cases hcons : r = 1014
          · subst hcons
            rw [if_pos rfl, if_pos rfl]
            have hz19 : ∀ c < 19, Payment.cell a₁ 1014 c = Payment.cell a₂ 1014 c :=
              fun c hc => hcell 1014 c (by decide) (by omega) (by
                rw [show Concrete.width (1014 / 16) (1014 % 16) = 8 by decide]; omega)
            have hy16 : ∀ c < 16, Payment.cell a₁ 1015 c = Payment.cell a₂ 1015 c :=
              fun c hc => hcell 1015 c (by decide) (by omega) (by
                rw [show Concrete.width (1015 / 16) (1015 % 16) = 11 by decide]; omega)
            have hv : ∀ j < 30,
                (if j < 16 then Payment.cell a₁ 1014 (3 + j) else Payment.cell a₁ 1015 (j - 14)) =
                (if j < 16 then Payment.cell a₂ 1014 (3 + j) else Payment.cell a₂ 1015 (j - 14)) := by
              intro j hj; split_ifs
              · exact hz19 (3 + j) (by omega)
              · exact hy16 (j - 14) (by omega)
            unfold Payment.conservation Payment.binaryValue Payment.bits
            dsimp only
            by_cases h30 : i - 48 = 30
            · rw [if_pos h30, if_pos h30, hz19 2 (by decide)]
              exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => congrArg _ (hv j.val j.isLt))
            · rw [if_neg h30, if_neg h30]
              by_cases h33 : i - 48 = 33
              · rw [if_pos h33, if_pos h33, hz19 0 (by decide), hz19 1 (by decide), hz19 2 (by decide)]
              · rw [if_neg h33, if_neg h33]
                by_cases h34 : i - 48 = 34
                · rw [if_pos h34, if_pos h34, hy16 0 (by decide), hy16 1 (by decide)]
                · rw [if_neg h34, if_neg h34]
                  by_cases hlt : i - 48 < 30
                  · rw [if_pos hlt, if_pos hlt, hv (i - 48) hlt]
                  · rw [if_neg hlt, if_neg hlt]
          · rw [if_neg hcons, if_neg hcons]
      · rw [if_neg hi84, if_neg hi84]
        by_cases hi94 : i < 94
        · rw [dif_pos hi94, dif_pos hi94]
          unfold Payment.digests
          dsimp only
          by_cases h11 : r % 16 = 11
          · rw [if_pos h11, if_pos h11]
            have hdig (b : ℕ) (hb : b < 57) (heq : r / 16 = b) :
                Payment.cell a₁ r (i - 84) = Payment.cell a₂ r (i - 84) :=
              hcell r (i - 84) (by omega) (by omega)
                (lt_of_lt_of_le (by omega) (width_early_lt13 (r / 16) (r % 16) (by omega) (by omega)))
            have h56 : (if r / 16 = 56 then Payment.cell a₁ r (i - 84) - algebraMap M F (s.anchor ⟨i - 84, by omega⟩) else 0) =
                (if r / 16 = 56 then Payment.cell a₂ r (i - 84) - algebraMap M F (s.anchor ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : r / 16 = 56
              · rw [if_pos h, if_pos h, hdig 56 (by decide) h]
              · rw [if_neg h, if_neg h]
            have h26 : (if r / 16 = 26 then Payment.cell a₁ r (i - 84) - algebraMap M F (s.nullifier ⟨i - 84, by omega⟩) else 0) =
                (if r / 16 = 26 then Payment.cell a₂ r (i - 84) - algebraMap M F (s.nullifier ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : r / 16 = 26
              · rw [if_pos h, if_pos h, hdig 26 (by decide) h]
              · rw [if_neg h, if_neg h]
            have h28 : (if r / 16 = 28 ∧ s.transfer = true then Payment.cell a₁ r (i - 84) - algebraMap M F (s.recipient ⟨i - 84, by omega⟩) else 0) =
                (if r / 16 = 28 ∧ s.transfer = true then Payment.cell a₂ r (i - 84) - algebraMap M F (s.recipient ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : r / 16 = 28 ∧ s.transfer = true
              · rw [if_pos h, if_pos h, hdig 28 (by decide) h.1]
              · rw [if_neg h, if_neg h]
            have h31 : (if r / 16 = 31 then Payment.cell a₁ r (i - 84) - algebraMap M F (s.change ⟨i - 84, by omega⟩) else 0) =
                (if r / 16 = 31 then Payment.cell a₂ r (i - 84) - algebraMap M F (s.change ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : r / 16 = 31
              · rw [if_pos h, if_pos h, hdig 31 (by decide) h]
              · rw [if_neg h, if_neg h]
            have h53 : (if r / 16 = 53 then Payment.cell a₁ r (i - 84) - algebraMap M F (s.nextRoot ⟨i - 84, by omega⟩) else 0) =
                (if r / 16 = 53 then Payment.cell a₂ r (i - 84) - algebraMap M F (s.nextRoot ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : r / 16 = 53
              · rw [if_pos h, if_pos h, hdig 53 (by decide) h]
              · rw [if_neg h, if_neg h]
            have h33 : (if Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s then
                Payment.cell a₁ r (i - 84) - algebraMap M F (s.after (Payment.carry s) ⟨i - 84, by omega⟩) else 0) =
                (if Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s then
                Payment.cell a₂ r (i - 84) - algebraMap M F (s.after (Payment.carry s) ⟨i - 84, by omega⟩) else 0) := by
              by_cases h : Payment.carry s < 20 ∧ r / 16 = 33 + Payment.carry s
              · rw [if_pos h, if_pos h, hdig (33 + Payment.carry s) (by omega) h.2]
              · rw [if_neg h, if_neg h]
            rw [h56, h26, h28, h31, h53, h33]
          · rw [if_neg h11, if_neg h11]
            by_cases h34 : 34 ≤ r / 16 ∧ r / 16 < 54
            · rw [if_pos h34, if_pos h34]
              by_cases htb : s.appendIndex.testBit (r / 16 - 34) = true
              · rw [if_pos htb, if_pos htb]
                by_cases h12 : r % 16 = 12
                · rw [if_pos h12, if_pos h12]
                  rw [hcell r (i - 84) (by omega) (by omega)
                    (lt_of_lt_of_le (by omega) (width_early_lt13 (r / 16) (r % 16) (by omega) (by omega)))]
                · rw [if_neg h12, if_neg h12]
              · rw [if_neg htb, if_neg htb]
                by_cases h0 : r % 16 = 0
                · rw [if_pos h0, if_pos h0]
                  rw [hcell r (10 + (i - 84)) (by omega) (by omega)
                    (lt_of_lt_of_le (by omega) (width_early_lt13 (r / 16) (r % 16) (by omega) (by omega)))]
                · rw [if_neg h0, if_neg h0]
            · rw [if_neg h34, if_neg h34]
        · rw [dif_neg hi94, dif_neg hi94]
          unfold Payment.scalar
          by_cases h94 : i = 94
          · rw [if_pos h94, if_pos h94]
            by_cases h44 : r = 44
            · subst h44; rw [if_pos rfl, if_pos rfl]
              rw [hcell 44 7 (by decide) (by decide) (by
                rw [show Concrete.width (44 / 16) (44 % 16) = 3 by decide]; decide)]
            · rw [if_neg h44, if_neg h44]
          · rw [if_neg h94, if_neg h94]
            by_cases h508 : r = 508 ∨ (s.transfer = true ∧ r = 460)
            · rw [if_pos h508, if_pos h508]
              rcases h508 with rfl | ⟨_, rfl⟩
              · rw [hcell 508 7 (by decide) (by decide) (by
                  rw [show Concrete.width (508 / 16) (508 % 16) = 3 by decide]; decide)]
              · rw [hcell 460 7 (by decide) (by decide) (by
                  rw [show Concrete.width (460 / 16) (460 % 16) = 3 by decide]; decide)]
            · rw [if_neg h508, if_neg h508]
              by_cases h1010 : s.transfer = false ∧ r = 1010
              · rw [if_pos h1010, if_pos h1010, h1010.2]
                rw [hcell 1010 10 (by decide) (by decide) (by
                  rw [show Concrete.width (1010 / 16) (1010 % 16) = 16 by decide]; decide)]
              · rw [if_neg h1010, if_neg h1010]

theorem lanes_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (i : IOP.Row) (j : Fin 31) :
    Payment.lanes s a₁ i j = Payment.lanes s a₂ i j := by
  unfold Payment.lanes
  dsimp only
  have hr : (Payment.number i).val < 1024 := (Payment.number i).isLt
  by_cases hj : j.val < 7
  · rw [if_pos hj, if_pos hj]
    exact poseidon_congr a₁ a₂ hcell (Payment.number i).val hr j.val
  · rw [if_neg hj, if_neg hj]
    unfold Payment.pack
    exact Finset.sum_congr rfl fun k _ => congrArg _
      (payment_congr s a₁ a₂ hcell (Payment.number i).val hr (4 * (j.val - 7) + k.val))

theorem realTrace_lanes_indep (s : Payment.Statement) (t : IOP.Witness M)
    (x : V M 8250) (act₁ act₂ : V F 414) (i : IOP.Row) (j : Fin 31) :
    Payment.lanes s (Payment.base (realTrace t x act₁)) i j =
      Payment.lanes s (Payment.base (realTrace t 0 act₂)) i j :=
  lanes_congr s _ _ (fun r c hr hc hcon => realTrace_cell_eq t x act₁ act₂ r c hr hc hcon) i j

private def endpointConstrained (e : Payment.Endpoint) : Bool :=
  decide (e.r < 1023) &&
  (List.range e.width).all fun k =>
    decide (e.start + k < 27 ∧ e.start + k < 27 - Concrete.width (e.r / 16) (e.r % 16))

set_option maxRecDepth 4096 in
private theorem all_edges_constrained :
    Payment.edges.all (fun e => endpointConstrained e.src && endpointConstrained e.dst) = true := by
  decide

private theorem edge_constrained (i : Link) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) :
    let e := side (Payment.edge i)
    e.r < 1023 ∧ ∀ k < e.width,
      e.start + k < 27 ∧ e.start + k < 27 - Concrete.width (e.r / 16) (e.r % 16) := by
  have hall := List.all_eq_true.mp all_edges_constrained (Payment.edge i) (List.getElem_mem _)
  have he : endpointConstrained (side (Payment.edge i)) = true := by
    rcases hside with rfl | rfl
    · exact (Bool.and_eq_true_iff.mp hall).1
    · exact (Bool.and_eq_true_iff.mp hall).2
  unfold endpointConstrained at he
  obtain ⟨hr, hk⟩ := Bool.and_eq_true_iff.mp he
  refine ⟨of_decide_eq_true hr, fun k hlt => ?_⟩
  have hmem := List.all_eq_true.mp hk k (List.mem_range.mpr hlt)
  exact of_decide_eq_true hmem

private theorem pattern_congr (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (i : Link) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) :
    Payment.pattern a₁ i (side (Payment.edge i)) =
      Payment.pattern a₂ i (side (Payment.edge i)) := by
  obtain ⟨hr, hk⟩ := edge_constrained i side hside
  unfold Payment.pattern
  apply congrArg (_ + Polynomial.X * ·)
  apply Finset.sum_congr rfl
  intro k hkm
  obtain ⟨h27, hcon⟩ := hk k (Finset.mem_range.mp hkm)
  rw [hcell _ _ hr h27 hcon]

private theorem slots_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (side : Payment.Edge → Payment.Endpoint)
    (hside : side = Payment.Edge.src ∨ side = Payment.Edge.dst) (j : ℕ) (z : F × F) :
    Payment.slots s a₁ r side j z = Payment.slots s a₂ r side j z := by
  unfold Payment.slots
  dsimp only
  apply Prod.ext
  · dsimp only
    apply congrArg (z.2 - ·)
    exact Finset.sum_congr rfl fun i _ => by rw [pattern_congr a₁ a₂ hcell i side hside]
  · rfl

theorem copyLane_congr (s : Payment.Statement) (a₁ a₂ : Payment.BaseTrace)
    (hcell : ∀ r c, r < 1023 → c < 27 → c < 27 - Concrete.width (r / 16) (r % 16) →
      Payment.cell a₁ r c = Payment.cell a₂ r c)
    (r : ℕ) (z : F × F) (h : F) :
    Payment.copyLane s a₁ r z h = Payment.copyLane s a₂ r z h := by
  unfold Payment.copyLane
  rw [slots_congr s a₁ a₂ hcell r Payment.Edge.src (.inl rfl) 0 z,
      slots_congr s a₁ a₂ hcell r Payment.Edge.src (.inl rfl) 1 z,
      slots_congr s a₁ a₂ hcell r Payment.Edge.dst (.inr rfl) 0 z,
      slots_congr s a₁ a₂ hcell r Payment.Edge.dst (.inr rfl) 1 z]

theorem realTrace_copyLane_indep (s : Payment.Statement) (t : IOP.Witness M)
    (x : V M 8250) (act₁ act₂ : V F 414) (r : ℕ) (z : F × F) (h : F) :
    Payment.copyLane s (Payment.base (realTrace t x act₁)) r z h =
      Payment.copyLane s (Payment.base (realTrace t 0 act₂)) r z h :=
  copyLane_congr s _ _ (fun rr cc hr hc hcon => realTrace_cell_eq t x act₁ act₂ rr cc hr hc hcon) r z h

/-! ### 3. Pole-safe LogUp helper construction (`honestActOf`) and `ValidPayment` bridge -/

theorem ringHom_eq_algebraMap (f : M →+* F) (x : M) : f x = algebraMap M F x := by
  have hx : x = (x.val : M) := (ZMod.natCast_zmod_val x).symm
  rw [hx, map_natCast, map_natCast]

theorem base_realTrace_zero_eq_ordered (D : Geometry M F G) (tLog : IOP.Witness M) (act : V F 414) :
    Payment.base (realTrace (coeffWitness tLog) 0 act) = Payment.ordered D tLog := by
  funext c r
  unfold Payment.base realTrace Payment.ordered coeffWitness IOP.unpermute
  simp only [show (IOP.baseCol c).val < 27 from c.isLt, dite_true, map_zero, zero_add]
  have hperm : Payment.perm r = Payment.perm.symm r := by
    simp only [Payment.perm, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
    rfl
  rw [hperm]
  exact (ringHom_eq_algebraMap D.b _).symm

private def activeIdx (k : Fin 207) : Fin 1024 :=
  ⟨Concrete.column (fun j => !Concrete.inactive j) k.val,
    (Concrete.column_spec (fun j => !Concrete.inactive j) k.val).1⟩

private theorem activeIdx_active (k : Fin 207) :
    Concrete.inactive (activeIdx k).val = false := by
  have lt : k.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k.isLt.trans_eq Concrete.activeSize.symm
  have hmem := List.getElem_mem (l := (List.range 1024).filter (fun j => !Concrete.inactive j)) lt
  have hfl := (List.mem_filter.mp hmem).2
  have heq : (activeIdx k).val =
      ((List.range 1024).filter (fun j => !Concrete.inactive j))[k.val]'lt := by
    unfold activeIdx Concrete.column
    simp only [List.getElem?_eq_getElem lt, Option.getD_some]
  rw [heq]
  simpa using hfl

private theorem activeIdx_inj : Function.Injective activeIdx := by
  intro k₁ k₂ heq
  have hnodup : ((List.range 1024).filter (fun j => !Concrete.inactive j)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  have hlt1 : k₁.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k₁.isLt.trans_eq Concrete.activeSize.symm
  have hlt2 : k₂.val < ((List.range 1024).filter (fun j => !Concrete.inactive j)).length :=
    k₂.isLt.trans_eq Concrete.activeSize.symm
  have hv := congrArg Fin.val heq
  unfold activeIdx Concrete.column at hv
  simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some] at hv
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hv)

private theorem activeIdx_surj (j : Fin 1024) (hj : Concrete.inactive j.val = false) :
    ∃ k : Fin 207, activeIdx k = j := by
  obtain ⟨k, hk⟩ := Concrete.member Concrete.activeSize j.isLt (by simp [hj])
  exact ⟨k, Fin.ext hk⟩

private def activeRow (k : Fin 207) : IOP.Row := Payment.number.symm (activeIdx k)

private theorem activeRow_inj : Function.Injective activeRow :=
  fun _ _ h => activeIdx_inj (Payment.number.symm.injective h)

private def copyTerms (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (r : ℕ) : F × F × F × F :=
  let u := Payment.slots s a r Payment.Edge.src 0 z
  let v := Payment.slots s a r Payment.Edge.src 1 z
  let x := Payment.slots s a r Payment.Edge.dst 0 z
  let y := Payment.slots s a r Payment.Edge.dst 1 z
  (u.1 * v.1, x.1 * y.1, u.2 * v.1 + v.2 * u.1, x.2 * y.1 + y.2 * x.1)

private def hasPole (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F) : Prop :=
  ∃ k : Fin 207,
    let q := copyTerms s a z (Payment.readRow (activeRow k))
    q.1 * q.2.1 = 0

private def poleHelper (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F)
    (k₀ : Fin 207) (k : Fin 207) : F :=
  let baseFn := fun j : Fin 207 =>
    let q := copyTerms s a z (Payment.readRow (activeRow j))
    if q.1 * q.2.1 = 0 then (0 : F) else q.2.2.1 / q.1 - q.2.2.2 / q.2.1
  if k = k₀ then -(∑ j ∈ Finset.univ.erase k₀, baseFn j) else baseFn k

private def honestHelperOne (s : Payment.Statement) (a : Payment.BaseTrace) (z : F × F) :
    Fin 207 → F :=
  if h : hasPole s a z then
    poleHelper s a z h.choose
  else
    fun k =>
      Payment.pair s a z Payment.Edge.src (activeRow k) -
      Payment.pair s a z Payment.Edge.dst (activeRow k)

def honestActOf (s : Payment.Statement) (t : IOP.Witness M) : ActiveFn :=
  fun _ z k =>
    let a := Payment.base (realTrace t 0 0)
    if h : k.val < 207 then
      honestHelperOne s a z.1 ⟨k.val, h⟩
    else
      honestHelperOne s a z.2 ⟨k.val - 207, by omega⟩

private theorem scatter_activeCol_eq (h0 h1 : Fin 207 → F) (b : Fin 2) (r : IOP.Row) :
    scatter activeCol (fun k : Fin 414 => if h : k.val < 207 then h0 ⟨k.val, h⟩ else h1 ⟨k.val - 207, by omega⟩)
      (atCol ⟨b.val, by omega⟩ (Payment.number r)) =
    if h : Concrete.inactive (Payment.number r).val = false then
      let k := (activeIdx_surj (Payment.number r) h).choose
      if b = 0 then h0 k else h1 k
    else 0 := by
  rw [scatterAtBlock]
  by_cases hact : Concrete.inactive (Payment.number r).val = false
  · rw [dif_pos hact]
    let k0 := (activeIdx_surj (Payment.number r) hact).choose
    have hk0 : activeIdx k0 = Payment.number r := (activeIdx_surj (Payment.number r) hact).choose_spec
    let idx : Fin 414 := ⟨207 * b.val + k0.val, by omega⟩
    have hhit : activeCol idx = atCol ⟨b.val, by omega⟩ (Payment.number r) := by
      apply Fin.ext
      have hdiv : idx.val / 207 = b.val := by
        change (207 * b.val + k0.val) / 207 = b.val; omega
      have hmod : idx.val % 207 = k0.val := by
        change (207 * b.val + k0.val) % 207 = k0.val; omega
      simp only [activeCol, atCol, hdiv, hmod]
      have := congrArg Fin.val hk0
      simp only [activeIdx] at this
      omega
    rw [Finset.sum_eq_single idx]
    · rw [if_pos hhit]
      by_cases hb0 : b = 0
      · subst hb0
        have hlt : idx.val < 207 := by change 207 * 0 + k0.val < 207; omega
        rw [dif_pos hlt, if_pos rfl]
        exact congrArg h0 (Fin.ext (by change 207 * 0 + k0.val = k0.val; omega))
      · have hb1 : b = 1 := Fin.ext (by have := b.isLt; have : b.val ≠ 0 := fun h => hb0 (Fin.ext h); omega)
        subst hb1
        have hge : ¬ idx.val < 207 := by change ¬ (207 * 1 + k0.val < 207); omega
        rw [dif_neg hge, if_neg hb0]
        exact congrArg h1 (Fin.ext (by change 207 * 1 + k0.val - 207 = k0.val; omega))
    · intro k _ hne
      rw [if_neg]
      intro heq
      apply hne
      have hv := congrArg Fin.val heq
      have hlt := (Concrete.column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
      simp only [activeCol, atCol] at hv
      have hdiv : k.val / 207 = b.val := by omega
      have hcol : activeIdx ⟨k.val % 207, Nat.mod_lt _ (by decide)⟩ = activeIdx k0 := by
        rw [hk0]; apply Fin.ext; simp only [activeIdx]; omega
      have hmod : k.val % 207 = k0.val := congrArg Fin.val (activeIdx_inj hcol)
      exact Fin.ext (by simp only [idx]; omega)
    · simp
  · rw [dif_neg hact]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro heq
    have hv := congrArg Fin.val heq
    have hlt := (Concrete.column_spec (fun m => !Concrete.inactive m) (k.val % 207)).1
    simp only [activeCol, atCol] at hv
    have hact_k := activeIdx_active ⟨k.val % 207, Nat.mod_lt _ (by decide)⟩
    simp only [activeIdx] at hact_k
    have hnr : (Payment.number r).val = Concrete.column (fun m => !Concrete.inactive m) (k.val % 207) := by omega
    rw [hnr] at hact
    exact hact hact_k

private theorem no_pole_implies_guard_ne_zero (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (hnp : ¬ hasPole s a z) :
    ((Payment.links s a).guard z.1).eval z.2 ≠ 0 := by
  intro hz
  apply hnp
  unfold Links.guard at hz
  rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod] at hz
  rcases mul_eq_zero.mp hz with hz2 | hprod
  · -- `z.2 = 0`: active logical row `11` has no incoming `dst` edge at slot `0`.
    have hrow11_act : Concrete.inactive (Payment.swapDigits ⟨11, by decide⟩).val = false := by decide
    obtain ⟨k, hk⟩ := activeIdx_surj (Payment.swapDigits ⟨11, by decide⟩) hrow11_act
    refine ⟨k, ?_⟩
    have hrr : Payment.readRow (activeRow k) = 11 := by
      unfold Payment.readRow activeRow
      rw [hk, Payment.perm]
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
      change (Payment.swapDigits (Payment.swapDigits ⟨11, by decide⟩)).val = 11
      rw [Payment.involution]
    have hempty : (Finset.univ.filter fun i : Link =>
        (Payment.Edge.dst (Payment.edge i)).r = 11 ∧ (Payment.Edge.dst (Payment.edge i)).slot = 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      have hall : Payment.edges.all (fun e => decide (e.dst.r ≠ 11)) = true := by decide
      intro i _ h
      have hi := List.all_eq_true.mp hall (Payment.edge i) (List.getElem_mem _)
      exact of_decide_eq_true hi h.1
    dsimp only [copyTerms]
    rw [hrr]
    have hx1 : (Payment.slots s a 11 Payment.Edge.dst 0 z).1 = 0 := by
      unfold Payment.slots
      dsimp only
      rw [hempty, Finset.sum_empty, sub_zero, hz2]
    rw [hx1, zero_mul, mul_zero]
  · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
    unfold Links.factor at hi
    rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C] at hi
    have hhit : ∀ (side : Payment.Edge → Payment.Endpoint)
        (hside : Payment.Side side),
        z.2 - (Payment.pattern a i (side (Payment.edge i))).eval z.1 = 0 →
        hasPole s a z := by
      intro side hside hzero
      obtain ⟨hlt, hslot, hact⟩ := Payment.usedSide hside i
      let rFin : Fin 1024 := ⟨(side (Payment.edge i)).r, hlt⟩
      have hact' : Concrete.inactive (Payment.swapDigits rFin).val = false := by
        change Concrete.inactive (Concrete.row rFin.val) = false
        exact hact
      obtain ⟨k, hk⟩ := activeIdx_surj (Payment.swapDigits rFin) hact'
      refine ⟨k, ?_⟩
      have hrr : Payment.readRow (activeRow k) = (side (Payment.edge i)).r := by
        unfold Payment.readRow activeRow
        rw [hk, Payment.perm]
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply]
        change (Payment.swapDigits (Payment.swapDigits rFin)).val = _
        rw [Payment.involution]
      have hkeys : (Finset.univ.filter fun l : Link =>
          (side (Payment.edge l)).r = (side (Payment.edge i)).r ∧
          (side (Payment.edge l)).slot = (side (Payment.edge i)).slot) = {i} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, fun l hl => ?_⟩
        obtain ⟨hrl, hsl⟩ := (Finset.mem_filter.mp hl).2
        exact Payment.unique hside hrl hsl
      have hslot0 : (Payment.slots s a (side (Payment.edge i)).r side (side (Payment.edge i)).slot z).1 = 0 := by
        unfold Payment.slots
        dsimp only
        rw [hkeys, Finset.sum_singleton]
        exact hzero
      have hslot01 : (side (Payment.edge i)).slot = 0 ∨ (side (Payment.edge i)).slot = 1 := by omega
      dsimp only [copyTerms]
      rw [hrr]
      rcases hside with rfl | rfl <;> rcases hslot01 with hs | hs
      · rw [hs] at hslot0; rw [hslot0, zero_mul, zero_mul]
      · rw [hs] at hslot0; rw [hslot0, mul_zero, zero_mul]
      · rw [hs] at hslot0; rw [hslot0, zero_mul, mul_zero]
      · rw [hs] at hslot0; rw [hslot0, mul_zero, mul_zero]
    rcases mul_eq_zero.mp hi with hsrc | hdst
    · exact hhit Payment.Edge.src (.inl rfl) hsrc
    · exact hhit Payment.Edge.dst (.inr rfl) hdst

private theorem honestHelperOne_copyLane (s : Payment.Statement) (a : Payment.BaseTrace)
    (z : F × F) (k : Fin 207) :
    Payment.copyLane s a (Payment.readRow (activeRow k)) z (honestHelperOne s a z k) = 0 := by
  unfold honestHelperOne
  split_ifs with hp
  · unfold poleHelper Payment.copyLane
    dsimp only
    change let q := copyTerms s a z (Payment.readRow (activeRow k))
      q.1 * q.2.1 * (q.1 * ((if k = hp.choose then _ else _) * q.2.1 + q.2.2.2) - q.2.1 * q.2.2.1) = 0
    dsimp only
    by_cases hzero : (copyTerms s a z (Payment.readRow (activeRow k))).1 *
        (copyTerms s a z (Payment.readRow (activeRow k))).2.1 = 0
    · rw [hzero, zero_mul]
    · have hne : k ≠ hp.choose := by
        intro heq; subst heq; exact hzero hp.choose_spec
      rw [if_neg hne, if_neg hzero]
      have h1 : (copyTerms s a z (Payment.readRow (activeRow k))).1 ≠ 0 :=
        (mul_ne_zero_iff.mp hzero).1
      have h2 : (copyTerms s a z (Payment.readRow (activeRow k))).2.1 ≠ 0 :=
        (mul_ne_zero_iff.mp hzero).2
      field_simp [h1, h2]
      ring
  · have hguard := no_pole_implies_guard_ne_zero s a z hp
    have hu := Payment.slotLaw s a z hguard (.inl rfl) (Payment.readRow (activeRow k)) 0
    have hv := Payment.slotLaw s a z hguard (.inl rfl) (Payment.readRow (activeRow k)) 1
    have hx := Payment.slotLaw s a z hguard (.inr rfl) (Payment.readRow (activeRow k)) 0
    have hy := Payment.slotLaw s a z hguard (.inr rfl) (Payment.readRow (activeRow k)) 1
    unfold Payment.copyLane Payment.pair
    dsimp only
    rw [hu.2, hv.2, hx.2, hy.2]
    ring

private theorem honestHelperOne_sum (s : Payment.Statement) (a : Payment.BaseTrace)
    (hdiff : ∀ i : Link, Payment.difference s a i = 0) (z : F × F) :
    ∑ k : Fin 207, honestHelperOne s a z k = 0 := by
  unfold honestHelperOne
  split_ifs with hp
  · unfold poleHelper
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hp.choose), if_pos rfl]
    have herase : ∑ j ∈ Finset.univ.erase hp.choose,
        (if j = hp.choose then -(∑ l ∈ Finset.univ.erase hp.choose,
            if (copyTerms s a z (Payment.readRow (activeRow l))).1 *
               (copyTerms s a z (Payment.readRow (activeRow l))).2.1 = 0 then (0 : F)
            else (copyTerms s a z (Payment.readRow (activeRow l))).2.2.1 /
                 (copyTerms s a z (Payment.readRow (activeRow l))).1 -
                 (copyTerms s a z (Payment.readRow (activeRow l))).2.2.2 /
                 (copyTerms s a z (Payment.readRow (activeRow l))).2.1)
         else
            if (copyTerms s a z (Payment.readRow (activeRow j))).1 *
               (copyTerms s a z (Payment.readRow (activeRow j))).2.1 = 0 then (0 : F)
            else (copyTerms s a z (Payment.readRow (activeRow j))).2.2.1 /
                 (copyTerms s a z (Payment.readRow (activeRow j))).1 -
                 (copyTerms s a z (Payment.readRow (activeRow j))).2.2.2 /
                 (copyTerms s a z (Payment.readRow (activeRow j))).2.1) =
        ∑ j ∈ Finset.univ.erase hp.choose,
          (if (copyTerms s a z (Payment.readRow (activeRow j))).1 *
              (copyTerms s a z (Payment.readRow (activeRow j))).2.1 = 0 then (0 : F)
           else (copyTerms s a z (Payment.readRow (activeRow j))).2.2.1 /
                (copyTerms s a z (Payment.readRow (activeRow j))).1 -
                (copyTerms s a z (Payment.readRow (activeRow j))).2.2.2 /
                (copyTerms s a z (Payment.readRow (activeRow j))).2.1) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact if_neg (Finset.ne_of_mem_erase hj)
    rw [herase, neg_add_cancel]
  · have hcut : (∑ k : Fin 207,
        (Payment.pair s a z Payment.Edge.src (activeRow k) -
         Payment.pair s a z Payment.Edge.dst (activeRow k))) =
      ∑ r : IOP.Row, Payment.cut (fun i =>
        Payment.pair s a z Payment.Edge.src i - Payment.pair s a z Payment.Edge.dst i) r := by
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image activeRow) (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => activeRow_inj heq)]
        apply Finset.sum_congr rfl
        intro k _
        unfold Payment.cut activeRow
        simp only [Equiv.apply_symm_apply, activeIdx_active, Bool.false_eq_true, ↓reduceIte]
      · intro r _ hr
        unfold Payment.cut
        by_cases hact : Concrete.inactive (Payment.number r).val = false
        · obtain ⟨k, hk⟩ := activeIdx_surj (Payment.number r) hact
          exfalso; apply hr
          refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
          unfold activeRow; rw [hk, Equiv.symm_apply_apply]
        · have ht : Concrete.inactive (Payment.number r).val = true := by
            cases h : Concrete.inactive (Payment.number r).val
            · exact absurd h hact
            · rfl
          rw [if_pos ht]
    rw [hcut]
    have hsplit : ∀ r : IOP.Row,
        Payment.cut (fun i => Payment.pair s a z Payment.Edge.src i - Payment.pair s a z Payment.Edge.dst i) r =
        Payment.cut (Payment.pair s a z Payment.Edge.src) r -
        Payment.cut (Payment.pair s a z Payment.Edge.dst) r := by
      intro r; unfold Payment.cut; split_ifs <;> simp
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Payment.sumPair s a z (.inl rfl), Payment.sumPair s a z (.inr rfl),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    unfold Payment.term
    by_cases hen : Payment.enabled s i = true
    · rw [if_pos hen, if_pos hen]
      have hdi := hdiff i
      unfold Payment.difference Payment.links at hdi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hen, ↓reduceIte] at hdi
      rw [sub_eq_zero.mp hdi, sub_self]
    · rw [if_neg hen, if_neg hen, sub_self]

/-- Master bridge theorem: under the fixed `Concrete.col`, every logical-row-order
valid payment trace `v : ValidTrace (Payment.relation a.statement D)` produces a
coefficient-order trace `coeffWitness v.1` satisfying `ValidPayment` universally over
all free-mask vectors `x : V M 8250` and all copy challenges `z : IOP.Challenges F`. -/
theorem validPayment_of_valid (a : V2.ZK.Campaign.Seeded.Online.Input) (D : Geometry M F G)
    (v : ValidTrace (Payment.relation a.statement D)) :
    ValidPayment a (coeffWitness v.1) (honestActOf a.statement (coeffWitness v.1)) := by
  intro x z
  let tC := coeffWitness v.1
  let act := honestActOf a.statement tC x z
  have hbase0 : Payment.base (realTrace tC 0 0) = Payment.ordered D v.1 :=
    base_realTrace_zero_eq_ordered D v.1 0
  have hdiff : ∀ i : Link, Payment.difference a.statement (Payment.base (realTrace tC 0 0)) i = 0 := by
    rw [hbase0]; exact v.2.2
  have hrt27 (r : IOP.Row) : realTrace tC x act 27 r = scatter activeCol act (atCol 0 (Payment.number r)) := by
    unfold realTrace
    rw [dif_neg (by decide : ¬(27 : IOP.Col).val < 27), if_pos (show (27 : IOP.Col).val = 27 from rfl)]
  have hrt28 (r : IOP.Row) : realTrace tC x act 28 r = scatter activeCol act (atCol 1 (Payment.number r)) := by
    unfold realTrace
    rw [dif_neg (by decide : ¬(28 : IOP.Col).val < 27),
      if_neg (by decide : (28 : IOP.Col).val ≠ 27), if_pos (show (28 : IOP.Col).val = 28 from rfl)]
  constructor
  · intro r j
    unfold Payment.rows
    by_cases hj31 : j.val < 31
    · rw [dif_pos hj31, realTrace_lanes_indep a.statement tC x act 0, hbase0]
      exact v.2.1 (Payment.perm.symm r) ⟨j.val, hj31⟩
    · rw [dif_neg hj31]
      by_cases hin : Concrete.inactive (Payment.number r).val = true
      · rw [if_pos hin]
      · have hact : Concrete.inactive (Payment.number r).val = false := Bool.eq_false_iff.mpr hin
        rw [if_neg hin]
        obtain ⟨k, hk⟩ := activeIdx_surj (Payment.number r) hact
        have hr_eq : r = activeRow k := by
          unfold activeRow; rw [hk, Equiv.symm_apply_apply]
        have hk_choose : (activeIdx_surj (Payment.number r) hact).choose = k :=
          activeIdx_inj ((activeIdx_surj (Payment.number r) hact).choose_spec.trans hk.symm)
        by_cases hj31e : j.val = 31
        · rw [if_pos hj31e, realTrace_copyLane_indep a.statement tC x act 0]
          have ht27 : realTrace tC x act 27 r =
              honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k := by
            rw [hrt27 r]
            have hsc := scatter_activeCol_eq
              (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
              (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 0 r
            simp only [dif_pos hact, hk_choose, if_true] at hsc
            exact hsc
          rw [ht27, hr_eq]
          exact honestHelperOne_copyLane a.statement (Payment.base (realTrace tC 0 0)) z.1 k
        · rw [if_neg hj31e, realTrace_copyLane_indep a.statement tC x act 0]
          have ht28 : realTrace tC x act 28 r =
              honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k := by
            rw [hrt28 r]
            have hsc := scatter_activeCol_eq
              (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
              (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 1 r
            simp only [dif_pos hact, hk_choose, show (1 : Fin 2) ≠ 0 by decide, if_false] at hsc
            exact hsc
          rw [ht28, hr_eq]
          exact honestHelperOne_copyLane a.statement (Payment.base (realTrace tC 0 0)) z.2 k
  · intro j
    unfold Payment.sums
    have hval (r : IOP.Row) :
        realTrace tC x act (if j.val < 2 then 27 else 28) r =
        if h : Concrete.inactive (Payment.number r).val = false then
          let k := (activeIdx_surj (Payment.number r) h).choose
          if j.val < 2 then
            honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k
          else
            honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k
        else 0 := by
      by_cases hj2 : j.val < 2
      · rw [if_pos hj2, hrt27 r]
        have hsc := scatter_activeCol_eq
          (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
          (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 0 r
        simp only [hj2, if_true] at hsc ⊢
        exact hsc
      · rw [if_neg hj2, hrt28 r]
        have hsc := scatter_activeCol_eq
          (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1)
          (honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2) 1 r
        simp only [hj2, show (1 : Fin 2) ≠ 0 by decide, if_false] at hsc ⊢
        exact hsc
    by_cases hmod : j.val % 2 = 0
    · have hsum : (∑ r : IOP.Row,
          if j.val % 2 = 0 ∨ Concrete.inactive (Payment.number r).val = true then
            realTrace tC x act (if j.val < 2 then 27 else 28) r
          else 0) =
        ∑ k : Fin 207,
          (if j.val < 2 then
            honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.1 k
           else
            honestHelperOne a.statement (Payment.base (realTrace tC 0 0)) z.2 k) := by
        rw [← Finset.sum_subset (s₁ := Finset.univ.image activeRow) (Finset.subset_univ _)]
        · rw [Finset.sum_image (fun k₁ _ k₂ _ heq => activeRow_inj heq)]
          apply Finset.sum_congr rfl
          intro k _
          rw [if_pos (.inl hmod), hval]
          have ha : Concrete.inactive (Payment.number (activeRow k)).val = false := by
            unfold activeRow; simp only [Equiv.apply_symm_apply]; exact activeIdx_active k
          rw [dif_pos ha]
          have hch : (activeIdx_surj (Payment.number (activeRow k)) ha).choose = k :=
            activeIdx_inj ((activeIdx_surj (Payment.number (activeRow k)) ha).choose_spec.trans (by
              unfold activeRow; simp))
          rw [hch]
        · intro r _ hr
          rw [if_pos (.inl hmod), hval]
          by_cases hact : Concrete.inactive (Payment.number r).val = false
          · exfalso; apply hr
            obtain ⟨k, hk⟩ := activeIdx_surj (Payment.number r) hact
            refine Finset.mem_image.mpr ⟨k, Finset.mem_univ _, ?_⟩
            unfold activeRow; rw [hk, Equiv.symm_apply_apply]
          · rw [dif_neg hact]
      rw [hsum]
      split_ifs
      · exact honestHelperOne_sum a.statement _ hdiff z.1
      · exact honestHelperOne_sum a.statement _ hdiff z.2
    · apply Finset.sum_eq_zero
      intro r _
      by_cases hc : j.val % 2 = 0 ∨ Concrete.inactive (Payment.number r).val = true
      · rw [if_pos hc]
        have hin : Concrete.inactive (Payment.number r).val = true := hc.resolve_left hmod
        rw [hval, dif_neg (by simp [hin])]
      · rw [if_neg hc]

#print axioms freeMap_eq_zero_of_constrained
#print axioms realTrace_lanes_indep
#print axioms realTrace_copyLane_indep
#print axioms validPayment_of_valid
end V2.ZK.P15
