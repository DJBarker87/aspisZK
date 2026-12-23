import ArithBalanced
import HonestSum6
import RankGuardsRefine
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Concrete V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_core.field.quintic f5w24_prover aspis_statement.pool_v1.f5w24_trace
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => Cost2.v2EquivF_comp

attribute [local irreducible] Concrete.column drawAt

theorem maskSlot_eq_maskIndex (i j : ℕ) (hi : i < 10) :
    maskSlot i j = Concrete.maskIndex i j := by
  unfold maskSlot Concrete.maskIndex
  split_ifs <;> omega

theorem maskSlot_ne_zero (i j : ℕ) (hi : i < 10) : maskSlot i j ≠ 0 := by
  unfold maskSlot; split_ifs <;> omega

/-- Every logical row `j` in block `b : Fin 3` has `logical ⟨1024 * b + j, _⟩ = ⟨1024 * b + swapDigits j, _⟩`. -/
private theorem logical_block (b : Fin 3) (j : Fin 1024) :
    logical ⟨1024 * b.val + j.val, by omega⟩ =
      ⟨1024 * b.val + (Payment.swapDigits j).val, by omega⟩ := by
  apply Fin.ext
  unfold logical
  have hdiv : (1024 * b.val + j.val) / 1024 = b.val := by omega
  have hmod : (1024 * b.val + j.val) % 1024 = j.val := by omega
  dsimp only
  rw [hdiv]
  congr 1
  have hfin : (⟨(1024 * b.val + j.val) % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = j :=
    Fin.ext hmod
  rw [hfin]

private theorem swapDigits_eq_row (j : Fin 1024) :
    (Payment.swapDigits j).val = Concrete.row j.val := rfl

private theorem inactive_iff_mask' (j : Fin 1024) :
    Concrete.inactive j.val = !isActiveMask24 (Payment.swapDigits j).val := by
  rw [swapDigits_eq_row, V2.ProverRefine4.isActiveMask24_eq_not_inactive j.val j.isLt, Bool.not_not]

private theorem selected_imp_maskCol (j : Fin 1024) (hsel : Concrete.selected j.val = true) :
    ∃ k : Fin 280, (maskCol k).val = 2048 + j.val := by
  have hj : (((64 ≤ j.val ∧ j.val < 320) ∨ 960 ≤ j.val) ∧ j.val % 16 < 14) := by
    simpa [Concrete.selected] using hsel
  have hj_lt := j.isLt
  let i : ℕ := if j.val < 320 then (j.val - 64) / 32 else 8 + (j.val - 960) / 32
  let r : ℕ := if j.val < 320 then (j.val - 64) % 32 else (j.val - 960) % 32
  let h : ℕ := if r < 14 then r else r - 2
  have hi_lt : i < 10 := by dsimp [i]; split_ifs <;> omega
  have hr_range : r < 14 ∨ (16 ≤ r ∧ r < 30) := by dsimp [r]; split_ifs <;> omega
  have hh_lt : h < 28 := by dsimp [h]; split_ifs <;> omega
  have hmi : Concrete.maskIndex i h = j.val := by
    unfold Concrete.maskIndex
    dsimp [i, h, r]
    split_ifs <;> omega
  let k : Fin 280 := if hh0 : h = 0 then ⟨270 + i, by omega⟩ else ⟨27 * i + (h - 1), by omega⟩
  refine ⟨k, ?_⟩
  change 2048 + Concrete.maskIndex _ _ = 2048 + j.val
  congr 1
  by_cases hh0 : h = 0
  · simp only [k, dite_eq_left hh0]
    have h1 : ¬ (270 + i < 270) := by omega
    have h2 : 270 + i - 270 = i := by omega
    simp only [h1, ite_false, h2, ← hh0]
    exact hmi
  · simp only [k, dite_eq_right hh0]
    have h1 : 27 * i + (h - 1) < 270 := by omega
    have h2 : (27 * i + (h - 1)) / 27 = i := by omega
    have h3 : (27 * i + (h - 1)) % 27 + 1 = h := by omega
    simp only [h1, ite_true, h2, h3]
    exact hmi

private theorem swap_zero' : Payment.swapDigits (0 : Fin 1024) = 0 := by decide
private theorem swap_1023' : Payment.swapDigits (1023 : Fin 1024) = 1023 := by decide

/-- Helper: raw value of `Ydraw e₀ (layout raw)` at a spare/mask coordinate
equals `drawAt` at its bit-reversed physical site. -/
private theorem raw_spare_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (k : Fin 2366) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    (PrivateDraws.take (Ydraw e₀ (layout raw))).1 k =
      (drawAt H p s i (logical (spareCol k))).get (allRows H p s i ok _) := by
  intro raw
  have hs := spare H p s i ok k
  exact Option.some.inj (hs.symm.trans (Option.some_get (allRows H p s i ok _)).symm)

private theorem raw_mask_eq (H : MultiRho3.Hash) (p : Forest.Derivation.Public)
    (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (k : Fin 280) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    (PrivateDraws.take (Ydraw e₀ (layout raw))).2 k =
      (drawAt H p s i (logical (maskCol k))).get (allRows H p s i ok _) := by
  intro raw
  have hs := selectedValue H p s i ok k
  exact Option.some.inj (hs.symm.trans (Option.some_get (allRows H p s i ok _)).symm)

/-- Under `R3.FieldOrder.layout`, the balanced `D` coefficients produced by
`derive_balanced_d` + `Variant.coefficients S2` satisfy the exact `maskEval`
equality required by `HonestSum6.SumAt.of_valid_trace` for EVERY `q : Fin 10 → F`. -/
theorem d_coeffs_maskEval_eq_fullTrace
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (d_rows d_coeffs : Array Quintic 1024#usize)
    (hd_exact : ∀ r : Fin 1024,
      absF (d_rows.val[r.val]'(by rw [d_rows.property]; exact r.isLt)) =
        if r.val = 0 then
          (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRows H p s i ok _) -
            ∑ t ∈ Finset.univ.filter (fun t : Fin 1024 => !isActiveMask24 t.val),
              (drawAt H p s i ⟨2048 + t.val, by omega⟩).get (allRows H p s i ok _)
        else (drawAt H p s i ⟨2048 + r.val, by omega⟩).get (allRows H p s i ok _))
    (hd_coeff : ∀ j : Fin 1024,
      d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt) =
        d_rows.val[(Payment.swapDigits j).val]'(by rw [d_rows.property]; exact (Payment.swapDigits j).isLt))
    (pts : Points) (fix : V2.ZK3.Honest.Trial.Fixed) (q : Payment.Point) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let u := Concrete.corrected pts (PrivateDraws.take (Ydraw e₀ (layout raw)))
    maskEval (fun j => absF (d_coeffs.val[j.val]'(by rw [d_coeffs.property]; exact j.isLt))) q =
      Payment.openedAt (fullTrace pts fix u) q 3 29 := by
  intro raw u
  rw [fullTrace_openedAt_mask]
  -- Constant term `j = 0` corresponds to `u.val.2 ⟨270 + r, _⟩`, degree `k + 1` to `u.val.2 ⟨27 * r + k, _⟩`.
  have hslot_val : ∀ (a : Fin 10) (b : Fin 28),
      let k : Fin 280 := if h : b.val = 0 then ⟨270 + a.val, by omega⟩ else ⟨27 * a.val + (b.val - 1), by omega⟩
      absF (d_coeffs.val[maskSlot a.val b.val]'(by rw [d_coeffs.property]; exact maskSlot_lt a.val b.val a.isLt b.isLt)) =
        u.val.2 k := by
    intro a b k
    have hu2 : u.val.2 k = (PrivateDraws.take (Ydraw e₀ (layout raw))).2 k := by
      simp only [u, Concrete.selectedUnchanged]
    rw [hu2, raw_mask_eq H p s i ok k]
    let j : Fin 1024 := ⟨maskSlot a.val b.val, maskSlot_lt a.val b.val a.isLt b.isLt⟩
    have hj_ne0 : (Payment.swapDigits j).val ≠ 0 := by
      intro hz
      have h0 : Payment.swapDigits j = 0 := Fin.ext hz
      have hinv := congrArg Payment.swapDigits h0
      rw [Payment.involution, swap_zero'] at hinv
      exact maskSlot_ne_zero a.val b.val a.isLt (congrArg Fin.val hinv)
    have hcoeff := hd_coeff j
    have hrow := hd_exact (Payment.swapDigits j)
    rw [ite_eq_right hj_ne0] at hrow
    have hmcol : maskCol k = ⟨2048 + j.val, by omega⟩ := by
      apply Fin.ext
      change 2048 + Concrete.maskIndex _ _ = 2048 + maskSlot a.val b.val
      congr 1
      rw [maskSlot_eq_maskIndex a.val b.val a.isLt]
      by_cases hb0 : b.val = 0
      · simp only [k, dite_eq_left hb0]
        have h1 : ¬ (270 + a.val < 270) := by omega
        have h2 : 270 + a.val - 270 = a.val := by omega
        simp only [h1, ite_false, h2, hb0]
      · simp only [k, dite_eq_right hb0]
        have h1 : 27 * a.val + (b.val - 1) < 270 := by omega
        have h2 : (27 * a.val + (b.val - 1)) / 27 = a.val := by omega
        have h3 : (27 * a.val + (b.val - 1)) % 27 + 1 = b.val := by omega
        simp only [h1, ite_true, h2, h3]
    have hlog : logical (maskCol k) = ⟨2048 + (Payment.swapDigits j).val, by omega⟩ := by
      rw [hmcol]
      exact logical_block 2 j
    change absF (d_coeffs.val[j.val]'_) = _
    rw [hcoeff, hrow]
    simp only [hlog]
  unfold maskEval Payment.maskFunction
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Payment.mono, Payment.roundAt]
  conv_lhs =>
    arg 2; ext r
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one]
  rw [Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro r _
    have h0 := hslot_val r 0
    simp only [Fin.val_zero] at h0
    exact h0
  · rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => (⟨27 * p.1.val + p.2.val, by omega⟩ : Fin 270)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 _ p2 _ heq
      have h := congrArg Fin.val heq
      dsimp only at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro m _
      refine ⟨(⟨m.val / 27, by omega⟩, ⟨m.val % 27, by omega⟩), Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro p _
      have hk := hslot_val p.1 p.2.succ
      simp only [Fin.val_succ, dite_eq_right (Nat.succ_ne_zero p.2.val), Nat.add_sub_cancel] at hk
      simp only [Fin.val_succ]
      rw [hk]
      have hq : q p.1 = q ⟨(27 * p.1.val + p.2.val) / 27, by omega⟩ :=
        congrArg q (Fin.ext (by dsimp only; omega))
      have he : p.2.val + 1 = (27 * p.1.val + p.2.val) % 27 + 1 := by omega
      rw [hq, he]

/-- On block `b : Fin 3`, the balance functional `Concrete.balance ((blocks pts).random v) b`
equals the exact Rust inactive sum over block `b` under `R3.FieldOrder.layout`,
for every `pts : Points`. -/
theorem balance_eq_rust_inactSum
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (pts : Points) (b : Fin 3) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let v := PrivateDraws.take (Ydraw e₀ (layout raw))
    Concrete.balance ((Concrete.blocks pts).random v) b =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24 r.val),
        (drawAt H p s i ⟨1024 * b.val + r.val, by omega⟩).get (allRows H p s i ok _) := by
  intro raw v
  -- Expand `Concrete.balance` on row `92 * b` of `jointMatrix`.
  have hev : Concrete.balance ((Concrete.blocks pts).random v) b =
      (∑ k : Fin 2366, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (spareCol k) * v.1 k) +
      (∑ k : Fin 280, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (maskCol k) * v.2 k) := by
    simp only [Concrete.balance, LinearMap.pi_apply, LinearMap.proj_apply, Blocks.random,
      LinearMap.coprod_apply, Concrete.blocks, Pi.add_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Concrete.restrictCols]
  rw [hev]
  -- Reindex the RHS sum via `swapDigits` so it sums over logical `j` with `Concrete.inactive j.val`.
  have hrhs : (∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24 r.val),
        (drawAt H p s i ⟨1024 * b.val + r.val, by omega⟩).get (allRows H p s i ok _)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 1024 => Concrete.inactive j.val),
        (drawAt H p s i (logical ⟨1024 * b.val + j.val, by omega⟩)).get (allRows H p s i ok _) := by
    refine Finset.sum_bij (fun r _ => Payment.swapDigits r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [inactive_iff_mask', Payment.involution]; exact hr
    · intro r1 _ r2 _ h; exact Payment.involution.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Payment.swapDigits j, ?_, Payment.involution j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← inactive_iff_mask']; exact hj
    · intro r _
      have hidx : logical ⟨1024 * b.val + (Payment.swapDigits r).val, by omega⟩ =
          ⟨1024 * b.val + r.val, by omega⟩ := by
        rw [logical_block]
        apply Fin.ext
        dsimp only
        rw [Payment.involution r]
      simp only [hidx]
  rw [hrhs]
  -- Every `jointMatrix pts (92 * b) col` is `if col / 1024 = b ∧ inactive (col % 1024) then 1 else 0`.
  have hjm (col : Fin 3072) :
      Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ col =
        if col.val / 1024 = b.val ∧ Concrete.inactive (col.val % 1024) = true then 1 else 0 := by
    simp only [Concrete.jointMatrix, show 92 * b.val < 276 by omega, ite_true,
      show 92 * b.val / 92 = b.val by omega, show 92 * b.val % 92 = 0 by omega, Concrete.W]
    by_cases h1 : col.val / 1024 = b.val
    · by_cases h2 : Concrete.inactive (col.val % 1024) = true
      · simp only [h1, h2, and_self, ite_true]
      · simp only [h1, h2, Bool.false_eq_true, and_false, ite_false, ite_true]
    · have h1' : ¬ (b.val = col.val / 1024) := fun h => h1 h.symm
      simp only [h1, h1', false_and, ite_false]
  -- Split by block `b = 0, 1` vs `b = 2`:
  -- For `b < 2`, `maskCol` is in block 2 so its sum is 0, and `spareCol` covers all 811 inactive rows of block `b`.
  -- For `b = 2`, `spareCol` covers unselected inactive rows and `maskCol` covers selected inactive rows (disjoint partition!).
  have hpartition : ∀ j : Fin 1024, Concrete.inactive j.val = true →
      (∃! k : Fin 2366, spareCol k = ⟨1024 * b.val + j.val, by omega⟩) ∨
      (∃! k : Fin 280, maskCol k = ⟨1024 * b.val + j.val, by omega⟩) := by
    intro j hj
    by_cases hb2 : b.val < 2
    · left
      obtain ⟨idx, hidx⟩ := Concrete.member Concrete.inactiveSize j.isLt hj
      have hk0 : spareCol ⟨811 * b.val + idx.val, by omega⟩ = ⟨1024 * b.val + j.val, by omega⟩ := by
        apply Fin.ext
        simp only [spareCol, dite_eq_left (show 811 * b.val + idx.val < 1622 by omega),
          show (811 * b.val + idx.val) / 811 = b.val by omega,
          show (811 * b.val + idx.val) % 811 = idx.val by omega, hidx]
      exact ⟨⟨811 * b.val + idx.val, by omega⟩, hk0, fun k hk => spare_inj (hk.trans hk0.symm)⟩
    · have hb_eq : b.val = 2 := by omega
      by_cases hsel : Concrete.selected j.val = true
      · right
        -- Selected rows in block 2 are covered uniquely by `maskCol`.
        obtain ⟨k, hk⟩ := selected_imp_maskCol j hsel
        have hk0 : maskCol k = ⟨1024 * b.val + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
        exact ⟨k, hk0, fun k' hk' => mask_inj (hk'.trans hk0.symm)⟩
      · left
        have hnot : (!Concrete.selected j.val) = true := by simp [hsel]
        obtain ⟨idx, hidx⟩ := Concrete.member Concrete.spareSize j.isLt hnot
        have hk0 : spareCol ⟨1622 + idx.val, by omega⟩ = ⟨1024 * b.val + j.val, by omega⟩ := by
          apply Fin.ext
          simp only [spareCol, dite_eq_right (show ¬ (1622 + idx.val < 1622) by omega),
            Concrete.spareIndex, Nat.add_sub_cancel_left, hidx, hb_eq]
        exact ⟨⟨1622 + idx.val, by omega⟩, hk0, fun k hk => spare_inj (hk.trans hk0.symm)⟩
  -- Rewrite the LHS sum by mapping each `spareCol k` and `maskCol k` to its row `j` in block `b`.
  let f (j : Fin 1024) : F :=
    (drawAt H p s i (logical ⟨1024 * b.val + j.val, by omega⟩)).get (allRows H p s i ok _)
  let S1 := Finset.univ.filter (fun j : Fin 1024 =>
    Concrete.inactive j.val = true ∧ ∃ k : Fin 2366, spareCol k = ⟨1024 * b.val + j.val, by omega⟩)
  let S2 := Finset.univ.filter (fun j : Fin 1024 =>
    Concrete.inactive j.val = true ∧ ∃ k : Fin 280, maskCol k = ⟨1024 * b.val + j.val, by omega⟩)
  have hsum1 : (∑ k : Fin 2366, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (spareCol k) * v.1 k) =
      ∑ j ∈ S1, f j := by
    have hfilt : (∑ k : Fin 2366, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (spareCol k) * v.1 k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 2366 =>
          (spareCol k).val / 1024 = b.val ∧ Concrete.inactive ((spareCol k).val % 1024) = true),
          Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (spareCol k) * v.1 k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [hjm (spareCol k), ite_eq_right hnot, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => ⟨(spareCol k).val % 1024, Nat.mod_lt _ (by decide)⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hk.2, k, Fin.ext (by dsimp; omega)⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have hm := congrArg Fin.val heq
      exact spare_inj (Fin.ext (by dsimp at hm; omega))
    · intro j hj
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hin, k, hk⟩ := hj
      refine ⟨k, ?_, Fin.ext (by rw [hk]; dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact ⟨by omega, by simpa [show (1024 * b.val + j.val) % 1024 = j.val by omega] using hin⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hjm (spareCol k), ite_eq_left hk, one_mul, raw_spare_eq H p s i ok k]
      let idx : Fin 3072 := ⟨1024 * b.val + (spareCol k).val % 1024, by omega⟩
      have hidx : spareCol k = idx := Fin.ext (by dsimp only [idx]; omega)
      change (drawAt H p s i (logical (spareCol k))).get _ = (drawAt H p s i (logical idx)).get _
      simp only [hidx]
  have hsum2 : (∑ k : Fin 280, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (maskCol k) * v.2 k) =
      ∑ j ∈ S2, f j := by
    have hfilt : (∑ k : Fin 280, Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (maskCol k) * v.2 k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin 280 =>
          (maskCol k).val / 1024 = b.val ∧ Concrete.inactive ((maskCol k).val % 1024) = true),
          Concrete.jointMatrix pts ⟨92 * b.val, by omega⟩ (maskCol k) * v.2 k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k _ hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [hjm (maskCol k), ite_eq_right hnot, zero_mul]
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => ⟨(maskCol k).val % 1024, Nat.mod_lt _ (by decide)⟩) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨hk.2, k, Fin.ext (by dsimp; omega)⟩
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      have hm := congrArg Fin.val heq
      exact mask_inj (Fin.ext (by dsimp at hm; omega))
    · intro j hj
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨hin, k, hk⟩ := hj
      refine ⟨k, ?_, Fin.ext (by rw [hk]; dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk]
      exact ⟨by omega, by simpa [show (1024 * b.val + j.val) % 1024 = j.val by omega] using hin⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [hjm (maskCol k), ite_eq_left hk, one_mul, raw_mask_eq H p s i ok k]
      let idx : Fin 3072 := ⟨1024 * b.val + (maskCol k).val % 1024, by omega⟩
      have hidx : maskCol k = idx := Fin.ext (by dsimp only [idx]; omega)
      change (drawAt H p s i (logical (maskCol k))).get _ = (drawAt H p s i (logical idx)).get _
      simp only [hidx]
  rw [hsum1, hsum2, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hj
      rcases hpartition j hj with ⟨k, hk, _⟩ | ⟨k, hk, _⟩
      · exact Or.inl ⟨hj, k, hk⟩
      · exact Or.inr ⟨hj, k, hk⟩
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    obtain ⟨_, k1, hk1⟩ := hj1
    obtain ⟨_, k2, hk2⟩ := hj2
    exact separate k1 k2 (hk1.trans hk2.symm)

/-- Exact coordinate formula for `(Concrete.corrected pts v).val.1` under `R3.FieldOrder.layout`:
at `spareCol k` in block `b`, logical row `j`, it equals `drawAt (logical (spareCol k))`
minus the Rust inactive sum on block `b` when `j = correctionRow b`, and unmodified otherwise. -/
theorem corrected_spare_eq
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (ok : usable e₀ (layout (fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j))))
    (pts : Points) (k : Fin 2366) :
    let raw := fun j => expansionWord H p (H (List.ofFn p.bytes)) s (i, j)
    let v := PrivateDraws.take (Ydraw e₀ (layout raw))
    let b : Fin 3 := ⟨(spareCol k).val / 1024, by have := (spareCol k).isLt; omega⟩
    let j : Fin 1024 := ⟨(spareCol k).val % 1024, Nat.mod_lt _ (by decide)⟩
    (Concrete.corrected pts v).val.1 k =
      if j.val = Concrete.correctionRow b then
        (drawAt H p s i (logical (spareCol k))).get (allRows H p s i ok _) -
          ∑ r ∈ Finset.univ.filter (fun r : Fin 1024 => !isActiveMask24 r.val),
            (drawAt H p s i ⟨1024 * b.val + r.val, by omega⟩).get (allRows H p s i ok _)
      else (drawAt H p s i (logical (spareCol k))).get (allRows H p s i ok _) := by
  intro raw v b j
  have hdef : (Concrete.corrected pts v).val.1 k =
      v.1 k - ∑ m : Fin 3, if k = Concrete.lastSlot m then Concrete.balance ((Concrete.blocks pts).random v) m else 0 := by
    change (v - Concrete.adjust (Concrete.balance ((Concrete.blocks pts).random v))).1 k = _
    simp only [Prod.fst_sub, Pi.sub_apply, Concrete.adjust, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Prod.fst_sum, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hdef, raw_spare_eq H p s i ok k]
  have hmatch : ∀ m : Fin 3,
      (k = Concrete.lastSlot m) ↔ (m = b ∧ j.val = Concrete.correctionRow b) := by
    intro m
    have hsite : (spareCol (Concrete.lastSlot m)).val = 1024 * m.val + Concrete.correctionRow m :=
      (Concrete.correctionSite m).choose_spec
    have hcr_lt : Concrete.correctionRow m < 1024 := by unfold Concrete.correctionRow; split <;> decide
    constructor
    · intro hkm
      have hv : (spareCol k).val = 1024 * m.val + Concrete.correctionRow m := by rw [hkm, hsite]
      have hmb : m = b := Fin.ext (by dsimp only [b]; omega)
      subst hmb
      exact ⟨rfl, by dsimp only [j]; omega⟩
    · rintro ⟨rfl, hj⟩
      apply spare_inj
      apply Fin.ext
      rw [hsite]
      dsimp only [b, j] at hj ⊢
      omega
  by_cases hjc : j.val = Concrete.correctionRow b
  · rw [ite_eq_left hjc, ← balance_eq_rust_inactSum H p s i ok pts b]
    congr 1
    rw [Finset.sum_eq_single b]
    · rw [ite_eq_left ((hmatch b).mpr ⟨rfl, hjc⟩)]
    · intro m _ hmb
      rw [ite_eq_right (fun h => hmb ((hmatch m).mp h).1)]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · rw [ite_eq_right hjc]
    have hzero : (∑ m : Fin 3, if k = Concrete.lastSlot m then
        Concrete.balance ((Concrete.blocks pts).random v) m else 0) = 0 := by
      apply Finset.sum_eq_zero; intro m _
      rw [ite_eq_right (fun h => hjc ((hmatch m).mp h).2)]
    rw [hzero, sub_zero]

#print axioms maskSlot_eq_maskIndex
#print axioms d_coeffs_maskEval_eq_fullTrace
#print axioms balance_eq_rust_inactSum
#print axioms corrected_spare_eq
end V2.Coupling.Fifteen.Arith
