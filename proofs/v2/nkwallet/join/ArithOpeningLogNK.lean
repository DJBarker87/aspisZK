import nkwallet.join.ArithCommitOodNK
import nkwallet.arith.ArithGatesNK
import nkwallet.arith.PointWeightsProverNK
import ArithOpeningLog

/-!
# V2-PIN-8 Opening Algebra, Dual-Weight Identities, and Permutation Rank Preservation (`ArithOpeningLogNK`)

Ports the PIN-8-specific lemmas of `docs/v2-128/arith/ArithOpeningLog.lean` onto `NKSPLIT`
(`neededNK`, `W_NK`, `L_NK`, `dualWeightNK`, `dualNK`, `jointMatrixNK`, `blocksNK`, `inactiveBoolNK`,
`freeMapNK`, `jointVecNK`, `permutePointsNK`). All PIN-independent folding, query-output, and
wire-assembly theorems are reused directly from `ArithOpeningLog`.
-/

noncomputable section
namespace V2.NKWallet.Join.ArithOpeningLogNK

open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule V2.ZK3.Concrete
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith V2.Coupling.R3.FieldOrder V2.MultiRho3
open V2Model.NK.Rank V2Model.NK.Privacy
open V2.NKWallet.Arith
open V2.NKWallet.Mask.RealArithNK V2.NKWallet.Mask.CausalNK V2.NKWallet.Mask.HeaderTransport
open V2.Coupling.NK.R3.Stop12
open V2.NKWallet.Join.Normal12NK V2.NKWallet.Join.OnlineNK V2.NKWallet.Join.ReorderNK V2.NKWallet.Join.Helper3NK
open V2.NKWallet.Join.RealArithInstanceNK V2.NKWallet.Join.ArithLogNK V2.NKWallet.Join.ArithCommitLogNK
open aspis_core.field aspis_core.field.quintic aspis_core.field.decic
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

local notation "e₀" => V2.Cost2.v2EquivF_comp

/-! ### 1. `neededNK` helpers for slots `132..244` -/

private theorem outsideDraw_ne_none_imp_nk {X Y : Type} (m : Finset Y) (g : X → Y) :
    ∀ (n : ℕ) (x : Fin n → X),
      RO.outsideDraw m g n x ≠ none → ∃ k : Fin n, g (x k) ∉ m := by
  intro n; induction n with
  | zero => intro x h; simp [RO.outsideDraw] at h
  | succ n ih =>
    intro x h; unfold RO.outsideDraw at h
    by_cases h0 : g (x 0) ∈ m
    · rw [dite_eq_left h0] at h
      obtain ⟨k, hk⟩ := ih (Fin.tail x) h
      exact ⟨k.succ, hk⟩
    · exact ⟨0, h0⟩

theorem neededNK_lt_221 (w : Coins) (l : V2.ZK3.Campaign.Seeded.Online.Log) (i : Fin 8)
    (hlive : live12 e₀ w l i)
    (hcirc : circles e₀ (challenges (replies l i)).1.1 ≠ none)
    (t : ℕ) (ht : t < 221) :
    neededNK e₀ w l i t := by
  refine ⟨hlive, ?_, fun _ => hcirc, fun h => by omega, fun h => by omega⟩
  intro j _
  unfold circles RO.triple at hcirc
  by_cases hex : ∃ y : Fin 3 ↪ { x : F // x ∉ Record.excluded },
      ∀ j' : Fin 3, RO.outsideDraw Record.excluded (RO.reduce e₀) 16 ((challenges (replies l i)).1.1 j') = some (y j')
  · obtain ⟨y, hy⟩ := hex
    have hne : RO.outsideDraw Record.excluded (RO.reduce e₀) 16 ((challenges (replies l i)).1.1 j) ≠ none := by
      rw [hy j]; exact Option.some_ne_none _
    exact outsideDraw_ne_none_imp_nk Record.excluded (RO.reduce e₀) 16 _ hne
  · rw [dite_eq_right hex] at hcirc; exact absurd rfl hcirc

theorem neededNK_lt_224 (w : Coins) (l : V2.ZK3.Campaign.Seeded.Online.Log) (i : Fin 8)
    (hlive : live12 e₀ w l i)
    (hcirc : circles e₀ (challenges (replies l i)).1.1 ≠ none)
    (hch : chooseSet (challenges (replies l i)).1.2 ≠ none)
    (t : ℕ) (ht : t < 224) :
    neededNK e₀ w l i t := by
  have h0 := neededNK_lt_221 w l i hlive hcirc 220 (by decide)
  exact ⟨hlive, fun j _ => h0.2.1 j (by omega), fun _ => hcirc, fun _ => hch, fun h => by omega⟩

/-! ### 2. `combinedWeightFNK`, `dualWeight_NK`, `dual_NK`, and `foldGVal` -/

theorem combinedWeightFNK_eq_dualWeightNK (p : V2.ZK5.Concrete.Points) (zs : Fin 3 → F × F)
    (hzs : ∀ q : Fin 3, zs q = ((1 - p.t q ^ 2) / (1 + p.t q ^ 2), 2 * p.t q / (1 + p.t q ^ 2)))
    (j : ℕ) (hj : j < 1024) :
    algebraMap F G (combinedWeightFNK p.x zs p.kappa j) = dualWeight_NK p j := by
  unfold combinedWeightFNK dualWeight_NK
  apply congrArg (algebraMap F G)
  rw [Fin.sum_univ_eq_sum_range (fun k => rawWeightFNK p.x zs k j * p.kappa ^ k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [rawWeightFNK_eq_W_NK p zs hzs k j (Finset.mem_range.mp hk) hj, mul_comm]

theorem foldGVal_dualWeightNK_eq_dualNK (p : V2.ZK5.Concrete.Points) (i : ℕ) :
    foldGVal (dualWeight_NK p) p.alpha true i = dual_NK p i := by
  unfold foldGVal dual_NK
  simp only [↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]
  have h0 : (4 - 0) % 4 = 0 := by decide
  have h1 : (4 - 1) % 4 = 3 := by decide
  have h2 : (4 - 2) % 4 = 2 := by decide
  have h3 : (4 - 3) % 4 = 1 := by decide
  rw [h0, h1, h2, h3, div_eq_mul_inv, mul_comm _ (4 : G)⁻¹]
  ring

/-! ### 2b. `roundPolyG` and `foldGVal` for `unrestrictedNK` -/

private theorem tap_index_iff_nk (s t : Fin 4) (d : Fin 7) :
    s.val + (4 - t.val) % 4 = d.val ↔ (s.val ≤ d.val ∧ d.val < s.val + 4 ∧ t.val = (s.val + 8 - d.val) % 4) := by
  fin_cases s <;> fin_cases t <;> fin_cases d <;> decide

private theorem sum_fin4_tap_nk (w : ℕ → G) (s : Fin 4) (d : ℕ) (hd : d < 7) :
    (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then w t.val else 0) / 4 =
      V2.ZK5.Concrete.Dependence.tap w s.val d := by
  unfold V2.ZK5.Concrete.Dependence.tap
  by_cases hr : s.val ≤ d ∧ d < s.val + 4
  · rw [ite_eq_left hr]
    let t0 : Fin 4 := ⟨(s.val + 8 - d) % 4, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single t0]
    · have hiff := (tap_index_iff_nk s t0 ⟨d, hd⟩).mpr ⟨hr.1, hr.2, rfl⟩
      rw [ite_eq_left hiff]
    · intro t _ hne
      rw [ite_eq_right]
      intro heq
      have ht := ((tap_index_iff_nk s t ⟨d, hd⟩).mp heq).2.2
      exact hne (Fin.ext ht)
    · intro hm; exact absurd (Finset.mem_univ t0) hm
  · rw [ite_eq_right hr]
    have h0 : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then w t.val else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [ite_eq_right]
      intro heq
      have h := (tap_index_iff_nk s t ⟨d, hd⟩).mp heq
      exact hr ⟨h.1, h.2.1⟩
    rw [h0, zero_div]

private theorem mulVecLin_read_nk (p : V2.ZK5.Concrete.Points) (q : V G 1024) (r : ℕ) :
    V2.ZK5.Concrete.Dependence.read r ((V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q) =
      ∑ j : Fin 1024, q j * V2.ZK5.Concrete.Dependence.read r (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j) := by
  have hdec : (V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q =
      ∑ j : Fin 1024, q j • Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j := by
    funext k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.col_apply, mul_comm]
  rw [hdec, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

private def eq256x4NK : Fin 256 × Fin 4 ≃ Fin 1024 :=
  (finProdFinEquiv (m := 256) (n := 4)).trans (finCongr (by decide))

private def eq64x4NK : Fin 64 × Fin 4 ≃ Fin 256 :=
  (finProdFinEquiv (m := 64) (n := 4)).trans (finCongr (by decide))

private theorem eq256x4NK_val (m : Fin 256) (s : Fin 4) : (eq256x4NK (m, s)).val = 4 * m.val + s.val := by
  simp [eq256x4NK, finProdFinEquiv]; omega

private theorem eq64x4NK_val (m : Fin 64) (s : Fin 4) : (eq64x4NK (m, s)).val = 4 * m.val + s.val := by
  simp [eq64x4NK, finProdFinEquiv]; omega

theorem roundPolyG_eq_read_C_nk (p : V2.ZK5.Concrete.Points) (q : V G 1024) (d : ℕ) (hd : d < 7) :
    roundPolyG 256 (fun j => if h : j < 1024 then q ⟨j, h⟩ else 0) (dualWeight_NK p) d =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C d)
        ((V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q) := by
  rw [mulVecLin_read_nk]
  unfold roundPolyG
  rw [← Fin.sum_univ_eq_sum_range (n := 256), Finset.mul_sum]
  have hsum : (∑ j : Fin 1024, q j * V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C d)
      (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j)) =
      ∑ m : Fin 256, ∑ s : Fin 4,
        q (eq256x4NK (m, s)) * V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.C d)
          (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) (eq256x4NK (m, s))) := by
    rw [← Equiv.sum_comp eq256x4NK, Fintype.sum_prod_type]
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let j := eq256x4NK (m, s)
  have hjv : j.val = 4 * m.val + s.val := eq256x4NK_val m s
  have hdiv : j.val / 4 = m.val := by rw [hjv]; omega
  have hmod : j.val % 4 = s.val := by rw [hjv]; omega
  have hc := V2.NKWallet.Mask.RankUpper.cEntryNK p j d hd
  change (4 : G)⁻¹ * (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then
      (if h : 4 * m.val + s.val < 1024 then q ⟨4 * m.val + s.val, h⟩ else 0) * dualWeight_NK p (4 * m.val + t.val) else 0) = _
  rw [hc, hmod]
  have hw0 : V2.NKWallet.Mask.RankUpper.w₀NK p j = fun h => dualWeight_NK p (4 * m.val + h) := by
    funext h; unfold V2.NKWallet.Mask.RankUpper.w₀NK; rw [hdiv]
  rw [hw0, ← sum_fin4_tap_nk (fun h => dualWeight_NK p (4 * m.val + h)) s d hd]
  have hqj : (if h : 4 * m.val + s.val < 1024 then q ⟨4 * m.val + s.val, h⟩ else 0) = q j := by
    rw [dite_eq_left (by omega : 4 * m.val + s.val < 1024)]
    exact congrArg q (Fin.ext hjv.symm)
  have hpull : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then
      (if h : 4 * m.val + s.val < 1024 then q ⟨4 * m.val + s.val, h⟩ else 0) * dualWeight_NK p (4 * m.val + t.val) else 0) =
      q j * ∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then dualWeight_NK p (4 * m.val + t.val) else 0 := by
    rw [hqj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [hpull, div_eq_mul_inv]
  ring

theorem roundPolyG_eq_read_E_nk (p : V2.ZK5.Concrete.Points) (q : V G 1024) (d : ℕ) (hd : d < 7) :
    roundPolyG 64 (fun i => if h : i < 256 then reduced (pts3of5 p) q ⟨i, h⟩ else 0) (dual_NK p) d =
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E d)
        ((V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q) := by
  rw [mulVecLin_read_nk]
  unfold roundPolyG
  rw [← Fin.sum_univ_eq_sum_range (n := 64), Finset.mul_sum]
  have hsplit : (∑ j : Fin 1024, q j * V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E d)
      (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j)) =
      ∑ m : Fin 64, ∑ s : Fin 4, ∑ r : Fin 4,
        q (eq256x4NK (eq64x4NK (m, s), r)) *
          V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E d)
            (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) (eq256x4NK (eq64x4NK (m, s), r))) := by
    rw [← Equiv.sum_comp eq256x4NK, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eq64x4NK, Fintype.sum_prod_type]
  rw [hsplit]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let i := eq64x4NK (m, s)
  have hiv : i.val = 4 * m.val + s.val := eq64x4NK_val m s
  have hr_eq : (∑ r : Fin 4, q (eq256x4NK (i, r)) *
      V2.ZK5.Concrete.Dependence.read (V2.ZK5.Concrete.Dependence.E d)
        (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) (eq256x4NK (i, r)))) =
      reduced (pts3of5 p) q i * V2.ZK5.Concrete.Dependence.tap (fun h => dual_NK p (4 * m.val + h)) s.val d := by
    unfold reduced
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    let j := eq256x4NK (i, r)
    have hjv : j.val = 4 * i.val + r.val := eq256x4NK_val i r
    have hjeq : finProdFinEquiv (i, r) = j := Fin.ext (by simp [finProdFinEquiv, hjv]; omega)
    have hmod : j.val % 4 = r.val := by rw [hjv]; omega
    have hdiv4 : j.val / 4 = i.val := by rw [hjv]; omega
    have hdiv16 : j.val / 16 = m.val := by rw [hjv, hiv]; omega
    have hdiv4mod : j.val / 4 % 4 = s.val := by rw [hdiv4, hiv]; omega
    have he := V2.NKWallet.Mask.RankUpper.eEntryNK p j d hd
    rw [hjeq, he, hmod, hdiv4mod]
    have hw1 : V2.NKWallet.Mask.RankUpper.w₁NK p j = fun h => dual_NK p (4 * m.val + h) := by
      funext h; unfold V2.NKWallet.Mask.RankUpper.w₁NK; rw [hdiv16]
    rw [hw1]
    change q j * (p.alpha ^ r.val * _) = p.alpha ^ r.val * q j * _
    ring
  rw [hr_eq, ← sum_fin4_tap_nk (fun h => dual_NK p (4 * m.val + h)) s d hd]
  have hri : (if h : 4 * m.val + s.val < 256 then reduced (pts3of5 p) q ⟨4 * m.val + s.val, h⟩ else 0) =
      reduced (pts3of5 p) q i := by
    rw [dite_eq_left (by omega : 4 * m.val + s.val < 256)]
    exact congrArg (reduced (pts3of5 p) q) (Fin.ext hiv.symm)
  have hpull : (∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then
      (if h : 4 * m.val + s.val < 256 then reduced (pts3of5 p) q ⟨4 * m.val + s.val, h⟩ else 0) * dual_NK p (4 * m.val + t.val) else 0) =
      reduced (pts3of5 p) q i * ∑ t : Fin 4, if s.val + (4 - t.val) % 4 = d then dual_NK p (4 * m.val + t.val) else 0 := by
    rw [hri, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [hpull, div_eq_mul_inv]
  ring

theorem foldGVal_reduced_eq_foldedMessage_nk (p : V2.ZK5.Concrete.Points) (q : V G 1024) (k : Fin 64) :
    foldGVal (fun i => if h : i < 256 then reduced (pts3of5 p) q ⟨i, h⟩ else 0) p.beta false k.val =
      Wire.foldedMessage ((V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q) k.val := by
  unfold Wire.foldedMessage
  change _ = V2.ZK5.Concrete.Dependence.read (92 + k.val) ((V2.NKWallet.Mask.RankUpper.unrestrictedNK p).mulVecLin q)
  rw [mulVecLin_read_nk]
  have hsplit : (∑ j : Fin 1024, q j * V2.ZK5.Concrete.Dependence.read (92 + k.val)
      (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j)) =
      ∑ m : Fin 64, ∑ s : Fin 4, ∑ r : Fin 4,
        q (eq256x4NK (eq64x4NK (m, s), r)) *
          V2.ZK5.Concrete.Dependence.read (92 + k.val)
            (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) (eq256x4NK (eq64x4NK (m, s), r))) := by
    rw [← Equiv.sum_comp eq256x4NK, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp eq64x4NK, Fintype.sum_prod_type]
  rw [hsplit]
  rw [Finset.sum_eq_single k]
  · unfold foldGVal
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h0 : 4 * k.val < 256 := by omega
    have h1 : 4 * k.val + 1 < 256 := by omega
    have h2 : 4 * k.val + 2 < 256 := by omega
    have h3 : 4 * k.val + 3 < 256 := by omega
    rw [dite_eq_left h0, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]
    have hterm : ∀ s : Fin 4,
        (∑ r : Fin 4, q (eq256x4NK (eq64x4NK (k, s), r)) *
          V2.ZK5.Concrete.Dependence.read (92 + k.val)
            (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) (eq256x4NK (eq64x4NK (k, s), r)))) =
        p.beta ^ s.val * reduced (pts3of5 p) q (eq64x4NK (k, s)) := by
      intro s
      unfold reduced
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      let i := eq64x4NK (k, s)
      let j := eq256x4NK (i, r)
      have hiv : i.val = 4 * k.val + s.val := eq64x4NK_val k s
      have hjv : j.val = 4 * i.val + r.val := eq256x4NK_val i r
      have hjeq : finProdFinEquiv (i, r) = j := Fin.ext (by simp [finProdFinEquiv, hjv]; omega)
      have hread : V2.ZK5.Concrete.Dependence.read (92 + k.val)
          (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j) = p.alpha ^ r.val * p.beta ^ s.val := by
        have hh := V2.NKWallet.Mask.RankUpper.highNK p j (92 + k.val) (by omega) (by omega)
        rw [hh]
        unfold L_NK
        simp only [show 92 + k.val - 92 = k.val by omega, k.isLt, ↓reduceIte,
          show j.val / 16 = k.val by rw [hjv, hiv]; omega,
          show j.val % 4 = r.val by rw [hjv]; omega,
          show j.val / 4 % 4 = s.val by rw [hjv, hiv]; omega]
      rw [hjeq, hread]
      change q j * (p.alpha ^ r.val * p.beta ^ s.val) = p.beta ^ s.val * (p.alpha ^ r.val * q j)
      ring
    simp only [hterm, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    have e0 : eq64x4NK (k, (0 : Fin 4)) = ⟨4 * k.val, h0⟩ := Fin.ext (by dsimp; rw [eq64x4NK_val]; omega)
    have e1 : eq64x4NK (k, (1 : Fin 4)) = ⟨4 * k.val + 1, h1⟩ := Fin.ext (by dsimp; rw [eq64x4NK_val]; omega)
    have e2 : eq64x4NK (k, (2 : Fin 4)) = ⟨4 * k.val + 2, h2⟩ := Fin.ext (by dsimp; rw [eq64x4NK_val]; omega)
    have e3 : eq64x4NK (k, (3 : Fin 4)) = ⟨4 * k.val + 3, h3⟩ := Fin.ext (by dsimp; rw [eq64x4NK_val]; omega)
    rw [e0, e1, e2, e3]; ring
  · intro m _ hne
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
    let i := eq64x4NK (m, s)
    let j := eq256x4NK (i, r)
    have hiv : i.val = 4 * m.val + s.val := eq64x4NK_val m s
    have hjv : j.val = 4 * i.val + r.val := eq256x4NK_val i r
    have hread : V2.ZK5.Concrete.Dependence.read (92 + k.val)
        (Matrix.col (V2.NKWallet.Mask.RankUpper.unrestrictedNK p) j) = 0 := by
      have hh := V2.NKWallet.Mask.RankUpper.highNK p j (92 + k.val) (by omega) (by omega)
      rw [hh]
      unfold L_NK
      simp only [show 92 + k.val - 92 = k.val by omega, k.isLt, ↓reduceIte]
      rw [ite_eq_right]
      intro hdiv
      apply hne
      apply Fin.ext
      have : j.val / 16 = m.val := by rw [hjv, hiv]; omega
      omega
    rw [hread, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ k) hm

/-! ### 3. Vanishing inactive sum of batched NK opening vector (`inactive_sum_batchNK_eq_zero`) -/

theorem inactive_sum_batchNK_eq_zero
    (p : V2.ZK5.Concrete.Points) (t : IOP.Witness M) (ht : normalNK t) (d : Observer.Expansion)
    (act : V F 430) (g27 : Fin 27 → G) :
    (∑ j : Fin 1024, if inactiveBoolNK j.val then
      (batchRest (pts3of5 p) (jointVecNK e₀ d act) + batchBase g27 (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) j else 0) = 0 := by
  have hadd : (∑ j : Fin 1024, if inactiveBoolNK j.val then
      (batchRest (pts3of5 p) (jointVecNK e₀ d act) + batchBase g27 (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t)) j else 0) =
      (∑ j : Fin 1024, if inactiveBoolNK j.val then batchRest (pts3of5 p) (jointVecNK e₀ d act) j else 0) +
      (∑ j : Fin 1024, if inactiveBoolNK j.val then batchBase g27 (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply]; split_ifs <;> simp
  rw [hadd]
  have hbase0 : (∑ j : Fin 1024, if inactiveBoolNK j.val then batchBase g27 (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) j else 0) = 0 := by
    have heq : (∑ j : Fin 1024, if inactiveBoolNK j.val then batchBase g27 (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) j else 0) =
        ∑ c : Fin 27, g27 c * algebraMap F G (weightedNK p (V2.NKWallet.Mask.RealArithNK.freeMapNK (X d) + t) c 0) := by
      unfold batchBase weightedNK
      simp only [map_sum, map_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : inactiveBoolNK j.val = true
      · rw [ite_eq_left hi]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [W_NK, Fin.val_zero, ↓reduceIte, hi, map_one, one_mul]
      · rw [ite_eq_right hi]
        symm
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [W_NK, Fin.val_zero, ↓reduceIte, ite_eq_right hi, map_zero, zero_mul, mul_zero]
    rw [heq]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [maskBalancedNK t ht (X d) p c, map_zero, mul_zero]
  have hrest0 : (∑ j : Fin 1024, if inactiveBoolNK j.val then batchRest (pts3of5 p) (jointVecNK e₀ d act) j else 0) = 0 := by
    let e3 : Fin 3 × Fin 1024 ≃ Fin 3072 :=
      { toFun := fun ⟨b', r⟩ => atCol b' r
        invFun := fun k => (groupOf k, withinCol k)
        left_inv := fun ⟨b', r⟩ => by
          apply Prod.ext <;> apply Fin.ext
          · change (1024 * b'.val + r.val) / 1024 = b'.val; omega
          · change (1024 * b'.val + r.val) % 1024 = r.val; omega
        right_inv := fun k => by
          apply Fin.ext; change 1024 * (k.val / 1024) + k.val % 1024 = k.val; omega }
    have hcol : ∀ b : Fin 3, (∑ j : Fin 1024, if inactiveBoolNK j.val then jointVecNK e₀ d act (atCol b j) else 0) = 0 := by
      intro b
      let u := V2.NKWallet.Mask.RealArithNK.correctedNK p (takeNK (Ydraw e₀ d))
      have hbal : V2.ZK5.Concrete.balance ((blocksNK p).random u.val) b = 0 := congrFun u.property b
      have hju : jointVecNK e₀ d act = togetherNK p u act := (jointVecNK_eq e₀ p d act).symm
      have hev : (∑ j : Fin 1024, if inactiveBoolNK j.val then togetherNK p u act (atCol b j) else 0) =
          ((jointMatrixNK p).mulVecLin (togetherNK p u act)) ⟨92 * b.val, by omega⟩ := by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single b]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hjm : jointMatrixNK p ⟨92 * b.val, by omega⟩ (atCol b j) = if inactiveBoolNK j.val then 1 else 0 := by
            unfold jointMatrixNK
            rw [ite_eq_left (by omega : 92 * b.val < 276)]
            have hdiv1 : 92 * b.val / 92 = b.val := by omega
            have hmod1 : 92 * b.val % 92 = 0 := by omega
            have hdiv2 : (atCol b j).val / 1024 = b.val := by change (1024 * b.val + j.val) / 1024 = b.val; omega
            have hmod2 : (atCol b j).val % 1024 = j.val := by change (1024 * b.val + j.val) % 1024 = j.val; omega
            have hcond : (92 * b.val / 92 = (⟨(atCol b j).val / 1024, by omega⟩ : Fin 3).val) := by
              dsimp only; rw [hdiv1, hdiv2]
            rw [ite_eq_left hcond, hmod1, hmod2]
            simp [W_NK]
          change jointMatrixNK p ⟨92 * b.val, by omega⟩ (atCol b j) * _ = _
          rw [hjm]
          by_cases hi : inactiveBoolNK j.val = true
          · rw [ite_eq_left hi, ite_eq_left hi, one_mul]; rfl
          · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
        · intro b' _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjm : jointMatrixNK p ⟨92 * b.val, by omega⟩ (atCol b' j) = 0 := by
            unfold jointMatrixNK
            rw [ite_eq_left (by omega : 92 * b.val < 276)]
            have hdiv1 : 92 * b.val / 92 = b.val := by omega
            have hdiv2 : (atCol b' j).val / 1024 = b'.val := by change (1024 * b'.val + j.val) / 1024 = b'.val; omega
            have hcond : ¬ (92 * b.val / 92 = (⟨(atCol b' j).val / 1024, by omega⟩ : Fin 3).val) := by
              dsimp only; rw [hdiv1, hdiv2]; exact fun h => hne (Fin.ext h.symm)
            exact ite_eq_right hcond
          change jointMatrixNK p ⟨92 * b.val, by omega⟩ (atCol b' j) * _ = 0
          rw [hjm, zero_mul]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      have hact0 : ((blocksNK p).active act) ⟨92 * b.val, by omega⟩ = 0 := by
        simp only [blocksNK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, restrictColsNK]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hcol_inact : inactiveBoolNK ((activeColNK k).val % 1024) = false := by
          have hlt := (V2.ZK5.Concrete.column_spec (fun j => !inactiveBoolNK j) (k.val % 215)).1
          have hmod : (activeColNK k).val % 1024 = V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215) := by
            change (1024 * (k.val / 215) + V2.ZK5.Concrete.column (fun j => !inactiveBoolNK j) (k.val % 215)) % 1024 = _
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          rw [hmod]
          exact rustActiveIdxNK_active ⟨k.val % 215, Nat.mod_lt _ (by decide)⟩
        have hjm : jointMatrixNK p ⟨92 * b.val, by omega⟩ (activeColNK k) = 0 := by
          unfold jointMatrixNK
          rw [ite_eq_left (by omega : 92 * b.val < 276)]
          dsimp only
          split_ifs
          · simp only [show 92 * b.val % 92 = 0 by omega, W_NK, ↓reduceIte, hcol_inact, Bool.false_eq_true]
          · rfl
        rw [hjm, zero_mul]
      rw [hju, hev, ← columnsNK p u act, Pi.add_apply, hact0, add_zero]
      unfold V2.ZK5.Concrete.balance at hbal
      exact hbal
    have heq : (∑ j : Fin 1024, if inactiveBoolNK j.val then batchRest (pts3of5 p) (jointVecNK e₀ d act) j else 0) =
        ∑ b : Fin 3, p.g b * algebraMap F G (∑ j : Fin 1024, if inactiveBoolNK j.val then jointVecNK e₀ d act (atCol b j) else 0) := by
      have hbr : ∀ j : Fin 1024, batchRest (pts3of5 p) (jointVecNK e₀ d act) j =
          ∑ b : Fin 3, p.g b * algebraMap F G (jointVecNK e₀ d act (atCol b j)) := by
        intro j
        unfold batchRest
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single j]
        · have hg : groupOf (atCol b j) = b := Fin.ext (by change (1024 * b.val + j.val) / 1024 = b.val; omega)
          have hw : withinCol (atCol b j) = j := Fin.ext (by change (1024 * b.val + j.val) % 1024 = j.val; omega)
          change jointVecNK e₀ d act (atCol b j) • ((pts3of5 p).g (groupOf (atCol b j)) * if j = withinCol (atCol b j) then (1 : G) else 0) = _
          rw [hg, hw, ite_eq_left rfl, mul_one, Algebra.smul_def, mul_comm]; rfl
        · intro r _ hne
          have hw : withinCol (atCol b r) = r := Fin.ext (by change (1024 * b.val + r.val) % 1024 = r.val; omega)
          change _ • ((pts3of5 p).g _ * if j = withinCol (atCol b r) then (1 : G) else 0) = 0
          rw [hw, ite_eq_right (Ne.symm hne), mul_zero, smul_zero]
        · intro hm; exact absurd (Finset.mem_univ j) hm
      simp only [hbr, map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : inactiveBoolNK j.val = true
      · rw [ite_eq_left hi]; refine Finset.sum_congr rfl fun b _ => by rw [ite_eq_left hi]
      · rw [ite_eq_right hi]; symm; refine Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hi, map_zero, mul_zero]
    rw [heq]
    refine Finset.sum_eq_zero fun b _ => by rw [hcol b, map_zero, mul_zero]
  rw [hrest0, hbase0, add_zero]

/-! ### 4. Permuting query points preserves the 4 `blocksNK` ranks (`permutePoints_blocks_ranks_nk`) -/

private def changeJointRowsNK (σ : Equiv.Perm (Fin 21)) (i : Fin 600) : Fin 600 :=
  if h276 : i.val < 276 then
    let blk := i.val / 92
    let r := i.val % 92
    if hr : r < 8 then i
    else ⟨92 * blk + 8 + 4 * (σ ⟨(r - 8) / 4, by omega⟩).val + (r - 8) % 4, by omega⟩
  else
    let r := (i.val - 276) / 2
    let par := (i.val - 276) % 2
    if hr : 64 ≤ r ∧ r < 148 then
      ⟨276 + 2 * (64 + 4 * (σ ⟨(r - 64) / 4, by omega⟩).val + (r - 64) % 4) + par, by omega⟩
    else i

private theorem cancelJointRowsNK (σ : Equiv.Perm (Fin 21)) (i : Fin 600) :
    changeJointRowsNK σ.symm (changeJointRowsNK σ i) = i := by
  by_cases h276 : i.val < 276
  · by_cases hr : i.val % 92 < 8
    · simp only [changeJointRowsNK, h276, ↓reduceDIte, hr]
    · let blk := i.val / 92
      let r := i.val % 92
      let k : Fin 21 := ⟨(r - 8) / 4, by omega⟩
      let j := changeJointRowsNK σ i
      have hjv : j.val = 92 * blk + 8 + 4 * (σ k).val + (r - 8) % 4 := by
        simp only [j, changeJointRowsNK, h276, ↓reduceDIte, hr, blk, r, k]
      have hj276 : j.val < 276 := by omega
      have hjblk : j.val / 92 = blk := by omega
      have hjr : j.val % 92 = 8 + 4 * (σ k).val + (r - 8) % 4 := by omega
      have hjn8 : ¬ j.val % 92 < 8 := by omega
      have hjk : (⟨(j.val % 92 - 8) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
      change changeJointRowsNK σ.symm j = i
      rw [changeJointRowsNK, dite_eq_left hj276, dite_eq_right hjn8]
      apply Fin.ext
      dsimp only
      rw [hjblk, hjk, Equiv.symm_apply_apply]
      have hmod : (j.val % 92 - 8) % 4 = (r - 8) % 4 := by omega
      rw [hmod]
      change 92 * blk + 8 + 4 * ((r - 8) / 4) + (r - 8) % 4 = i.val
      omega
  · let r := (i.val - 276) / 2
    let p := (i.val - 276) % 2
    by_cases hr : 64 ≤ r ∧ r < 148
    · let k : Fin 21 := ⟨(r - 64) / 4, by omega⟩
      let j := changeJointRowsNK σ i
      have hjv : j.val = 276 + 2 * (64 + 4 * (σ k).val + (r - 64) % 4) + p := by
        change (changeJointRowsNK σ i).val = _
        rw [changeJointRowsNK, dite_eq_right h276, dite_eq_left hr]
      have hj276 : ¬ j.val < 276 := by omega
      have hjr : (j.val - 276) / 2 = 64 + 4 * (σ k).val + (r - 64) % 4 := by omega
      have hjp : (j.val - 276) % 2 = p := by omega
      have hjhr : 64 ≤ (j.val - 276) / 2 ∧ (j.val - 276) / 2 < 148 := by omega
      have hjk : (⟨((j.val - 276) / 2 - 64) / 4, by omega⟩ : Fin 21) = σ k := Fin.ext (by dsimp; omega)
      change changeJointRowsNK σ.symm j = i
      rw [changeJointRowsNK, dite_eq_right hj276, dite_eq_left hjhr]
      apply Fin.ext
      dsimp only
      rw [hjp, hjk, Equiv.symm_apply_apply]
      have hmod : ((j.val - 276) / 2 - 64) % 4 = (r - 64) % 4 := by omega
      rw [hmod]
      change 276 + 2 * (64 + 4 * ((r - 64) / 4) + (r - 64) % 4) + p = i.val
      omega
    · have h1 : changeJointRowsNK σ i = i := by rw [changeJointRowsNK, dite_eq_right h276, dite_eq_right hr]
      rw [h1, changeJointRowsNK, dite_eq_right h276, dite_eq_right hr]

def permutePoints5 (p : V2.ZK5.Concrete.Points) (σ : Equiv.Perm (Fin 21)) : V2.ZK5.Concrete.Points :=
  { p with node := fun i => p.node (σ i) }

private def reorderJointNK (σ : Equiv.Perm (Fin 21)) : (Fin 600 → F) ≃ₗ[F] (Fin 600 → F) where
  toFun x := x ∘ changeJointRowsNK σ
  invFun x := x ∘ changeJointRowsNK σ.symm
  left_inv x := by funext j; exact congrArg x (cancelJointRowsNK σ.symm j)
  right_inv x := by funext j; exact congrArg x (cancelJointRowsNK σ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem jointMatrixNK_permute (p : V2.ZK5.Concrete.Points) (σ : Equiv.Perm (Fin 21))
    (i : Fin 600) (k : Fin 3072) :
    jointMatrixNK (permutePoints5 p σ) i k = jointMatrixNK p (changeJointRowsNK σ i) k := by
  by_cases h276 : i.val < 276
  · by_cases hr : i.val % 92 < 8
    · rw [changeJointRowsNK, dite_eq_left h276, dite_eq_left hr]
      unfold jointMatrixNK
      rw [ite_eq_left h276, ite_eq_left h276]
      dsimp only
      split_ifs
      · unfold W_NK
        by_cases hz : i.val % 92 = 0
        · simp [hz]
        · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_left hr, ite_eq_left hr]
          rfl
      · rfl
    · let blk := i.val / 92
      let r := i.val % 92
      let q : Fin 21 := ⟨(r - 8) / 4, by omega⟩
      let j := changeJointRowsNK σ i
      have hjv : j.val = 92 * blk + 8 + 4 * (σ q).val + (r - 8) % 4 := by
        simp only [j, changeJointRowsNK, h276, ↓reduceDIte, hr, blk, r, q]
      have hj276 : j.val < 276 := by omega
      have hjblk : j.val / 92 = blk := by omega
      have hjr : j.val % 92 = 8 + 4 * (σ q).val + (r - 8) % 4 := by omega
      change jointMatrixNK (permutePoints5 p σ) i k = jointMatrixNK p j k
      unfold jointMatrixNK
      rw [ite_eq_left h276, ite_eq_left hj276]
      dsimp only
      rw [hjblk]
      split_ifs
      · unfold W_NK
        rw [ite_eq_right (by omega : i.val % 92 ≠ 0), ite_eq_right (by omega : ¬ i.val % 92 < 8),
            ite_eq_right (by omega : j.val % 92 ≠ 0), ite_eq_right (by omega : ¬ j.val % 92 < 8)]
        apply congrArg (algebraMap M F)
        unfold V2.ZK5.Concrete.leaf
        have hm : (j.val % 92 - 8) % 4 = (i.val % 92 - 8) % 4 := by omega
        have hq1 : (⟨((i.val % 92 - 8) / 4) % 21, by omega⟩ : Fin 21) = q :=
          Fin.ext (by simp only [q, r]; omega)
        have hq2 : (⟨((j.val % 92 - 8) / 4) % 21, by omega⟩ : Fin 21) = σ q :=
          Fin.ext (by dsimp; omega)
        rw [hm, hq1, hq2]; rfl
      · rfl
  · let r := (i.val - 276) / 2
    let par := (i.val - 276) % 2
    by_cases hr : 64 ≤ r ∧ r < 148
    · let q : Fin 21 := ⟨(r - 64) / 4, by omega⟩
      let j := changeJointRowsNK σ i
      have hjv : j.val = 276 + 2 * (64 + 4 * (σ q).val + (r - 64) % 4) + par := by
        change (changeJointRowsNK σ i).val = _
        rw [changeJointRowsNK, dite_eq_right h276, dite_eq_left hr]
      have hj276 : ¬ j.val < 276 := by omega
      have hjr : (j.val - 276) / 2 = 64 + 4 * (σ q).val + (r - 64) % 4 := by omega
      have hjp : j.val % 2 = i.val % 2 := by omega
      change jointMatrixNK (permutePoints5 p σ) i k = jointMatrixNK p j k
      unfold jointMatrixNK
      rw [ite_eq_right h276, ite_eq_right hj276, hjr, hjp]
      have hL_eq : L_NK (permutePoints5 p σ) r (k.val % 1024) =
          L_NK p (64 + 4 * (σ q).val + (r - 64) % 4) (k.val % 1024) := by
        unfold L_NK
        have h1 : ¬ r < 64 := by omega
        have h2 : r < 148 := hr.2
        have h3 : ¬ 64 + 4 * (σ q).val + (r - 64) % 4 < 64 := by omega
        have h4 : 64 + 4 * (σ q).val + (r - 64) % 4 < 148 := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]
        have hm : (64 + 4 * (σ q).val + (r - 64) % 4 - 64) % 4 = (r - 64) % 4 := by omega
        have hq1 : (⟨((r - 64) / 4) % 21, by omega⟩ : Fin 21) = q :=
          Fin.ext (by simp only [q]; omega)
        have hq2 : (⟨((64 + 4 * (σ q).val + (r - 64) % 4 - 64) / 4) % 21, by omega⟩ : Fin 21) = σ q :=
          Fin.ext (by dsimp; omega)
        rw [hm, hq1, hq2]; rfl
      change V2.ZK5.Concrete.coord _ ((permutePoints5 p σ).g _ * L_NK (permutePoints5 p σ) r (k.val % 1024)) (i.val % 2) =
        V2.ZK5.Concrete.coord _ (p.g _ * L_NK p (64 + 4 * (σ q).val + (r - 64) % 4) (k.val % 1024)) (i.val % 2)
      rw [hL_eq]; rfl
    · rw [changeJointRowsNK, dite_eq_right h276, dite_eq_right hr]
      unfold jointMatrixNK
      rw [ite_eq_right h276, ite_eq_right h276]
      have hL_eq : L_NK (permutePoints5 p σ) r (k.val % 1024) = L_NK p r (k.val % 1024) := by
        unfold L_NK
        by_cases h64 : r < 64
        · rw [ite_eq_left h64, ite_eq_left h64]; rfl
        · have h148 : ¬ r < 148 := by omega
          rw [ite_eq_right h64, ite_eq_right h148, ite_eq_right h64, ite_eq_right h148]
          have hdw : ∀ n, dualWeight_NK (permutePoints5 p σ) n = dualWeight_NK p n := by
            intro n; unfold dualWeight_NK
            apply congrArg (algebraMap F G)
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm8 : m < 8 := Finset.mem_range.mp hm
            congr 1
            unfold W_NK
            by_cases hm0 : m = 0
            · simp [hm0]
            · rw [ite_eq_right hm0, ite_eq_right hm0, ite_eq_left hm8, ite_eq_left hm8]; rfl
          have hdu : ∀ n, dual_NK (permutePoints5 p σ) n = dual_NK p n := by
            intro n; unfold dual_NK; simp only [hdw]; rfl
          simp only [hdw, hdu]; rfl
      change V2.ZK5.Concrete.coord _ ((permutePoints5 p σ).g _ * L_NK (permutePoints5 p σ) r (k.val % 1024)) (i.val % 2) =
        V2.ZK5.Concrete.coord _ (p.g _ * L_NK p r (k.val % 1024)) (i.val % 2)
      rw [hL_eq]; rfl

theorem permutePoints_blocks_ranks_nk (p : V2.ZK5.Concrete.Points) (σ : Equiv.Perm (Fin 21)) :
    Module.finrank F (V2.NKWallet.Arith.spareDNK (blocksNK (permutePoints5 p σ))) =
      Module.finrank F (V2.NKWallet.Arith.spareDNK (blocksNK p)) ∧
    Module.finrank F (V2.NKWallet.Arith.allDNK (blocksNK (permutePoints5 p σ))) =
      Module.finrank F (V2.NKWallet.Arith.allDNK (blocksNK p)) ∧
    Module.finrank F (LinearMap.range (blocksNK (permutePoints5 p σ)).random) =
      Module.finrank F (LinearMap.range (blocksNK p).random) ∧
    Module.finrank F (LinearMap.range (blocksNK (permutePoints5 p σ)).whole) =
      Module.finrank F (LinearMap.range (blocksNK p).whole) := by
  let e := reorderJointNK σ
  have hspare : (blocksNK (permutePoints5 p σ)).spare = e.toLinearMap.comp (blocksNK p).spare := by
    ext v i
    unfold blocksNK; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictColsNK, e, reorderJointNK,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrixNK_permute]
  have hsel : (blocksNK (permutePoints5 p σ)).selected = e.toLinearMap.comp (blocksNK p).selected := by
    ext v i
    unfold blocksNK; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictColsNK, e, reorderJointNK,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrixNK_permute]
  have hact : (blocksNK (permutePoints5 p σ)).active = e.toLinearMap.comp (blocksNK p).active := by
    ext v i
    unfold blocksNK; dsimp only [Matrix.mulVecLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Matrix.mulVec, dotProduct, restrictColsNK, e, reorderJointNK,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => by rw [jointMatrixNK_permute]
  have hrand : (blocksNK (permutePoints5 p σ)).random = e.toLinearMap.comp (blocksNK p).random := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp only [BlocksNK.random, LinearMap.coprod_apply, LinearMap.comp_apply, map_add, hspare, hsel]
  have hwhole : (blocksNK (permutePoints5 p σ)).whole = e.toLinearMap.comp (blocksNK p).whole := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    simp only [BlocksNK.whole, LinearMap.coprod_apply, LinearMap.comp_apply, map_add, hrand, hact]
  have hspareD : V2.NKWallet.Arith.spareDNK (blocksNK (permutePoints5 p σ)) =
      (V2.NKWallet.Arith.spareDNK (blocksNK p)).map e.toLinearMap := by
    unfold V2.NKWallet.Arith.spareDNK
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearMap.domRestrict_apply, hspare, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
  have hallD : V2.NKWallet.Arith.allDNK (blocksNK (permutePoints5 p σ)) =
      (V2.NKWallet.Arith.allDNK (blocksNK p)).map e.toLinearMap := by
    unfold V2.NKWallet.Arith.allDNK
    rw [hspareD, hsel, LinearMap.range_comp, Submodule.map_sup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hspareD]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hallD]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hrand, LinearMap.range_comp]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm
  · rw [hwhole, LinearMap.range_comp]; exact LinearEquiv.finrank_eq (e.submoduleMap _).symm

/-! ### 5. Query scan (`queryOutputs_eq_challenges_nk`) -/

private theorem finFunc_symm_val_nk {m n : ℕ} [NeZero m] (d : Fin (m ^ n)) (j : Fin n) :
    ((finFunctionFinEquiv (m := m) (n := n)).symm d j).val = (d.val / m ^ j.val) % m := by
  let g := (finFunctionFinEquiv (m := m) (n := n)).symm d
  have hd : d = finFunctionFinEquiv g := (Equiv.apply_symm_apply _ d).symm
  have hdv : d.val = ∑ i : Fin n, (g i).val * m ^ i.val := by
    rw [hd, finFunctionFinEquiv_apply]
  have hsplit : d.val = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (g i).val * m ^ i.val) +
      m ^ j.val * ((g j).val + m * ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val),
        (g i).val * m ^ (i.val - j.val - 1)) := by
    have hpart : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter (fun i : Fin n => i.val < j.val)) ∪
        ({j} ∪ Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, true_and, true_iff]
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < j.val))
        ({j} ∪ Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      rw [Finset.disjoint_left]; intro i hi h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton] at hi h2
      rcases h2 with rfl | h2 <;> omega
    have hd2 : Disjoint ({j} : Finset (Fin n)) (Finset.univ.filter (fun i : Fin n => j.val < i.val)) := by
      rw [Finset.disjoint_singleton_left]; simp
    conv_lhs => rw [hdv, hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
    congr 1
    rw [mul_add, mul_comm (m ^ j.val) (g j).val, ← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val < i.val := (Finset.mem_filter.mp hi).2
    have hp : m ^ j.val * m * m ^ (i.val - j.val - 1) = m ^ i.val := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    calc (g i).val * m ^ i.val = (g i).val * (m ^ j.val * m * m ^ (i.val - j.val - 1)) := by rw [hp]
      _ = m ^ j.val * m * ((g i).val * m ^ (i.val - j.val - 1)) := by ring
  have hlo : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j.val), (g i).val * m ^ i.val) < m ^ j.val := by
    have hlt_aux : ∀ k : ℕ, (hk : k ≤ n) →
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (g i).val * m ^ i.val) < m ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let fk : Fin n := ⟨k, by omega⟩
        have hsf : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
            insert fk (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, fk]
          omega
        have hnm : fk ∉ Finset.univ.filter (fun i : Fin n => i.val < k) := by simp [fk]
        rw [hsf, Finset.sum_insert hnm]
        have hprev := ih (by omega)
        have hgk : (g fk).val + 1 ≤ m := (g fk).isLt
        have hmul : ((g fk).val + 1) * m ^ k ≤ m * m ^ k := Nat.mul_le_mul_right _ hgk
        calc (g fk).val * m ^ k + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (g i).val * m ^ i.val
            < (g fk).val * m ^ k + m ^ k := Nat.add_lt_add_left hprev _
          _ = ((g fk).val + 1) * m ^ k := by ring
          _ ≤ m * m ^ k := hmul
          _ = m ^ (k + 1) := by rw [pow_succ, mul_comm]
    exact hlt_aux j.val (Nat.le_of_lt j.isLt)
  have hmp : 0 < m ^ j.val := pow_pos (Nat.pos_of_ne_zero (NeZero.ne m)) _
  rw [hsplit, Nat.add_mul_div_left _ _ hmp, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (g j).isLt]

private theorem scanWords_symm_word_nk (f : Fin 8 → Digest) (c j : Fin 8) :
    word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
          (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j))) =
    (finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm ⟨(f c).val, (f c).isLt⟩ j := by
  have heq : finFunctionFinEquiv (m := 2 ^ 32) (n := 8) (fun j' : Fin 8 =>
      word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j')),
            (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j')))) =
      (⟨(f c).val, (f c).isLt⟩ : Fin ((2 ^ 32) ^ 8)) := by
    have h := congrFun (Equiv.apply_symm_apply scanWords f) c
    apply Fin.ext
    have hval := congrArg Fin.val h
    simp only [scanWords, Exchange.pair, Equiv.trans_apply, Equiv.curry_apply] at hval
    exact hval
  exact congrFun ((Equiv.eq_symm_apply (finFunctionFinEquiv (m := 2 ^ 32) (n := 8))).mpr heq) j

private theorem queryWord_eq_line_nk (f : Fin 8 → Digest) (c j : Fin 8) :
    (queryWord (V2.Coupling.block (f c)) (UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)))).val =
      (Exchange.line ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)))).val := by
  let d := f c
  have hbyte : ∀ k : ℕ, k < 32 → (((octets d)[k]?).getD 0).toNat = (d.val / 2 ^ (8 * k)) % 256 := by
    intro k hk
    rw [List.getElem?_eq_getElem (by simp [octets, hk]), Option.getD_some]
    simp only [octets, List.getElem_ofFn]
    have hff := finFunc_symm_val_nk (m := 256) (n := 32) d ⟨k, hk⟩
    dsimp only at hff
    have hlt256 : ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val < 256 :=
      ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).isLt
    have htn : (((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val.toUInt8).toNat =
        ((finFunctionFinEquiv (m := 256) (n := 32)).symm d ⟨k, hk⟩).val := by
      change (UInt8.ofNat _).toNat = _
      simp [UInt8.ofNat]
    rw [htn, hff, show (256 : ℕ) ^ k = 2 ^ (8 * k) by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_mul]]
  have hbytes : ProverRefine2.bytes (V2.Coupling.block d).val = octets d := by
    rw [← octets_value, V2.Coupling.roundtrip]
  have hqw : (queryWord (V2.Coupling.block d) (UScalar.ofNatCore j.val (usize_lt_pow_big _ (by omega)))).val =
      (d.val / 2 ^ (32 * j.val)) % 2 ^ 21 := by
    rw [queryWord_val (V2.Coupling.block d) _ (by simp [j.isLt]), hbytes]
    simp only [UScalar.ofNatCore_val_eq]
    have hword_val : Payload.word (octets d) (4 * j.val) = (d.val / 2 ^ (32 * j.val)) % 2 ^ 32 := by
      unfold Payload.word
      have h0 := hbyte (4 * j.val) (by omega)
      have h1 := hbyte (4 * j.val + 1) (by omega)
      have h2 := hbyte (4 * j.val + 2) (by omega)
      have h3 := hbyte (4 * j.val + 3) (by omega)
      rw [h0, h1, h2, h3]
      set q := d.val / 2 ^ (32 * j.val)
      have hq0 : d.val / 2 ^ (8 * (4 * j.val)) = q := by congr 1; ring
      have hq1 : d.val / 2 ^ (8 * (4 * j.val + 1)) = q / 256 := by
        rw [show 8 * (4 * j.val + 1) = 32 * j.val + 8 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      have hq2 : d.val / 2 ^ (8 * (4 * j.val + 2)) = q / 65536 := by
        rw [show 8 * (4 * j.val + 2) = 32 * j.val + 16 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      have hq3 : d.val / 2 ^ (8 * (4 * j.val + 3)) = q / 16777216 := by
        rw [show 8 * (4 * j.val + 3) = 32 * j.val + 24 by omega, pow_add, ← Nat.div_div_eq_div_mul]; rfl
      rw [hq0, hq1, hq2, hq3]
      omega
    rw [hword_val]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 21 ≤ 32))
  change (queryWord (V2.Coupling.block d) _).val = _
  rw [hqw]
  have hsw : (word ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
      (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j)))).val =
      (d.val / 2 ^ (32 * j.val)) % 2 ^ 32 := by
    rw [scanWords_symm_word_nk f c j]
    have h2 := finFunc_symm_val_nk (m := 2 ^ 32) (n := 8) ⟨(f c).val, (f c).isLt⟩ j
    exact h2.trans (by dsimp only; rw [← pow_mul])
  have hlow := Exchange.low ((scanWords.symm f).1 (finProdFinEquiv (m := 8) (n := 8) (c, j)),
    (scanWords.symm f).2 (finProdFinEquiv (m := 8) (n := 8) (c, j)))
  rw [← hlow, hsw]
  exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 21 ≤ 32))).symm

private theorem queryWords_length_nk (b : Block) : ∀ (m : ℕ) (i : Usize), (queryWords b i m).length = m
  | 0, _ => rfl
  | m + 1, i => by unfold queryWords; rw [List.length_cons, queryWords_length_nk b m _]

private theorem queryWords_getElem_nk (b : Block) :
    ∀ (m : ℕ) (i : Usize) (hm : i.val + m ≤ 8) (k : ℕ) (hk : k < m),
      (queryWords b i m)[k]'(by rw [queryWords_length_nk]; exact hk) =
        queryWord b (UScalar.ofNatCore (i.val + k) (usize_lt_pow_big _ (by omega)))
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, i, hm, 0, _ => by
    unfold queryWords
    rw [List.getElem_cons_zero]
    exact congrArg (queryWord b) (UScalar.val_eq_imp _ _ (by simp))
  | m + 1, i, hm, k + 1, hk => by
    unfold queryWords
    rw [List.getElem_cons_succ]
    have hinc : (Usize.wrapping_add i 1#usize).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq, UScalar.size_def]
      exact Nat.mod_eq_of_lt (usize_lt_pow_big _ (by change i.val + 1 ≤ 2 ^ 30; omega))
    have ih := queryWords_getElem_nk b m (Usize.wrapping_add i 1#usize) (by rw [hinc]; omega) k (by omega)
    exact ih.trans (congrArg (queryWord b) (UScalar.val_eq_imp _ _ (by simp [hinc]; omega)))

attribute [local irreducible] realArithNK logOfNK

theorem queryOutputs_eq_challenges_nk
    (H : MultiRho3.Hash) (a : Online.Input) (t : IOP.Witness M)
    (actOf : ActiveFnNK)
    (hv : ValidPaymentRowsNK a.statement t actOf) (W : Coins) (i : Fin 8)
    (L : Online.Log) (hL : L = logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W)
    (hlive : live12 e₀ W L i)
    (hcirc : circles e₀ (challenges (replies L i)).1.1 ≠ none) :
    let rawP := replies L i
    let d_q := V2.Coupling.block (rawP 204)
    let toU32 : Line₁ → U32 := fun li => UScalar.ofNatCore (Exchange.line li).val (by
      have := (Exchange.line li).isLt; change _ < 2 ^ 32; omega)
    ∀ (b : ℕ) (hb : b ≤ (Online.stops e₀ rawP).scan.val),
      queryAfterBlocks (V2.Coupling.block ∘ H) b d_q = V2.Coupling.block (rawP ⟨204 + 2 * b, by
        have := (Online.stops e₀ rawP).scan.isLt; omega⟩) ∧
      (b < 8 →
        queryWords ((V2.Coupling.block ∘ H) (octets (value (queryAfterBlocks (V2.Coupling.block ∘ H) b d_q)) ++ [1])) 0#usize 8 =
          List.ofFn (fun j : Fin 8 => toU32 ((challenges rawP).1.2 (finProdFinEquiv (m := 8) (n := 8) (⟨b, by omega⟩, j))))) := by
  intro rawP d_q toU32
  have hslot : ∀ (n : Fin 245) (hn : n.val < 221) (tail : Bytes) (htlen : tail.length = 1)
      (hop : operation (Online.stops e₀ rawP) n.val = .readAt tail),
      replies L i n = H (octets (replies L i ⟨parentAt (Online.stops e₀ rawP) n.val,
        (Forest.Derivation.Extended.Schedule.backwards _ _ (by intro h0; rw [h0] at hop; simp [operation] at hop)).trans n.isLt⟩) ++ tail) := by
    intro n hn tail htlen hop
    subst hL
    have hneed := neededNK_lt_221 W _ i hlive hcirc n.val hn
    have hne0 : n.val ≠ 0 := by intro h0; rw [h0] at hop; simp [operation] at hop
    have hnext : nextNK e₀ ⟨a.bytes, realArithNK e₀ a t actOf⟩ W
        (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) (.inr (i, n)) =
        some (octets (replies (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i
          ⟨parentAt (Online.stops e₀ (replies (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i)) n.val,
            (Forest.Derivation.Extended.Schedule.backwards _ _ hne0).trans n.isLt⟩) ++ tail) := by
      unfold nextNK; dsimp only
      rw [ite_eq_left hneed]
      unfold Online.transcript; dsimp only
      rw [dite_eq_right hne0]
      change (match operation (Online.stops e₀ rawP) n.val with | _ => _) = _
      rw [hop]
    have hrep := (replies_logOfNK_eq H a t actOf hv W i n _ hnext).1
    have hlen_ne : (octets (replies (logOfNK e₀ (pin8Oracle H) ⟨a.bytes, realArithNK e₀ a t actOf⟩ W) i
        ⟨parentAt (Online.stops e₀ rawP) n.val, (Forest.Derivation.Extended.Schedule.backwards _ _ hne0).trans n.isLt⟩) ++ tail).length ≠ 2143 := by
      rw [List.length_append, htlen]; simp [octets]
    rw [pin8Oracle, swapHeader8_of_len_ne hlen_ne] at hrep
    exact hrep
  intro b
  induction b with
  | zero =>
    intro hb
    refine ⟨rfl, fun _ => ?_⟩
    have h205 : replies L i ⟨205, by decide⟩ = H (octets (rawP 204) ++ [1]) := by
      have hop : operation (Online.stops e₀ rawP) 205 = .readAt [1] := by unfold operation; simp
      have hp : parentAt (Online.stops e₀ rawP) 205 = 204 := by unfold parentAt endAt; simp
      have hs := hslot ⟨205, by decide⟩ (by decide) [1] rfl hop
      simpa [hp] using hs
    have hbl : (V2.Coupling.block ∘ H) (octets (value (queryAfterBlocks (V2.Coupling.block ∘ H) 0 d_q)) ++ [1]) =
        V2.Coupling.block (rawP ⟨205, by decide⟩) := by
      simp only [queryAfterBlocks, Function.comp_apply, d_q, V2.Coupling.roundtrip, ← h205]; rfl
    rw [hbl]
    apply List.ext_getElem
    · rw [queryWords_length_nk, List.length_ofFn]
    · intro k hk1 hk2
      have hk8 : k < 8 := by simpa [List.length_ofFn] using hk2
      rw [List.getElem_ofFn]
      apply UScalar.val_eq_imp
      have hqw_at := queryWords_getElem_nk (V2.Coupling.block (rawP ⟨205, by decide⟩)) 8 0#usize (by decide) k hk8
      rw [hqw_at]
      have h0k : (0#usize).val + k = k := by simp
      simp only [h0k]
      exact queryWord_eq_line_nk (fun c : Fin 8 => rawP (number (.inr (.inl c)))) ⟨0, by decide⟩ ⟨k, hk8⟩
  | succ b ih =>
    intro hb
    have hscan_lt : (Online.stops e₀ rawP).scan.val < 8 := (Online.stops e₀ rawP).scan.isLt
    have hprev := (ih (by omega)).1
    have hstep2 : replies L i ⟨204 + 2 * (b + 1), by omega⟩ =
        H (octets (rawP ⟨204 + 2 * b, by omega⟩) ++ [2]) := by
      have hop : operation (Online.stops e₀ rawP) (204 + 2 * (b + 1)) = .readAt [2] := by
        unfold operation
        have hlt : 204 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left hlt]
        have hdiv : (204 + 2 * (b + 1) - 205) / 2 = b := by omega
        have hmod : (204 + 2 * (b + 1)) % 2 = 0 := by omega
        rw [hdiv, ite_eq_left (by omega : b ≤ (Online.stops e₀ rawP).scan.val), hmod]; rfl
      have hp : parentAt (Online.stops e₀ rawP) (204 + 2 * (b + 1)) = 204 + 2 * b := by
        unfold parentAt endAt
        have hlt : 204 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt]
        omega
      have hs := hslot ⟨204 + 2 * (b + 1), by omega⟩ (by dsimp only; omega) [2] rfl hop
      simpa [hp] using hs
    have hqb : queryAfterBlocks (V2.Coupling.block ∘ H) (b + 1) d_q = V2.Coupling.block (rawP ⟨204 + 2 * (b + 1), by omega⟩) := by
      have hsucc : ∀ (n : ℕ) (x : Block),
          queryAfterBlocks (V2.Coupling.block ∘ H) (n + 1) x =
            (V2.Coupling.block ∘ H) (octets (value (queryAfterBlocks (V2.Coupling.block ∘ H) n x)) ++ [2]) := by
        intro n; induction n with
        | zero => intro x; rfl
        | succ n ihn => intro x; simp only [queryAfterBlocks]; exact ihn _
      rw [hsucc, hprev, Function.comp_apply, V2.Coupling.roundtrip, ← hstep2]
    refine ⟨hqb, fun hb8 => ?_⟩
    have hodd : replies L i ⟨205 + 2 * (b + 1), by omega⟩ =
        H (octets (rawP ⟨204 + 2 * (b + 1), by omega⟩) ++ [1]) := by
      have hop : operation (Online.stops e₀ rawP) (205 + 2 * (b + 1)) = .readAt [1] := by
        unfold operation
        have hlt : 205 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left hlt]
        have hdiv : (205 + 2 * (b + 1) - 205) / 2 = b + 1 := by omega
        have hmod : (205 + 2 * (b + 1)) % 2 = 1 := by omega
        rw [hdiv, ite_eq_left hb, hmod]; rfl
      have hp : parentAt (Online.stops e₀ rawP) (205 + 2 * (b + 1)) = 204 + 2 * (b + 1) := by
        unfold parentAt endAt
        have hlt : 205 + 2 * (b + 1) < 221 := by omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hlt]
        omega
      have hs := hslot ⟨205 + 2 * (b + 1), by omega⟩ (by dsimp only; omega) [1] rfl hop
      simpa [hp] using hs
    have hbl : (V2.Coupling.block ∘ H) (octets (value (queryAfterBlocks (V2.Coupling.block ∘ H) (b + 1) d_q)) ++ [1]) =
        V2.Coupling.block (rawP ⟨205 + 2 * (b + 1), by omega⟩) := by
      rw [hqb, Function.comp_apply, V2.Coupling.roundtrip, ← hodd]
    rw [hbl]
    apply List.ext_getElem
    · rw [queryWords_length_nk, List.length_ofFn]
    · intro k hk1 hk2
      have hk8 : k < 8 := by simpa [List.length_ofFn] using hk2
      rw [List.getElem_ofFn]
      apply UScalar.val_eq_imp
      have hqw_at := queryWords_getElem_nk (V2.Coupling.block (rawP ⟨205 + 2 * (b + 1), by omega⟩)) 8 0#usize (by decide) k hk8
      rw [hqw_at]
      have h0k : (0#usize).val + k = k := by simp
      simp only [h0k]
      exact queryWord_eq_line_nk (fun c : Fin 8 => rawP (number (.inr (.inl c)))) ⟨b + 1, hb8⟩ ⟨k, hk8⟩

#print axioms neededNK_lt_221
#print axioms neededNK_lt_224
#print axioms combinedWeightFNK_eq_dualWeightNK
#print axioms foldGVal_dualWeightNK_eq_dualNK
#print axioms roundPolyG_eq_read_C_nk
#print axioms roundPolyG_eq_read_E_nk
#print axioms foldGVal_reduced_eq_foldedMessage_nk
#print axioms inactive_sum_batchNK_eq_zero
#print axioms permutePoints_blocks_ranks_nk
#print axioms queryOutputs_eq_challenges_nk
end V2.NKWallet.Join.ArithOpeningLogNK
