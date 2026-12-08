import FixChainArith
import FixKeysArith

/-!
# PvFinalArith — Exact Rational Combined Bound for All Five Fixes

Combines EVERY extra term of the five Audit 28/29 repairs directly onto the UNROUNDED
all-slots privacy bound (`FixChainArith.unroundedAllSlotsBound`):
1. Post-processing query cost `q + n * Qf` (for `one_tx::pack` at `Qf = 136`,
   `one_tx::pack + verify_unobserved` tight `Qf = 1247`, and unconditional emitted
   `pubFinishBytesWith` cap `Qf = 1526`, in fact ANY `Qf ≤ 28430896`);
2. Real `upload.rs` ROM game-hop cost `(phase (q + n * Qf) k n p * 8n) / 2^192 + choose(8n, 2) / 2^192`;
3. General nonce-store freshness & collision cost `(8n * L + choose(8n, 2)) / 2^256`
   (covering BOTH initial store `seen s0` of size `L ≤ 2^80` AND all intra-call / cross-call
   key collisions under uniform 256-bit patched outputs, subsuming `28n / 2^256` and
   `FixStore`'s `(8nL + 56n^2) / 2^190`);
and proves with exact rational arithmetic (`ℚ`, zero floating-point approximation) that the
combined unrounded bound is STILL `≤ ((q + k + n + p : Nat) : ℚ) / 2^100` for ALL
`q, k, p`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`, and `Qf ≤ 28430896`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace PvFinal

open ManySpend.CampOwn ManySpend.Quick.AllSlots
open PTOP.R2L.FixChain PTOP.R2L.FixKeys

/-- Unconditional proved query cap of emitted `client-quick` `pubFinishBytesWith`
(`one_tx::pack` 136 + `one_tx::verify_unobserved` 1390 + `frame_for_publication` 0). -/
def pubFinishQueries : Nat := 1526

/-- Combined ROM game-hop + store-freshness extra term:
`(Q_tot * 8n) / 2^192 + choose(8n, 2) / 2^192 + (8n * L + choose(8n, 2)) / 2^256`. -/
def uploadFreshExtra (Q_tot : ℚ) (n L : Nat) : ℚ :=
  Q_tot * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 +
  (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
  ((8 * n * L + Nat.choose (8 * n) 2 : Nat) : ℚ) / (2 : ℚ) ^ 256

/-- Full combined unrounded bound of `PvFinal.privacy_rust_page_final`:
unrounded all-slots bound on `blankStore` (`L_rp = 0`) at `q + n * Qf`, plus
`uploadFreshExtra (phase (q + n * Qf) k n p) n L`. -/
def pvFinalUnroundedBound (q k n p L Qf : Nat) : ℚ :=
  unroundedAllSlotsBound (q + n * Qf) k n p 0 +
  uploadFreshExtra (ManySpend.CampOwn.phase (q + n * Qf) k n p : ℚ) n L

/-- Exact rational comparison: `uploadFreshExtra Q n L ≤ uploadKeysExtra Q n + 96*n*L/2^190 + n/2^200`
(actually even tighter: `uploadFreshExtra Q n L` fits directly inside `bound_plus_extra_plus_uploadKeys_le`
with `L_rp = 0` replaced by `L`!). -/
theorem uploadFreshExtra_le_parts (Q : ℚ) (n L : Nat) (hn : n ≤ 2 ^ 20) :
    uploadFreshExtra Q n L ≤
      Q * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
      (8 * (n : ℚ) * (L : ℚ)) / (2 : ℚ) ^ 256 +
      (n : ℚ) / (2 : ℚ) ^ 231 := by
  unfold uploadFreshExtra
  have hc := choose_8n_two_le n
  have hnq : (n : ℚ) ≤ 2 ^ 20 := by exact_mod_cast hn
  have hnn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hsq : (n : ℚ) * (n : ℚ) ≤ (2 ^ 20 : ℚ) * (n : ℚ) :=
    mul_le_mul_of_nonneg_right hnq hnn
  have hc' : (Nat.choose (8 * n) 2 : ℚ) ≤ 32 * (2 ^ 20 : ℚ) * (n : ℚ) := by linarith
  have hdiv : (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 256 ≤
      (n : ℚ) / (2 : ℚ) ^ 231 := by
    have h1 : (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 256 ≤
        32 * (2 ^ 20 : ℚ) * (n : ℚ) / (2 : ℚ) ^ 256 :=
      div_le_div_of_nonneg_right hc' (by positivity)
    norm_num at h1 ⊢
    linarith
  push_cast
  have hsplit : (8 * (n : ℚ) * (L : ℚ) + (Nat.choose (8 * n) 2 : ℚ)) / (2 : ℚ) ^ 256 =
      8 * (n : ℚ) * (L : ℚ) / (2 : ℚ) ^ 256 + (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 256 := by
    ring
  rw [hsplit]
  linarith

/-- Main combined exact-rational arithmetic theorem:
for ALL `q, k, p`, `1 ≤ n ≤ 2^20`, initial store size `L ≤ 2^80`, and post-processing query cap
`Qf ≤ 28430896` (covering `136`, `1247`, and `1526`), the full combined unrounded bound
`pvFinalUnroundedBound q k n p L Qf` is at most `((q + k + n + p : Nat) : ℚ) / 2^100`. -/
theorem arithmetic_pvfinal_all (q k n p L Qf : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) (hQf : Qf ≤ 28430896) :
    pvFinalUnroundedBound q k n p L Qf ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 := by
  unfold pvFinalUnroundedBound
  rw [unroundedAllSlotsBound_post_eq]
  have hphase : (ManySpend.CampOwn.phase (q + n * Qf) k n p : ℚ) =
      (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ) := by
    rw [ManySpend.Quick.AllSlots.phase_cast_eq]
    push_cast
    ring
  rw [hphase]
  set B : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ)
  set T : ℚ := (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28424653 + (Qf : ℚ)) * (n : ℚ) + 1
  set W : ℚ := (ManySpend.CampOwn.work q k n p : ℚ)
  have hW : (n : ℚ) ≤ W := by
    dsimp only [W]
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ W := (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  have hQfQ : (Qf : ℚ) ≤ 28430896 := by exact_mod_cast hQf
  have hB : B ≤ 56854112 * W := by
    dsimp only [B, W, ManySpend.CampOwn.work]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  have hT : T ≤ 56855550 * W := by
    dsimp only [T, W, ManySpend.CampOwn.work]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]
  have hfresh := uploadFreshExtra_le_parts B n L hn
  have hL0 : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hLeff : max L 1 ≤ 2 ^ 80 := max_le hL (by norm_num)
  have hbase1 := bound_plus_extra_plus_uploadKeys_le
    (n : ℚ) ((n - 1 : Nat) : ℚ) B T ((max L 1 : Nat) : ℚ) W n rfl
    hn0 (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hLeff)
    hW hW1 (by positivity) hB (by positivity) hT
  have hbound_diff1 : ManySpend.CampOwn.bound (n : ℚ) ((n - 1 : Nat) : ℚ) B T ((max L 1 : Nat) : ℚ) -
      ManySpend.CampOwn.bound (n : ℚ) ((n - 1 : Nat) : ℚ) B T 0 =
      96 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
    unfold ManySpend.CampOwn.bound
    ring
  have hmaxL : (L : ℚ) ≤ ((max L 1 : Nat) : ℚ) := by exact_mod_cast le_max_left L 1
  have hmax1 : (1 : ℚ) ≤ ((max L 1 : Nat) : ℚ) := by exact_mod_cast le_max_right L 1
  have hcmp : 8 * (n : ℚ) * (L : ℚ) / (2 : ℚ) ^ 256 + (n : ℚ) / (2 : ℚ) ^ 231 ≤
      96 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 + 28 * (n : ℚ) / (2 : ℚ) ^ 256 := by
    have h1 : 8 * (n : ℚ) * (L : ℚ) / (2 : ℚ) ^ 256 ≤
        48 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
      have hm : (n : ℚ) * (L : ℚ) ≤ (n : ℚ) * ((max L 1 : Nat) : ℚ) :=
        mul_le_mul_of_nonneg_left hmaxL hn0
      have hnn1 : 0 ≤ (n : ℚ) * (L : ℚ) := mul_nonneg hn0 hL0
      norm_num at hm ⊢
      linarith
    have h2 : (n : ℚ) / (2 : ℚ) ^ 231 ≤
        48 * (n : ℚ) * ((max L 1 : Nat) : ℚ) / 2 ^ 190 := by
      have hm : (n : ℚ) ≤ (n : ℚ) * ((max L 1 : Nat) : ℚ) :=
        le_mul_of_one_le_right hn0 hmax1
      norm_num at hm ⊢
      linarith
    have h3 : (0 : ℚ) ≤ 28 * (n : ℚ) / (2 : ℚ) ^ 256 := by positivity
    linarith
  have hup_eq : uploadKeysExtra B n =
      B * (8 * (n : ℚ)) / (2 : ℚ) ^ 192 +
      (Nat.choose (8 * n) 2 : ℚ) / (2 : ℚ) ^ 192 +
      28 * (n : ℚ) / (2 : ℚ) ^ 256 := rfl
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ + _ ≤ W / 2 ^ 100
  linarith

/-- Corollary at `Qf = 136` (`one_tx::pack` + 688-byte prefix). -/
theorem arithmetic_pvfinal_pack (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    pvFinalUnroundedBound q k n p L packQueries ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  arithmetic_pvfinal_all q k n p L packQueries hn1 hn hL (by decide)

/-- Corollary at `Qf = 1247` (`one_tx::pack` + `one_tx::verify_unobserved` tight + 688-byte prefix). -/
theorem arithmetic_pvfinal_pack_verify (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    pvFinalUnroundedBound q k n p L packAndVerifyQueries ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  arithmetic_pvfinal_all q k n p L packAndVerifyQueries hn1 hn hL (by decide)

/-- Corollary at `Qf = 1526` (unconditional proved cap of emitted `pubFinishBytesWith`). -/
theorem arithmetic_pvfinal_pubFinish (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20) (hL : L ≤ 2 ^ 80) :
    pvFinalUnroundedBound q k n p L pubFinishQueries ≤ ((q + k + n + p : Nat) : ℚ) / 2 ^ 100 :=
  arithmetic_pvfinal_all q k n p L pubFinishQueries hn1 hn hL (by decide)

/-! ## Exact Rational Reference Evaluations (`Qf = 1526` and `Qf = 136`) -/

theorem exact_pvfinal_pubFinish_n1_q0_L0 :
    pvFinalUnroundedBound 0 0 1 0 0 pubFinishQueries < 1 / 2 ^ 106 := by
  unfold pvFinalUnroundedBound uploadFreshExtra pubFinishQueries
  rw [unroundedAllSlotsBound_post_eq, ManySpend.Quick.AllSlots.phase_cast_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra
  norm_num [Nat.choose]

theorem exact_pvfinal_pubFinish_n1_q0_L80 :
    pvFinalUnroundedBound 0 0 1 0 (2 ^ 80) pubFinishQueries < 1 / 2 ^ 106 := by
  unfold pvFinalUnroundedBound uploadFreshExtra pubFinishQueries
  rw [unroundedAllSlotsBound_post_eq, ManySpend.Quick.AllSlots.phase_cast_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra
  norm_num [Nat.choose]

theorem exact_pvfinal_pubFinish_n20_q0_L80 :
    pvFinalUnroundedBound 0 0 (2 ^ 20) 0 (2 ^ 80) pubFinishQueries < 1 / 2 ^ 86 := by
  unfold pvFinalUnroundedBound uploadFreshExtra pubFinishQueries
  rw [unroundedAllSlotsBound_post_eq, ManySpend.Quick.AllSlots.phase_cast_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra
  norm_num [Nat.choose_two_right]

end PvFinal
