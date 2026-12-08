import R2LPAllArith

/-!
# FixChainArith — Exact Rational Unrounded Bound for Post-Processed Queries (`Qf ≤ 28,430,896`)

Proves Part (2) of the Audit 28 HIGH-2 fix: starting from the **unrounded** many-payments
all-slots bound `unroundedAllSlotsBound` of `privacy_many_payments_quick_real_allSlots`
(`R2LPAllCampaign.lean:245-251`), replacing `q` by `q + n * Qf` (for any post-processing
query cap `Qf ≤ 28430896`, in particular `Qf = 136` for `one_tx::pack` and `Qf = 1247` for
`one_tx::pack` + `one_tx::verify_unobserved`) STILL yields the exact unweakened headline
`((q + k + n + p : Nat) : ℚ) / 2^100` for all `q, k, p`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`.

Also evaluates the exact rational values at `(n, q, k, p, L) ∈ {(1,0,0,0,0), (1,0,0,0,2^80),
(2^20,0,0,0,0), (2^20,0,0,0,2^80)}` for `Qf = 136`.
-/

set_option autoImplicit false

namespace PTOP.R2L.FixChain

open ManySpend.CampOwn ManySpend.Quick.AllSlots

/-- Exact unrounded privacy bound from `privacy_many_payments_quick_real_allSlots_core`
(`R2LPAllCampaign.lean:245-251`) at parameters `(q, k, n, p)` and initial nonce-store length `L`. -/
def unroundedAllSlotsBound (q k n p L : Nat) : ℚ :=
  ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
    (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
    ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
    (ManySpend.CampOwn.footprintT 1111 ManySpend.Capacity.providerReadCap p
      (ManySpend.CampOwn.budget ManySpend.Capacity.providerReadCap q k n p)) +
    (n : ℚ) * ManySpend.Quick.AllSlots.allSlotsCallExtra (ManySpend.CampOwn.phase q k n p : ℚ)

/-- Exact symbolic expansion of `unroundedAllSlotsBound (q + n * Qf) k n p L`. -/
theorem unroundedAllSlotsBound_post_eq (q k n p L Qf : Nat) :
    unroundedAllSlotsBound (q + n * Qf) k n p L =
      ManySpend.CampOwn.bound (n : ℚ) ((n - 1 : Nat) : ℚ)
        ((q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ))
        ((q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28424653 + (Qf : ℚ)) * (n : ℚ) + 1)
        (L : ℚ) +
      (n : ℚ) * ManySpend.Quick.AllSlots.allSlotsCallExtra
        ((q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ)) := by
  unfold unroundedAllSlotsBound
  rw [ManySpend.CampOwn.exact_bound, ManySpend.Quick.AllSlots.phase_cast_eq]
  push_cast
  have hB :
      (q : ℚ) + (n : ℚ) * (Qf : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28423216 * (n : ℚ) =
      (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28423216 + (Qf : ℚ)) * (n : ℚ) := by ring
  have hT :
      (q : ℚ) + (n : ℚ) * (Qf : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28424653 * (n : ℚ) + 1 =
      (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + (28424653 + (Qf : ℚ)) * (n : ℚ) + 1 := by ring
  rw [hB, hT]

/-- Main post-processing arithmetic theorem: for every per-call post-processing query cap
`Qf ≤ 28430896` (the exact margin `56854112 - 28423216 = 56855550 - 28424654`), the
unrounded bound at `q + n * Qf` is STILL at most `((q + k + n + p : Nat) : ℚ) / 2^100`
for all `q, k, p`, `1 ≤ n ≤ 2^20`, and `L ≤ 2^80`. -/
theorem arithmetic_allSlots_post (q k n p L Qf : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) (hQf : Qf ≤ 28430896) :
    unroundedAllSlotsBound (q + n * Qf) k n p L ≤ ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  rw [unroundedAllSlotsBound_post_eq]
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ ≤ (ManySpend.CampOwn.work q k n p : ℚ) / 2^100
  have hW : (n : ℚ) ≤ ManySpend.CampOwn.work q k n p := by
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ ManySpend.CampOwn.work q k n p :=
    (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  have hQfQ : (Qf : ℚ) ≤ 28430896 := by exact_mod_cast hQf
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hn1Q : (1 : ℚ) ≤ n := by exact_mod_cast hn1
  apply ManySpend.Quick.AllSlots.bound_plus_extra_le _ _ _ _ _ _
    hn0 (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hL)
    hW hW1 (by positivity)
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) p]

/-- Exact `one_tx::pack` query count (`115` in `prepare_packed` + `21` in `final_sumcheck_rounds`;
`0` in `pack_nodes` and `frame_for_publication`). -/
def packQueries : Nat := 136

/-- Combined raw query count for `one_tx::pack` (`136`) plus `one_tx::verify_unobserved` (`1111`)
plus `frame_for_publication` (`0`) in `RealR1_publication::finish_publication`. -/
def packAndVerifyQueries : Nat := 1247

/-- Corollary for `one_tx::pack` + 688-byte prefix (`Qf = 136`): the unrounded bound at
`q + n * 136` is still at most `((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20`, `L ≤ 2^80`. -/
theorem arithmetic_allSlots_pack (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) :
    unroundedAllSlotsBound (q + n * packQueries) k n p L ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  arithmetic_allSlots_post q k n p L packQueries hn1 hn hL (by decide)

/-- Corollary for `one_tx::pack` + `one_tx::verify_unobserved` + 688-byte prefix (`Qf = 1247`):
still at most `((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20`, `L ≤ 2^80`. -/
theorem arithmetic_allSlots_pack_verify (q k n p L : Nat)
    (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) :
    unroundedAllSlotsBound (q + n * packAndVerifyQueries) k n p L ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 :=
  arithmetic_allSlots_post q k n p L packAndVerifyQueries hn1 hn hL (by decide)

/-! ## Exact Rational Evaluations at Audit 28 Reference Points (`Qf = 136`) -/

theorem exact_pack_n1_q0_L0 :
    unroundedAllSlotsBound (0 + 1 * packQueries) 0 1 0 0 =
      89202981357154756689606572717212134039807351 / 2^253 := by
  rw [unroundedAllSlotsBound_post_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra packQueries
  norm_num

theorem exact_pack_n1_q0_L80 :
    unroundedAllSlotsBound (0 + 1 * packQueries) 0 1 0 (2^80) =
      1159638750886624667483321049804333486326867319 / 2^253 := by
  rw [unroundedAllSlotsBound_post_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra packQueries
  norm_num

theorem exact_pack_n20_q0_L0 :
    unroundedAllSlotsBound (0 + 2^20 * packQueries) 0 (2^20) 0 0 =
      1338230778057647657108736494313427659 / 2^207 := by
  rw [unroundedAllSlotsBound_post_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra packQueries
  norm_num

theorem exact_pack_n20_q0_L80 :
    unroundedAllSlotsBound (0 + 2^20 * packQueries) 0 (2^20) 0 (2^80) =
      17288966727476638131954421217677562571 / 2^207 := by
  rw [unroundedAllSlotsBound_post_eq]
  unfold ManySpend.CampOwn.bound ManySpend.Quick.AllSlots.allSlotsCallExtra packQueries
  norm_num

#print axioms arithmetic_allSlots_post
#print axioms arithmetic_allSlots_pack
#print axioms arithmetic_allSlots_pack_verify
#print axioms exact_pack_n1_q0_L0
#print axioms exact_pack_n1_q0_L80
#print axioms exact_pack_n20_q0_L0
#print axioms exact_pack_n20_q0_L80

end PTOP.R2L.FixChain
