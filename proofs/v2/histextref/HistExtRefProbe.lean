import histext.Checks

noncomputable section
namespace V2Model.B3.Hist.Referee
open V2Model.B3.Hist V2Model.B3.Together
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

local notation "N0" => (2^20 : ℕ)
local notation "Q0" => (2^96 : ℕ)
local notation "K0" => (2^40 : ℕ)
local notation "U0" => D1Route.Concrete.auxiliary

/-- Linear attack-work curve `min(1, v / 2^level)` matching REFEREE-JOINT and WORK.md
(contrast `birthday level v = min(1, (v / 2^level)^2)` used in `histext/Joint.lean`). -/
def linearCurve (level v : ℕ) : ℝ := min 1 ((v : ℝ) / 2^level)
def linearDesign (level : ℕ) : Costs :=
  ⟨linearCurve level, linearCurve level, linearCurve level⟩
def linearTreeCost (level t : ℕ) : ℝ :=
  linearCurve level (t+52) + (linearCurve level (t+6) + linearCurve level (t+3))

def linLimit (level extra : ℕ) (gap : ℝ) : ℝ :=
  D N0 Q0 + min 1 (error N0 Q0 + keyCost (N0+5*N0) N0 K0 (Q0+(U0+reserve)) 6 +
    searches (linearDesign level) (Q0+(U0+reserve)) + gap +
    linearTreeCost level (Q0+(extra+reserve)))

private theorem shifted_eq :
    Q0 + (U0 + reserve) = 468476125062759189902433764507648 := by decide

private theorem lin_val_lt (k : ℕ) (hk : k ≤ 52) :
    linearCurve 128 (Q0 + (U0 + reserve) + k) = ((Q0 + (U0 + reserve) + k : ℕ) : ℝ) / 2^128 := by
  apply min_eq_right
  rw [shifted_eq]
  have hle : ((468476125062759189902433764507648 + k : ℕ) : ℝ) ≤
      ((468476125062759189902433764507648 + 52 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
  have hcap : ((468476125062759189902433764507648 + 52 : ℕ) : ℝ) / 2^128 ≤ 1 := by norm_num
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans hcap

/-- Replacing `birthday 128` by `linearCurve 128` across all eight searches at
`t = Q + U + reserve` pushes `linLimit 128 U 0` strictly above `11 / 10^6`
(strictly below `113` work-normalised bits when divided by `Q = 2^96`). -/
theorem probe_linear128_hist_below_113_work_bits :
    (11 : ℝ) / 10^6 < linLimit 128 U0 0 := by
  have h4 := lin_val_lt 4 (by decide)
  have h6 := lin_val_lt 6 (by decide)
  have h3 := lin_val_lt 3 (by decide)
  have h52 := lin_val_lt 52 (by decide)
  have hsum : (11 : ℝ) / 10^6 <
      searches (linearDesign 128) (Q0 + (U0 + reserve)) +
        linearTreeCost 128 (Q0 + (U0 + reserve)) := by
    unfold searches linearDesign linearTreeCost; dsimp only
    rw [h4, h6, h3, h52, shifted_eq]
    norm_num
  have hlt1 : error N0 Q0 + keyCost (N0+5*N0) N0 K0 (Q0+(U0+reserve)) 6 +
      searches (linearDesign 128) (Q0+(U0+reserve)) + 0 +
      linearTreeCost 128 (Q0+(U0+reserve)) < 1 := by
    unfold searches linearDesign linearTreeCost; dsimp only
    rw [h4, h6, h3, h52, shifted_eq]
    have hA := Figures.recovery96
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p] at *
    linarith
  have hD : (0 : ℝ) ≤ D N0 Q0 := (sampling_nn N0).trans (sampling_le N0 Q0)
  have hA : (0 : ℝ) ≤ error N0 Q0 := by
    unfold error overhead; dsimp only
    have halg : (0 : ℝ) ≤ Work.algebra (Q0 + 1124*N0) := by
      unfold Work.algebra
      have hq : (0 : ℚ) ≤ V2.Sound.RO.factor * V2.Sound.readLimit := by
        unfold V2.Sound.RO.factor V2.Sound.readLimit V2.Sound.unit133; positivity
      exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hq)
    have hc : (0 : ℝ) ≤ Work.coupling N0 (Q0 + 1124*N0) := by unfold Work.coupling; positivity
    have hb : (0 : ℝ) ≤ Work.birthday (Q0 + 1124*N0) := by unfold Work.birthday; positivity
    have hm : (0 : ℝ) ≤ Work.marked (Q0 + 1124*N0) := by unfold Work.marked; positivity
    linarith [hD, halg, hc, hb, hm]
  have hK : (0 : ℝ) ≤ keyCost (N0+5*N0) N0 K0 (Q0+(U0+reserve)) 6 := by
    rw [shifted_eq]
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p]
  unfold linLimit
  rw [min_eq_right hlt1.le, add_zero]
  exact hsum.trans_le (by linarith [hD, hA, hK])

/-- The linear-128 bound exceeds HISTEXT.md's quadratic-128 illustration ceiling
`2.743 * 2^-37` by more than `550,000` times. -/
theorem probe_linear128_hist_refutes_illustration128 :
    (550000 : ℝ) * ((2743000000 : ℝ)/10^9/2^37) < linLimit 128 U0 0 :=
  lt_trans (by norm_num) probe_linear128_hist_below_113_work_bits

/-- At the shifted budget `t = Q + U + reserve + 6`, `birthday 155 t` remains strictly
below the ideal-permutation bound `saltCRBound t` (by a factor of `4.500000021`). -/
theorem probe_birthday155_below_saltCRBound_shifted :
    birthday 155 (Q0 + (U0 + reserve) + 6) < (saltCRBound (Q0 + (U0 + reserve) + 6) : ℝ) := by
  have hb : birthday 155 (Q0 + (U0 + reserve) + 6) ≤
      (((Q0 + (U0 + reserve) + 6 : ℕ) : ℝ) / 2^155)^2 := min_le_right _ _
  have hs : (((Q0 + (U0 + reserve) + 6 : ℕ) : ℝ) / 2^155)^2 <
      (saltCRBound (Q0 + (U0 + reserve) + 6) : ℝ) := by
    rw [shifted_eq]
    have hq : (((468476125062759189902433764507648 + 6 : ℕ) : ℚ) / 2^155)^2 <
        saltCRBound (468476125062759189902433764507648 + 6) := by
      rw [saltCRBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
      apply lt_min
      · norm_num
      · norm_num [pM]
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr hq
  exact hb.trans_lt hs

/-- Without sharing `indexByteTraceM` across `k = 2^40` submissions, indexing exceeds
the `2^128` clamp used in `capped`. -/
theorem probe_unshared_batch_exceeds_2_128 :
    2^128 < K0 * work (Q0 + 1124*N0) K0 := by decide

/-- Even with `v = extra = 0`, `5912 * Q` sits strictly below `reserve`, showing that
byte-trace indexing dominates the entire extraction-work charge. -/
theorem probe_indexing_dominates_reserve :
    5912 * (Q0 + 1124*N0) < reserve ∧
    5912 * (Q0 + 1124*N0) < work (Q0 + 1124*N0) K0 := by decide

/-- A proof header carrying the V2-PIN-5 magic `ASPIS5F5` fails the imported PIN-4
`V2.Cost3.checkMagicM` test (at byte 7: `0x35 ≠ 0x34`). -/
theorem probe_pin5_magic_rejected_by_cost3 :
    let pin5Hdr : V2.Sound.RO.Exchange.Bytes :=
      "ASPIS5F5".toUTF8.data.toList ++ [2] ++ List.replicate 7 0
    (V2.Cost3.checkMagicM pin5Hdr).val = false := by
  intro pin5Hdr
  have hne : ¬ ∀ k : Fin 16,
      pin5Hdr[k.val]?.getD 0 = V2.Cost3.magicPrefix[k.val]?.getD 0 := by
    intro hall
    have h7 := hall ⟨7, by decide⟩
    rw [wire.1] at h7
    exact absurd h7 (by decide)
  cases h : (V2.Cost3.checkMagicM pin5Hdr).val
  · rfl
  · exact (hne ((V2.Cost3.checkMagicM_val_eq_true pin5Hdr).mp h)).elim

#print axioms probe_linear128_hist_below_113_work_bits
#print axioms probe_linear128_hist_refutes_illustration128
#print axioms probe_birthday155_below_saltCRBound_shifted
#print axioms probe_unshared_batch_exceeds_2_128
#print axioms probe_indexing_dominates_reserve
#print axioms probe_pin5_magic_rejected_by_cost3
end V2Model.B3.Hist.Referee
