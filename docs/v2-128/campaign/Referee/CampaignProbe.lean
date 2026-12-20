import Checks
import Forward
import Priv.P16.SimSound
import Priv.P16.Binding

/-!
# Independent Referee Probes for `V2.Campaign` (`docs/v2-128/campaign/`)

Verifies:
1. Exact types of `V2.Campaign.sound` and `V2.Campaign.emitted` (no `BCH25_Theorem_4_6` premise).
2. Reconciliation with `P16`: `V2.Campaign.simulate` already yields the same `133.60`-bit
   work-normalised simulation-extractability redirect bound as `P16.redirect_destination`,
   and `overhead n Q` is strictly tighter than `simSoundBound n Q Q 0 0` for `Q > 0`.
3. Collapse of `remainder` (`Δ = 0`) whenever `game` covers `diverted`.
4. Unconditional `Δ = 0` (`< (6591/10000) * 2^-37`, `> 133.60` bits work-normalised) for
   witness-free redirected withdrawals (`wImpossibleAmount`), versus witness-preserving
   address/envelope redirects (`destination`, `payout`, `delivery`).
5. Same-nullifier redirect extraction: `diverted` on `redirects` deterministically yields an
   extracted `Valid (Payment.relation a.pay.toStatement v2Geometry)` witness with
   `a.pay.nullifier = wData.nullifier` and `SpendHolds a.pay w`.
6. Exact Lean numerical checks at `Q = 2^96, k = 2^40` (`budget < (6591/10000) * 2^-37`) and
   at the birthday ceiling `Q = 2^128` (`1 < overhead (2^20) (2^128)`).
-/

noncomputable section
namespace V2.Campaign.Referee

open V2.Campaign V2.Campaign.Checks V2.Cost2 V2.Cost2.Security V2.Sound.Geom V2.ZK.GeomLink
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.SimSound V2.SimSound.NonVacuity
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "e₀" => v2EquivF_comp

/-! ### 1. Main theorem type checks (no BCH hypothesis) -/

theorem probe_sound_type_no_bch
    {I V : Type} {n Q k : ℕ}
    (family : I → PublicPayment)
    (client : Client I V n Q)
    (submit : View I → Fin k → Offer)
    (target : I → Offer → Prop)
    (w : HonestData family)
    (active : I → ActiveFn)
    (honest : RealWitnesses e₀ family w active)
    (geom : ∀ i, (w i).1 = v2Geometry)
    (U h : ℕ)
    (game : Tape n Q → Prop)
    (poseidon : mass (simWorldLaw e₀ n Q) game ≤ (poseidonBound (work n Q k U) h : ℝ)) :
    let err := budget n Q k U h + remainder family client submit target game
    (mass (realView family client w) (lossEvent family client submit target w) ≤ min 1 err) ∧
    (mass (realView family client w) (fun v => ¬ explained family client submit w v) ≤
      min 1 (overhead n Q)) ∧
    (∀ P : View I → Prop, mass (realView family client w) P ≤
      mass (simWorldLaw e₀ n Q) (fun sw => P (seen family client sw) ∧
        batchOK family client k sw ∧ ¬ redirect (Q := Q) family submit target (seen family client sw)) +
        err) :=
  V2.Campaign.sound family client submit target w active honest geom U h game poseidon

theorem probe_emitted_type_no_bch
    (res : V2.Refine.Fwd8.ExactReservations) (u : Exchange.User) (k Q : ℕ) :
    prob (V2.Sound.event fun y => emittedFailure k Q (byteRun u Q [] y)) ≤
      Q * (factor * readLimit) + J Q :=
  V2.Campaign.emitted res u k Q

/-! ### 2. Reconciliation with P16 simulation soundness -/

/-- `V2.Campaign.overhead n Q` is strictly tighter than `P16`'s `simSoundBound n Q Q 0 0`
whenever `Q > 0`, because `clean_separated` eliminates `P16`'s duplicate `(Q + 1124n)^2 / 2^256`
pure-oracle collision term. -/
theorem probe_overhead_lt_p16_simSoundBound (n Q : ℕ) (hQ : 0 < Q) :
    overhead n Q < simSoundBound n Q Q 0 0 := by
  unfold overhead oracleCost simSoundBound
  have hpos : (0 : ℝ) < ((Q : ℝ) + 1124 * (n : ℝ)) ^ 2 / (radix : ℝ) := by
    have hq : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hrad : (0 : ℝ) < (radix : ℝ) := by unfold radix; positivity
    positivity
  linarith

/-- `V2.Campaign.simulate` already reproduces `P16`'s `133.60`-bit work-normalised
simulation-extractability bound for destination redirects on the concrete V2 withdrawal
and adaptive client from `Checks.lean`. -/
theorem probe_simulate_redirect_133_60_bits
    (more : Exchange.Bytes → Client Unit Bool (2 ^ 20 - 2) (2 ^ 96 - 4))
    (submit : View Unit → Fin (2 ^ 20) → Offer) :
    let t : Client Unit Bool (2 ^ 20) (2 ^ 96) := adaptive (2 ^ 96 - 4) more
    mass (realView wFamily t data) (redirect (Q := 2 ^ 96) wFamily submit redirects) ≤
      mass (simWorldLaw e₀ (2 ^ 20) (2 ^ 96)) (diverted wFamily t submit redirects) +
        overhead (2 ^ 20) (2 ^ 96) ∧
    overhead (2 ^ 20) (2 ^ 96) < (6591 / 10000 : ℝ) * dy 37 := by
  intro t
  refine ⟨?_, ?_⟩
  · have h := V2.Campaign.simulate wFamily t (2 ^ 20) data wActOf honest
      (redirect (Q := 2 ^ 96) wFamily submit redirects)
    have hcomm : (fun sw => redirect (Q := 2 ^ 96) wFamily submit redirects (seen wFamily t sw) ∧
        batchOK wFamily t (2 ^ 20) sw) = diverted wFamily t submit redirects := by
      funext sw; exact propext and_comm
    simpa only [hcomm] using h
  · apply lt_of_le_of_lt _ p0_simSoundBound_lt.1
    refine le_trans ?_ (simSoundBound_mono le_rfl (by unfold p0R; omega : 2 ^ 96 ≤ p0R)
      le_rfl (Nat.zero_le _) le_rfl)
    exact (probe_overhead_lt_p16_simSoundBound (2 ^ 20) (2 ^ 96) (by positivity)).le

/-! ### 3. Collapse of `remainder` (`Δ = 0`) when `game` covers `diverted` -/

theorem probe_remainder_zero_of_subset
    {I V : Type} {n Q k : ℕ}
    (family : I → PublicPayment)
    (client : Client I V n Q)
    (submit : View I → Fin k → Offer)
    (target : I → Offer → Prop)
    (game : Tape n Q → Prop)
    (hcov : ∀ sw, diverted family client submit target sw → game sw) :
    remainder family client submit target game = 0 := by
  unfold remainder
  have hfalse : (fun sw => diverted family client submit target sw ∧ ¬ game sw) =
      fun _ => False := by
    funext sw
    exact propext ⟨fun ⟨hd, hng⟩ => hng (hcov sw hd), False.elim⟩
  rw [hfalse]
  simp [mass, yes, PMF.map_apply]

theorem probe_sound_zero_remainder
    {I V : Type} {n Q k : ℕ}
    (family : I → PublicPayment)
    (client : Client I V n Q)
    (submit : View I → Fin k → Offer)
    (target : I → Offer → Prop)
    (w : HonestData family)
    (active : I → ActiveFn)
    (honest : RealWitnesses e₀ family w active)
    (geom : ∀ i, (w i).1 = v2Geometry)
    (U h : ℕ)
    (game : Tape n Q → Prop)
    (hcov : ∀ sw, diverted family client submit target sw → game sw)
    (poseidon : mass (simWorldLaw e₀ n Q) game ≤ (poseidonBound (work n Q k U) h : ℝ)) :
    mass (realView family client w) (lossEvent family client submit target w) ≤
      min 1 (budget n Q k U h) := by
  have hs := V2.Campaign.sound family client submit target w active honest geom U h game poseidon
  have hz := probe_remainder_zero_of_subset family client submit target game hcov
  simpa only [hz, add_zero] using hs.1

/-! ### 4. Witness-free vs witness-preserving redirects -/

/-- Genuine valid withdrawal (`amount = 2^30 - 1`, `fee = 37`) that admits NO valid
`Payment.relation` witness because `amount + fee = 2^30 + 36 ≥ 2^30 > input`. -/
def wImpossibleAmount : Payment.Public :=
  { wData with amount := ⟨2 ^ 30 - 1, by decide⟩ }

theorem probe_wImpossibleAmount_validPublic : Payment.validPublic wImpossibleAmount := by
  obtain ⟨⟨p, d, f, fp, wd⟩, tr, ct, ct'⟩ := wData_validPublic
  refine ⟨⟨p, d, f, fp, fun hf => ?_⟩, tr, ct, ct'⟩
  refine ⟨by decide, by decide, (wd hf).2.2⟩

theorem probe_wImpossibleAmount_fresh :
    publicBytes wImpossibleAmount wPublic.envelope ≠ publicBytes wData wPublic.envelope := by
  apply publicBytes_ne_of_amount_ne rfl
  intro h
  exact absurd (congrArg ZMod.val h) (by decide)

theorem probe_wImpossibleAmount_no_witness :
    ¬ ∃ y, Valid (Payment.relation wImpossibleAmount.toStatement v2Geometry) y := by
  rintro ⟨y, hy⟩
  have hval : Payment.validate wImpossibleAmount = some wImpossibleAmount.toStatement :=
    (Payment.validated wImpossibleAmount _).mpr ⟨probe_wImpossibleAmount_validPublic, rfl⟩
  obtain ⟨input, paid, change, hinput, _, _, _, _, _, hwd, hbal⟩ :=
    Payment.spend v2Geometry y wImpossibleAmount hval hy
  have hpaid : paid = wImpossibleAmount.toStatement.amount := (hwd rfl).1
  have hpaid_val : paid.val = 2 ^ 30 - 1 := by
    rw [hpaid]; rfl
  have hfee_val : wImpossibleAmount.toStatement.fee.val = 37 := rfl
  omega

/-- For witness-free redirected statements, `diverted` is empty and `remainder = 0`
unconditionally (with NO Poseidon2 assumption needed), yielding `< (6591/10000) * 2^-37`
directly from `overhead` (`> 133.60` bits work-normalised). -/
theorem probe_witnessFree_redirect_unconditional
    (more : Exchange.Bytes → Client Unit Bool (2 ^ 20 - 2) (2 ^ 96 - 4))
    (submit : View Unit → Fin (2 ^ 20) → Offer) :
    let t : Client Unit Bool (2 ^ 20) (2 ^ 96) := adaptive (2 ^ 96 - 4) more
    let target : Unit → Offer → Prop := fun _ a => a.pay = wImpossibleAmount
    remainder wFamily t submit target (fun _ => False) = 0 ∧
    mass (realView wFamily t data) (lossEvent wFamily t submit target data) <
      (6591 / 10000 : ℝ) * dy 37 := by
  intro t target
  have hnoDiv : ∀ sw, ¬ diverted wFamily t submit target sw := by
    intro sw ⟨hbok, i, hacc, hfr, _, _, htar⟩
    have hrec := hbok 1 (by decide) (fun _ => submit (seen wFamily t sw) i)
      (fun _ => ⟨hfr, hacc⟩)
    obtain ⟨_, w, _, hw, _⟩ := hrec.1 0
    rw [htar] at hw
    exact probe_wImpossibleAmount_no_witness ⟨w, hw⟩
  have hz : remainder wFamily t submit target (fun _ => False) = 0 :=
    probe_remainder_zero_of_subset wFamily t submit target (fun _ => False)
      (fun sw hd => (hnoDiv sw hd).elim)
  refine ⟨hz, ?_⟩
  have hsim := V2.Campaign.simulate wFamily t (2 ^ 20) data wActOf honest
    (lossEvent wFamily t submit target data)
  have hzero : mass (simWorldLaw e₀ (2 ^ 20) (2 ^ 96))
      (fun sw => lossEvent wFamily t submit target data (seen wFamily t sw) ∧
        batchOK wFamily t (2 ^ 20) sw) ≤ 0 := by
    have hsub : mass (simWorldLaw e₀ (2 ^ 20) (2 ^ 96))
        (fun sw => lossEvent wFamily t submit target data (seen wFamily t sw) ∧
          batchOK wFamily t (2 ^ 20) sw) ≤
        mass (simWorldLaw e₀ (2 ^ 20) (2 ^ 96)) (fun _ => False) := by
      unfold mass yes
      apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      rw [PMF.map_apply, PMF.map_apply]
      apply tsum_le_tsum
      intro sw
      by_cases hnz : simWorldLaw e₀ (2 ^ 20) (2 ^ 96) sw = 0
      · simp; exact fun _ _ => hnz
      · have hnot : ¬ (lossEvent wFamily t submit target data (seen wFamily t sw) ∧
            batchOK wFamily t (2 ^ 20) sw) := by
          rintro ⟨hloss, hbok⟩
          have hred : redirect (Q := 2 ^ 96) wFamily submit target (seen wFamily t sw) :=
            hloss.resolve_left fun no => no ⟨replayValid wFamily submit data (fun _ => rfl) _,
              sw, hnz, rfl, hbok⟩
          exact hnoDiv sw ⟨hbok, hred⟩
        simp; exact fun hl hb => (hnot ⟨hl, hb⟩).elim
    have hf0 : mass (simWorldLaw e₀ (2 ^ 20) (2 ^ 96)) (fun _ => False) = 0 := by
      simp [mass, yes, PMF.map_apply]
    linarith
  have hover : overhead (2 ^ 20) (2 ^ 96) < (6591 / 10000 : ℝ) * dy 37 :=
    (probe_simulate_redirect_133_60_bits more submit).2
  exact lt_of_le_of_lt (hsim.trans ((add_le_add_left hzero (overhead (2 ^ 20) (2 ^ 96))).trans_eq
    (zero_add _))) hover

/-! ### 5. Envelope/address redirects preserve `wTraceLog` -/

theorem probe_envelope_redirects_preserve_witness :
    (Payment.validPublic wRedirectDest ∧
      publicBytes wRedirectDest wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
      Valid (Payment.relation wRedirectDest.toStatement v2Geometry) wTraceLog) ∧
    (Payment.validPublic wRedirectPayout ∧
      publicBytes wRedirectPayout wPublic.envelope ≠ publicBytes wData wPublic.envelope ∧
      Valid (Payment.relation wRedirectPayout.toStatement v2Geometry) wTraceLog) ∧
    (publicBytes wData wRedirectDelivery ≠ publicBytes wData wPublic.envelope ∧
      Valid (Payment.relation wData.toStatement v2Geometry) wTraceLog) := by
  refine ⟨redirectWithWitness, ⟨?_, wRedirect_publicBytes_ne.2.1, wTraceLog_valid_v2⟩,
    ⟨wRedirect_publicBytes_ne.2.2.2.2.2.2, wTraceLog_valid_v2⟩⟩
  obtain ⟨⟨p, d, f, fp, wd⟩, tr, ct, ct'⟩ := wData_validPublic
  have nz : wAddrTwo ≠ 0 := by
    intro h; exact absurd (congrArg Fin.val (congrFun h 0)) (by decide)
  exact ⟨⟨p, d, f, ⟨fun hf => absurd (congrArg ZMod.val hf) (by decide), fun h => absurd h nz⟩, wd⟩,
    tr, ct, ct'⟩

/-! ### 6. Same-nullifier redirect extraction -/

/-- Whenever `diverted` holds for `redirects` (same nullifier, changed destination),
`runBatch` deterministically extracts a valid spend witness whose public statement
carries the exact honest nullifier `wData.nullifier`. -/
theorem probe_same_nullifier_redirect_extracts_witness
    {V : Type} {n Q k : ℕ}
    (client : Client Unit V n Q)
    (submit : View Unit → Fin k → Offer)
    (sw : Tape n Q)
    (hdiv : diverted wFamily client submit redirects sw) :
    ∃ i : Fin k,
      let a := submit (seen wFamily client sw) i
      a.pay.nullifier = wData.nullifier ∧
      a.pay.destination ≠ wData.destination ∧
      ∃ w, (runBatch (sim wFamily client sw).tr_pure_final (fun _ : Fin 1 => a)).val 0 = some w ∧
        Valid (Payment.relation a.pay.toStatement v2Geometry) w ∧
        SpendHolds a.pay w := by
  obtain ⟨hbok, i, hacc, hfr, _, _, hnull, hdest⟩ := hdiv
  have hk : 1 ≤ k := by have := i.isLt; omega
  have hrec := hbok 1 hk (fun _ => submit (seen wFamily client sw) i) (fun _ => ⟨hfr, hacc⟩)
  obtain ⟨_, w, hrun, hval, hsp⟩ := hrec.1 0
  exact ⟨i, hnull, hdest, w, hrun, hval, hsp⟩

/-! ### 7. Numerical probes at `k = 2^40` and birthday ceiling `Q = 2^128` -/

set_option exponentiation.threshold 512 in
theorem probe_k40_budget_lt_dy37 :
    V2.Campaign.budget (2 ^ 20) (2 ^ 96) (2 ^ 40) (3840 * 2 ^ 96) (2 ^ 20) < dy 37 := by
  have h₁ : overhead (2 ^ 20) (2 ^ 96) < (6591 / 10000 : ℝ) * dy 37 := by
    apply lt_of_le_of_lt _ p0_simSoundBound_lt.1
    refine le_trans ?_ (simSoundBound_mono le_rfl (by unfold p0R; omega : 2 ^ 96 ≤ p0R)
      le_rfl (Nat.zero_le _) le_rfl)
    exact (probe_overhead_lt_p16_simSoundBound (2 ^ 20) (2 ^ 96) (by positivity)).le
  let t := work (2 ^ 20) (2 ^ 96) (2 ^ 40) (3840 * 2 ^ 96)
  have h₂ : poseidonBound t (2 ^ 20) < (1 : ℚ) / 2 ^ 88 := by
    refine lt_of_le_of_lt (poseidonBound_le_simple t _ ?_) ?_ <;> norm_num [t, work]
  have h₃ : (poseidonBound t (2 ^ 20) : ℝ) < dy 88 := by
    unfold dy
    simpa only [Rat.cast_inv, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div] using
      (Rat.cast_lt (K := ℝ)).mpr h₂
  apply lt_trans (add_lt_add h₁ h₃)
  norm_num [dy]

private def dummyClient : (n Q : ℕ) → Client Unit Unit n Q
  | 0, 0 => .done (PMF.pure ())
  | n + 1, Q => .pay () fun _ => dummyClient n Q
  | 0, Q + 1 => .ask [] fun _ => dummyClient 0 Q

set_option exponentiation.threshold 512 in
theorem probe_Q128_overhead_gt_one :
    (1 : ℝ) < overhead (2 ^ 20) (2 ^ 128) := by
  unfold overhead oracleCost
  have hcl := Joint.campaignPrivacy e₀ wFamily data wActOf
    (dummyClient (2 ^ 20) (2 ^ 128)) (2 ^ 128) 0 0 (by omega) honest
  have hpriv : (0 : ℝ) ≤ Joint.campaignBound (2 ^ 20) (2 ^ 128) 0 0 :=
    le_trans (abs_nonneg _) (hcl (fun _ => PMF.pure true))
  have hcoup : (0 : ℝ) ≤ 1369 * ((2 ^ 20 : ℕ) : ℝ) *
      (((2 ^ 128 : ℕ) : ℝ) + 1124 * ((2 ^ 20 : ℕ) : ℝ)) / (radix : ℝ) := by positivity
  have hstark : (0 : ℝ) ≤ (((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℝ) *
      ((factor * readLimit : ℚ) : ℝ)) := by
    have hf : (0 : ℚ) ≤ factor := le_max_of_le_left (le_max_of_le_left zero_le_one)
    have hr : (0 : ℚ) ≤ readLimit := by unfold readLimit unit133; positivity
    exact mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr (mul_nonneg hf hr))
  have hJ : (1 : ℚ) < J (2 ^ 128 + 1124 * 2 ^ 20) := by
    unfold J
    have hs : (2 : ℚ) ^ 128 ≤ ((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℚ) := by
      push_cast; linarith [show (0 : ℚ) ≤ 1124 * 2 ^ 20 by positivity]
    have hsq : ((2 : ℚ) ^ 256) <
        ((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℚ) * (((2 ^ 128 + 1124 * 2 ^ 20 : ℕ) : ℚ) + 1) := by
      have h256 : (2 : ℚ) ^ 256 = (2 : ℚ) ^ 128 * (2 : ℚ) ^ 128 := by rw [← pow_add]
      rw [h256]
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ 128 by positivity]
    rw [one_lt_div (by positivity)]
    have hch : (0 : ℚ) ≤ (((2 ^ 128 + 1124 * 2 ^ 20).choose 2 : ℕ) : ℚ) := Nat.cast_nonneg _
    linarith
  have hJR : (1 : ℝ) < ((J (2 ^ 128 + 1124 * 2 ^ 20) : ℚ) : ℝ) := by exact_mod_cast hJ
  exact lt_add_of_nonneg_of_lt (add_nonneg hpriv hcoup) (lt_add_of_nonneg_of_lt hstark hJR)

#print axioms probe_sound_type_no_bch
#print axioms probe_emitted_type_no_bch
#print axioms probe_overhead_lt_p16_simSoundBound
#print axioms probe_simulate_redirect_133_60_bits
#print axioms probe_remainder_zero_of_subset
#print axioms probe_sound_zero_remainder
#print axioms probe_wImpossibleAmount_validPublic
#print axioms probe_wImpossibleAmount_fresh
#print axioms probe_wImpossibleAmount_no_witness
#print axioms probe_witnessFree_redirect_unconditional
#print axioms probe_envelope_redirects_preserve_witness
#print axioms probe_same_nullifier_redirect_extracts_witness
#print axioms probe_k40_budget_lt_dy37
#print axioms probe_Q128_overhead_gt_one
end V2.Campaign.Referee
