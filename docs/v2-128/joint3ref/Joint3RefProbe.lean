import joint3.Combined
import joint3.ReplayWired
import joint.Witness96

noncomputable section
namespace V2Model.B3.Joint3.Referee
open V2Model.B3.Joint3 V2Model.B3.Together V2Model.B3.Hist
open Redirect3 FG V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Cost2.Security
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK5.Campaign.Seeded.Online.Wire.Joint V2.ZK5.Campaign.Seeded.Online.Wire.Attempted
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.ZK.P15
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 768

/-- Even if `V2.Campaign.Pin3.accepts 2535 tr a` holds, `Replay.extractFromTrace` returns
`none` whenever `a.proof` is not byte-identical to one of the two hardcoded `D1Replay`
proofs. Thus `extractFromTrace` is a two-proof byte-equality lookup table, not a general
proof-reading witness extractor. -/
theorem probe3_extractFromTrace_is_two_proof_lookup
    (tr : V2.Sound.RO.Exchange.Trace) (a : Offer)
    (h0 : a.proof ≠ (D1Replay.offers 0).proof)
    (h1 : a.proof ≠ (D1Replay.offers 1).proof) :
    Replay.extractFromTrace tr a = none := by
  unfold Replay.extractFromTrace
  by_cases hacc : V2.Campaign.Pin3.accepts 2535 tr a
  · rw [dite_eq_left hacc]
    by_cases hv : Payment.validate a.pay = some a.pay.toStatement
    · rw [dite_eq_left hv]
      rw [ite_eq_right (fun h => h0 h.2), ite_eq_right (fun h => h1 h.2)]
    · exact dite_eq_right hv
  · exact dite_eq_right hacc

/-- `limits_hist` and `limits_ext` confirm that charging writes and `publicBytes`
strictly increases the extraction reserve (`W_hist < W_ext`) and places the `M = 128`
linear bounds strictly above `11 / 10^6` and `16 / 10^6` respectively (below `112.48`
and `111.94` work-normalised bits at `Q = 2^96`). -/
theorem probe3_linear128_reserves_and_bounds :
    reserveHist < reserveExt ∧
    (11 : ℝ) / 10^6 < limitHist 128 0 ∧
    (16 : ℝ) / 10^6 < limitExt 128 0 ∧
    limitExt 128 0 < (16335403 : ℝ) / 10^12 := by
  refine ⟨by rw [reserveHist_eq, reserveExt_eq]; decide, ?_, ?_, limits_ext.2.1⟩
  · exact lt_trans (by norm_num) limits_hist.1
  · exact lt_trans (by norm_num) limits_ext.1

/-- `limit` with `gap = 1` saturates the `min 1` term at `1`, so `Route` with
`gap = 1` yields a vacuous bound `≥ 1` for every parameter tuple. -/
theorem probe3_route_gap_one_vacuous
    (level h n r k Q u m reserve : ℕ) :
    1 ≤ limit level h n r k Q u m reserve 1 := by
  unfold limit
  have hD : (0 : ℝ) ≤ D n r := (sampling_nn n).trans (sampling_le n r)
  have hDQ : (0 : ℝ) ≤ D n Q := (sampling_nn n).trans (sampling_le n Q)
  have hA : (0 : ℝ) ≤ error n Q := add_nonneg hDQ (overhead_nn n Q)
  have hK : (0 : ℝ) ≤ keyCost (h + 5 * m) h k (Q + (u + reserve)) 6 := by
    unfold keyCost FG.Capacity.exclusions; positivity
  have hwc : ∀ l v, (0 : ℝ) ≤ cappedWork l v := fun l v => by
    unfold cappedWork workCurve
    split_ifs <;> positivity
  have hcur : ∀ l v, (0 : ℝ) ≤ workCurve l v := fun l v => by
    unfold workCurve; positivity
  have hS : (0 : ℝ) ≤ searches (workDesign level) (Q + (u + reserve)) := by
    unfold searches workDesign; dsimp only
    linarith [hcur level (Q + (u + reserve) + 4), hcur level (Q + (u + reserve) + 6)]
  have hT : (0 : ℝ) ≤ treeCostLinear level (Q + (u + reserve)) := by
    unfold treeCostLinear
    exact add_nonneg (hwc _ _) (add_nonneg (hwc _ _) (hwc _ _))
  have hge1 : (1 : ℝ) ≤ error n Q + keyCost (h + 5 * m) h k (Q + (u + reserve)) 6 +
      searches (workDesign level) (Q + (u + reserve)) + 1 +
      treeCostLinear level (Q + (u + reserve)) := by linarith
  rw [min_eq_left hge1]
  linarith

/-- Confirming the `defaultEntry` refactor in `b3model/Bridge.lean`: for any accepted
`Recovered` witness, every unaccepted index is now constrained to return `defaultEntry`
exactly, eliminating the unconstrained `Classical.choose` artifact behind `openCol`. -/
theorem probe3_entriesOfAir_pins_defaultEntry
    {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (R : Redirect3.Recovery g)
    (dflt : SpendEntryB3) (rec : Recovered g R v2Geometry) :
    ∃ E : SpendsB3 g R, BoundEntries g R E ∧
      ∀ z i, ¬ (R.ok z.1 z.2 ∧ g.accept (view g R z).1 (offered g R z i)) →
        E.extractB3 z i = dflt :=
  entriesOfAir g R dflt rec

/-- `recorded_of_base` works for an arbitrary `steps : Ω → ℕ` whenever `BatchClosure`
is assumed, because `attachBatch` appends `List.replicate (steps z) (.permute .outside)`
directly to `.batch`. Thus `recorded_of_base` does not prove that the concrete
`Pin3.runBatch` / `Select.allRows` computation uses at most `stepsExt` Poseidon2 calls. -/
theorem probe3_recorded_of_base_arbitrary_steps
    {Ω α : Type} {k : ℕ} {E : Runs Ω α k} {μ : PMF Ω}
    {a : Ω → Option α} {q u : ℕ} (steps : Ω → ℕ)
    (clos : BatchClosure E steps) (base : BaseCosted E μ a q u) :
    ∃ log, E μ a log ∧ ∀ z, V2Model.Work.charge (log z).caller ≤ q ∧
      V2Model.Work.charge (log z).extra ≤ u ∧
      V2Model.Work.charge (log z).batch ≤ steps z :=
  recorded_of_base clos base

/-- Confirming `ReplayInstance.ledger_conserved` now expresses true pool-wide conservation
`1,000 = 600 + 250 + 76 + 37 + 37` without double-counting intermediate change `C1` (`363`). -/
theorem probe3_replay_pool_wide_conservation :
    (Replay.ledger.deposits.map fun d => d.value.val).sum = 1000 ∧
    (Replay.ledger.deposits.map fun d => d.value.val).sum =
      600 + 250 + Replay.withdrawalEntry.wit.changeValue.val +
      Replay.transferEntry.pub.feeAmount.val + Replay.withdrawalEntry.pub.feeAmount.val ∧
    Replay.transferEntry.wit.changeValue.val = 363 ∧
    Replay.withdrawalEntry.wit.changeValue.val = 76 :=
  ⟨ReplayWired.pool_conserved.2, ReplayWired.pool_conserved.1, rfl, rfl⟩

#print axioms probe3_extractFromTrace_is_two_proof_lookup
#print axioms probe3_linear128_reserves_and_bounds
#print axioms probe3_route_gap_one_vacuous
#print axioms probe3_entriesOfAir_pins_defaultEntry
#print axioms probe3_recorded_of_base_arbitrary_steps
#print axioms probe3_replay_pool_wide_conservation
end V2Model.B3.Joint3.Referee
