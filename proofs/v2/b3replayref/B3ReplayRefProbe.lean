import b3replay.Joint3Wired
import front.Fixture

/-!
# Adversarial referee probe for `B3REPLAY.md`

Checks the remaining gaps and degeneracy points across `LinkedExtract`,
`Pin5Air`, `Joint3Wired`, `ChainInstance`, `ChainFixture`, and `front.Fixture`
against V2-PIN-5 (`ASPIS5F5`, `138` links, `213` active rows, `occB3`).
-/

noncomputable section
namespace B3ReplayRefProbe
open V2Model V2Model.B3 V2Model.B3Replay V2Model.B3Replay.Joint3Wired
open V2Model.B3Witness V2Model.B3Witness.Chain V2Model.B3Witness.ChainFixture
open V2Model.B3.Joint3 V2Model.Redirect3 V2Model.FG
open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.Geom
open V2.Sound.RO V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Run
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

/-- 1. `extractFromAir` and `extractFromAirOpt` take `w : Witness M` and its
AIR validity proof `hw` as external arguments. The extracted `.wit` equals
`readRows a.pay.toStatement w` and is completely independent of `z : Exchange.Trace`
and `a.proof` (as well as `a.claims`, `a.counters`, `a.order`, `a.env`). -/
theorem probe_extractFromAir_wit_ignores_trace_and_proof
    {Q₁ Q₂ : ℕ} (z₁ z₂ : Exchange.Trace) (a₁ a₂ : Offer)
    (hpay : a₁.pay = a₂.pay)
    (hacc₁ : acceptsB3 Q₁ z₁ a₁) (hacc₂ : acceptsB3 Q₂ z₂ a₂)
    (w : Witness M)
    (hw₁ : Valid (baseB3 a₁.pay.toStatement v2Geometry) w)
    (hw₂ : Valid (baseB3 a₂.pay.toStatement v2Geometry) w) :
    (extractFromAir z₁ a₁ hacc₁ w hw₁).wit =
      V2Model.B3.readRows a₁.pay.toStatement w ∧
    (extractFromAir z₁ a₁ hacc₁ w hw₁).wit =
      (extractFromAir z₂ a₂ hacc₂ w hw₂).wit := by
  refine ⟨rfl, ?_⟩
  change V2Model.B3.readRows a₁.pay.toStatement w =
    V2Model.B3.readRows a₂.pay.toStatement w
  rw [hpay]

/-- Passing two valid Option B3 witnesses `w₁, w₂` with distinct `readRows`
into `extractFromAirOpt` on the exact same trace `tr` and proof `(offers i)`
returns two distinct `SpendEntryB3` values. Thus `extractFromAirOpt` returns
the caller-supplied witness rather than extracting one from the proof bytes. -/
theorem probe_extractFromAirOpt_returns_caller_witness
    (i : Fin 2) (w₁ w₂ : Witness M)
    (hw₁ : Valid (baseB3 (offers i).pay.toStatement v2Geometry) w₁)
    (hw₂ : Valid (baseB3 (offers i).pay.toStatement v2Geometry) w₂)
    (hne : V2Model.B3.readRows (offers i).pay.toStatement w₁ ≠
      V2Model.B3.readRows (offers i).pay.toStatement w₂) :
    extractFromAirOpt 2517 tr (offers i) w₁ ≠
      extractFromAirOpt 2517 tr (offers i) w₂ := by
  have hacc := replay_accepts_both i
  rw [extractFromAirOpt_eq_some hacc hw₁, extractFromAirOpt_eq_some hacc hw₂]
  intro eq
  exact hne (congrArg SpendEntryB3.wit (Option.some.inj eq))

section
attribute [local irreducible] Pin3.rows Pin3.sums Pin3.allZero
/-- 2. The three `Air` fields unused by `OrderedAccept` on `completeAirB3`
(`rows`, `sums`, `link`) still point to the PIN-3/PIN-4 definitions (`Pin3.rows`,
`Pin3.sums`, `Pin3.allZero`, carrying `139` links and sentinel row `1019`). -/
theorem probe_completeAirB3_unused_fields_are_pin3
    (s : Statement) (D : Geometry M F G) :
    (completeAirB3 s D).rows = Pin3.rows s ∧
    (completeAirB3 s D).sums = Pin3.sums ∧
    (completeAirB3 s D).link = Pin3.allZero s :=
  ⟨rfl, rfl, rfl⟩
end

/-- 3. `wired_pin5_joint3` leaves `gap : ℝ` completely unconstrained; at
`gap = 1` the `Joint3.limit` upper bound is at least `1` (vacuous) for every
parameter tuple. -/
theorem probe_joint3_gap_one_vacuous
    (level h n r k Q u m reserve : ℕ) :
    1 ≤ V2Model.B3.Joint3.limit level h n r k Q u m reserve 1 := by
  open V2Model.B3.Together V2Model.B3.Hist in
  unfold V2Model.B3.Joint3.limit
  have hD : (0 : ℝ) ≤ D n r := (sampling_nn n).trans (sampling_le n r)
  have hDQ : (0 : ℝ) ≤ D n Q := (sampling_nn n).trans (sampling_le n Q)
  have hA : (0 : ℝ) ≤ error n Q := add_nonneg hDQ (overhead_nn n Q)
  have hK : (0 : ℝ) ≤ keyCost (h + 5 * m) h k (Q + (u + reserve)) 6 := by
    unfold keyCost FG.Capacity.exclusions; positivity
  have hwc : ∀ l v, (0 : ℝ) ≤ V2Model.B3.Together.cappedWork l v := fun l v => by
    unfold V2Model.B3.Together.cappedWork V2Model.B3.Together.workCurve
    split_ifs <;> positivity
  have hcur : ∀ l v, (0 : ℝ) ≤ V2Model.B3.Together.workCurve l v := fun l v => by
    unfold V2Model.B3.Together.workCurve; positivity
  have hS : (0 : ℝ) ≤ V2Model.B3.Together.searches (V2Model.B3.Together.workDesign level) (Q + (u + reserve)) := by
    unfold V2Model.B3.Together.searches V2Model.B3.Together.workDesign; dsimp only
    linarith [hcur level (Q + (u + reserve) + 4), hcur level (Q + (u + reserve) + 6)]
  have hT : (0 : ℝ) ≤ V2Model.B3.Joint3.treeCostLinear level (Q + (u + reserve)) := by
    unfold V2Model.B3.Joint3.treeCostLinear
    exact add_nonneg (hwc _ _) (add_nonneg (hwc _ _) (hwc _ _))
  have hge1 : (1 : ℝ) ≤ error n Q + keyCost (h + 5 * m) h k (Q + (u + reserve)) 6 +
      V2Model.B3.Together.searches (V2Model.B3.Together.workDesign level) (Q + (u + reserve)) + 1 +
      V2Model.B3.Joint3.treeCostLinear level (Q + (u + reserve)) := by linarith
  rw [min_eq_left hge1]
  linarith

/-- 4. `V2Model.B3.GoodKey` is now genuinely non-trivial (rejects `zeroDigest24`),
while `front.Fixture.NG` / `NB` remain unchanged: `NB.slots` contains zero `.inr`
campaign slots and `x 1` is still unused. -/
theorem probe_goodKey_nontrivial_and_front_unchanged
    (x x' : Keys 2) (h0 : x 0 = x' 0) (v : View Unit) (i : Fin 2) :
    (∃ k : Keys 1, ¬ V2Model.B3.GoodKey k) ∧
    Sum.inr i ∉ V2Model.D1Route.Concrete.NB.slots x v ∧
    V2Model.D1Route.Concrete.NB.slots x v = V2Model.D1Route.Concrete.NB.slots x' v ∧
    V2Model.D1Route.Concrete.NG.wallet x = V2Model.D1Route.Concrete.NG.wallet x' := by
  refine ⟨V2Model.B3.goodKey_nontrivial (by decide : 0 < 1), ?_, ?_, ?_⟩
  · change Sum.inr i ∉
      (if x 0 = V2Model.D1Inst.Chain.keys 0 then
        [.inl V2Model.D1Route.ExternalCert.extSpend, .inl (V2Model.D1Inst.entry false)] else [])
    split <;> simp
  · simp [V2Model.D1Route.Concrete.NB, V2Model.D1Route.Concrete.nondegPool, h0]
  · funext _
    simp only [V2Model.D1Route.Concrete.NG, V2Model.D1Route.Concrete.nondegGame, h0]
    congr 1
    simp only [V2Model.D1Route.Concrete.offKeyReq, V2Model.D1Route.Concrete.offKeyPay, h0]

/-- 5. `coupleGame` still runs zero-change `Build.wData` (rejected by PIN-5
change guards), emits empty proof bytes, and remains distinct from `chainGame`. -/
theorem probe_coupleGame_still_zero_change_empty_proofs
    (x : Keys 1) (v : View (Fin 2)) (i : Fin 2) :
    coupleGame.wallet x i = Build.request (x 0) ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    ((plan coupleGame x).submit v i).proof = [] ∧
    coupleGame.inventory x v = [] ∧
    coupleGame.wallet x 0 ≠ chainGame.wallet x 0 := by
  refine ⟨rfl, Build.rejected (x 0), ?_, rfl, ?_⟩
  · fin_cases i <;> rfl
  · intro eq
    have ht := congrArg (fun p => p.data.transfer) eq
    exact Bool.false_ne_true ht

/-- 6. `fixtureGame` still runs zero-change `Build.wData`, takes external bytes
`b0, b1` independent of `Retry.real`, and `fixturePool.slots` ignores `b1`. -/
theorem probe_fixtureGame_still_zero_change_and_ignores_b1
    (b0 b1 b1' : Exchange.Bytes) (x : Keys 1) (v : View (Fin 2)) (i : Fin 2) :
    (fixtureGame b0 b1).wallet x i = Build.request (x 0) ∧
    ¬ Build.passesChange (Build.wTraceLog (x 0)) ∧
    ((plan (fixtureGame b0 b1) x).submit v i).proof = (if i = 0 then b0 else b1) ∧
    (fixturePool b0 b1).slots x v = (fixturePool b0 b1').slots x v :=
  ⟨rfl, Build.rejected (x 0), by fin_cases i <;> rfl, rfl⟩

/-- 7. `chainGame` itself remains unchanged: it accepts empty-proof offers,
`chainRecovery.recover` returns `none`, and `chainBook.ledger` ignores `sw`. -/
theorem probe_chainGame_unchanged
    (x : Chain.X) (v : View (Fin 2)) (sw1 sw2 : Live.Tape 2 2) (i : Fin 2) :
    chainGame.accept v.1 (offerOf (req0 x)) ∧
    (offerOf (req0 x)).proof = [] ∧
    chainRecovery.recover (plan chainGame x) sw1 i = none ∧
    chainBook.ledger (x, sw1) = chainBook.ledger (x, sw2) :=
  ⟨⟨x, Or.inl rfl⟩, rfl, rfl, rfl⟩

#print axioms probe_extractFromAir_wit_ignores_trace_and_proof
#print axioms probe_extractFromAirOpt_returns_caller_witness
#print axioms probe_completeAirB3_unused_fields_are_pin3
#print axioms probe_joint3_gap_one_vacuous
#print axioms probe_goodKey_nontrivial_and_front_unchanged
#print axioms probe_coupleGame_still_zero_change_empty_proofs
#print axioms probe_fixtureGame_still_zero_change_and_ignores_b1
#print axioms probe_chainGame_unchanged
end B3ReplayRefProbe
