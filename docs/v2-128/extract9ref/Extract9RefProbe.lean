import extract9.Preimage
import extract9.Joint
import extract9.Figures
import extract9.Chain
import extract9.Events

/-!
# Independent adversarial referee probe for `EXTRACT9.md`

Checks:
1. `OwnerPreD1` is strictly FALSE under an unmetered execution relation `E = fun _ _ => True`
   (even for `h = 1, n = 0, r = 0, k = 1, m = 0, t = 1` and any `level ≥ 2`), showing that
   all hardness resides in the unformalised work/row enforcement of parameter `E`.
2. `FG.Capacity.exclusions d (t - d) = 2 * d * t + 1` exactly for `d ≤ t`.
3. `Extract9.paid` still equates `(log z).bill.batch` to `Joint3.operational`, which equals
   `Pin3.runBatch(...).cost.total` (excluding `memWrite` and `publicBytes` serialisation from
   `CostM`, though bounded above by `workExt`).
4. `Extract9.Chain` reproduces the exact PIN-5 `owner`, `nf`, `d1`, and Option B3
   `pairHash true` / `pairHash false` disclosures, uses `acceptsB3 2517`, and is scoped to
   one concrete `h = 1` deposit-transfer-withdrawal fixture with placeholder envelope and
   empty plaintext `[]`.
5. `expose` provides `d1 false` directly in `Interface.output`, whereas `Disclosure.reply`
   only discloses `d1 true` on transfers (`b = true`).
6. Strict lower bounds on `Extract9.Figures.fresh` and `Extract9.Figures.total` at
   `M = 128` and `M = 155`, confirming the reported upper bounds are tight to every displayed
   decimal digit.
-/

noncomputable section
namespace Extract9RefProbe
open V2Model V2Model.Extract9 V2Model.B3 V2Model.B3.Joint3 V2Model.B3.Hist V2Model.B3.Together
open V2Model.Redirect3 V2Model.FG V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2
open V2.Sound.Geom V2.Funds.UtxoConservation24 V2.Funds.BoundedCollision
open V2.ZK3 V2.ZK3.Campaign.Seeded.Online.Wire
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- 1. Under the unconstrained execution relation `fun _ _ => True`, `OwnerPreD1` is false
for every `level ≥ 2` (at `h = 1, n = 0, r = 0, k = 1, m = 0, t = 1`, where
`(t+k)/2^level = 2/2^level ≤ 1/2`). -/
theorem probe_ownerPreD1_false_unmetered (level : ℕ) (hlev : 2 ≤ level) :
    ¬ OwnerPreD1 (h := 1) (n := 0) (r := 0) (k := 1) (fun _ _ => True) level := by
  intro pre
  let inv : Interface 1 → Live.Tape 0 0 → Fin 1 → Option Key := fun p _ _ =>
    if hx : ∃ y : Key, owner y = p.pk 0 then some (Classical.choose hx) else none
  let zeroLog : Sample 1 0 0 → Record 1 := fun _ => ⟨0, ⟨[], [], []⟩⟩
  have hbound := pre inv zeroLog 0 1 trivial (by omega) (fun _ _ => by
    refine ⟨le_rfl, ?_⟩
    simp [zeroLog, Work.Receipt.total, Work.charge])
  have hwin : ∀ z : Sample 1 0 0, GoodKey z.1 → preimage inv z := by
    intro z _
    have hx : ∃ y : Key, owner y = (expose z.1).pk 0 := ⟨z.1 0, rfl⟩
    refine ⟨0, Classical.choose hx, ?_, 0, Classical.choose_spec hx⟩
    simp only [inv, dite_eq_left hx]
  have hmass_eq : mass (Live.simTapeJoint (Extract7.keys 1) 0 0)
      (fun z => GoodKey z.1 ∧ preimage inv z) =
      mass (Live.simTapeJoint (Extract7.keys 1) 0 0) (fun z => GoodKey z.1) := by
    apply congrArg (fun f : Sample 1 0 0 → Bool =>
      ((Live.simTapeJoint (Extract7.keys 1) 0 0).map f true).toReal)
    funext z
    by_cases ok : GoodKey z.1
    · simp [ok, hwin z ok]
    · simp [ok]
  have hcomp : mass (Live.simTapeJoint (Extract7.keys 1) 0 0) (fun z => GoodKey z.1) =
      1 - mass (Live.simTapeJoint (Extract7.keys 1) 0 0) (fun z => ¬ GoodKey z.1) := by
    set μ := Live.simTapeJoint (Extract7.keys 1) 0 0
    have hsplit : mass μ (fun z => GoodKey z.1) + mass μ (fun z => ¬ GoodKey z.1) = 1 := by
      unfold V2.Campaign.mass V2.ZK.yes
      rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
      refine (congrArg ENNReal.toReal ?_).trans ENNReal.toReal_one
      rw [PMF.map_apply, PMF.map_apply, ← tsum_add]
      refine (tsum_congr fun z => ?_).trans μ.tsum_coe
      by_cases ok : GoodKey z.1 <;> simp [ok]
    linarith
  have hneg : mass (Live.simTapeJoint (Extract7.keys 1) 0 0) (fun z => ¬ GoodKey z.1) ≤
      1 / (V2.Sound.p : ℝ)^10 := by
    have fst (A B : Type) (a : PMF A) (b : PMF B) (p : A → Prop) :
        mass (a.bind fun x => b.map (Prod.mk x)) (fun z => p z.1) = mass a p := by
      unfold V2.Campaign.mass
      rw [PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def]
      congr 1
      rw [← PMF.bind_pure_comp]
      apply congrArg (PMF.bind a)
      funext x
      exact PMF.map_const b (decide (p x))
    have hdu : mass (Extract7.keys 1) (fun x => ¬ GoodKey x) ≤ 1 / (V2.Sound.p : ℝ)^10 := by
      have h := delta_uniform 1
      unfold D1Route.sentinelAbortMass at h
      convert h using 1
      · unfold Extract7.keys V2.Campaign.mass V2.ZK.yes
        congr 1
      · norm_num
    exact (fst _ _ (Extract7.keys 1) (simWorldLaw v2EquivF_comp 0 0)
      (fun x => ¬ GoodKey x)).trans_le hdu
  have hlo : 1 - 1 / (V2.Sound.p : ℝ)^10 ≤
      keyCost (1 + 5 * 0) 1 1 1 6 + cappedWork level (1 + 1) := by
    rw [hmass_eq, hcomp] at hbound
    exact (by linarith : 1 - 1 / (V2.Sound.p : ℝ)^10 ≤ _).trans (hbound.trans (min_le_right _ _))
  have hcw : cappedWork level (1 + 1) ≤ (1 : ℝ) / 2 := by
    unfold cappedWork workCurve
    rw [ite_eq_left (by norm_num : 1 + 1 < 2^128)]
    refine (min_le_right _ _).trans ?_
    have hp : (2 : ℝ)^2 ≤ (2 : ℝ)^level := pow_le_pow_right₀ (by norm_num) hlev
    calc ((1 + 1 : ℕ) : ℝ) / (2 : ℝ)^level = 2 / (2 : ℝ)^level := by norm_num
      _ ≤ 2 / (2 : ℝ)^2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hp
      _ = 1 / 2 := by norm_num
  have hkey : keyCost (1 + 5 * 0) 1 1 1 6 < 1 / 4 := by
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p]
  have hp10 : 1 / (V2.Sound.p : ℝ)^10 < 1 / 4 := by
    norm_num [V2.Sound.p]
  linarith

/-- 2. Exact algebraic identity for `FG.Capacity.exclusions` used in `OwnerPreD1`. -/
theorem probe_exclusions_exact (d t : ℕ) (hle : d ≤ t) :
    FG.Capacity.exclusions d (t - d) = 2 * d * t + 1 := by
  unfold FG.Capacity.exclusions
  zify [hle]
  ring

/-- 3. `Extract9.paid` pins `(log z).bill.batch` to `Joint3.operational`, which equals
`Pin3.runBatch(...).cost.total` (excluding `memWrite` and `publicBytes` serialisation from
`CostM`, although `workExt` upper-bounds both). -/
theorem probe_extract9_operational_excludes_ext {I V : Type} {h n r k : ℕ}
    (g : Game d1 I V h n r k) (send : Submit g)
    (P : ReplayLog (I × Option V) V n r k) (z : Sample h n r) :
    let b := plan (extended g send) z.1
    operational (extended g send) P z =
      (V2.Campaign.Pin3.runBatch (P.trace b z.2) (b.submit (P.observe b z.2))).cost.total :=
  rfl

/-- 4. `Extract9.Chain` reproduces the exact PIN-5 Option B3 pair-leaf hashes, nullifiers,
and D1 outputs, uses `acceptsB3 2517`, and is scoped to a single `h = 1` deposit-transfer-
withdrawal fixture with empty plaintext and a placeholder envelope. -/
theorem probe_chain_scope_and_pin5_ops {V : Type} {n r k : ℕ}
    (client : (PublicPayment × PublicPayment) → Dialogue (Fin 2) V n r)
    (submit : (PublicPayment × PublicPayment) → View (Fin 2) → List Disclosure → Fin k → Offer)
    (limit : n ≤ 2^20) (p : Interface 1) :
    Chain.first p = pairHash true (Chain.recipient p) (Chain.change p) ∧
    Chain.second p = pairHash false (Chain.nextChange p) zeroDigest24 ∧
    (Chain.transfer p).nullifier = p.serial 0 V2Model.B3Witness.Chain.salt0 ∧
    (Chain.withdrawal p).nullifier = p.serial 0 (p.output 0 V2Model.B3Witness.Chain.salt0 false) ∧
    (Chain.transfer p).asset = 77 ∧
    (Chain.transfer p).fee = 37 ∧
    (Chain.withdrawal p).asset = 77 ∧
    (Chain.withdrawal p).fee = 37 ∧
    (Chain.game client submit limit).accept = B3Replay.acceptsB3 2517 ∧
    (∀ i, (Chain.wallet client submit limit).text p i = []) ∧
    (∀ d, V2.Sound.IOP.Payment.validPublic d →
      (Chain.wrap d).envelope = ⟨1, fun _ => 187⟩ ∧
      (Chain.wrap d).fingerprints = fun _ => 0) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  intro d hd
  simp only [Chain.wrap, dite_eq_left hd, and_self]

/-- 5. `expose` exposes `d1 false` (change salt) directly via `Interface.output`,
whereas `Disclosure.reply` only returns `p.output a.key (saltOf p a.path) true` directly. -/
theorem probe_expose_includes_change_salt {h : ℕ} (x : Keys h) (j : Fin h) (salt : Key) :
    (expose x).output j salt false = d1 false (x j) salt ∧
    (expose x).output j salt true = d1 true (x j) salt ∧
    (expose x).serial j salt = nf (joinInput (x j) salt) :=
  ⟨rfl, rfl, rfl⟩

/-- 6. Strict lower bounds on `Extract9.Figures.fresh` and `Extract9.Figures.total` confirm
the upper bounds in `EXTRACT9.md` are tight to every displayed decimal digit. -/
theorem probe_figures_lower_bounds :
    (4083849489 : ℝ) / 10^15 < Extract9.Figures.fresh 128 ∧
    (3051619151 : ℝ) / 10^23 < Extract9.Figures.fresh 155 ∧
    (1837732749 : ℝ) / 10^14 < Extract9.Figures.total 128 ∧
    (4931867014 : ℝ) / 10^21 < Extract9.Figures.total 155 := by
  have hD_nn : (0 : ℝ) ≤ D (2^20) (2^96) := (sampling_nn _).trans (sampling_le _ _)
  have halg_lb : (4794856149 : ℝ) / 10^21 < error (2^20) (2^96) := by
    have hfac : (1 : ℚ) ≤ V2.Sound.RO.factor :=
      le_trans (le_max_left 1 _) (le_max_left _ _)
    have hread : (659 : ℚ) / (1000 * 2^133) ≤ V2.Sound.RO.factor * V2.Sound.readLimit := by
      have hr : (659 : ℚ) / (1000 * 2^133) = V2.Sound.readLimit := by
        norm_num [V2.Sound.readLimit, V2.Sound.unit133]
      calc (659 : ℚ) / (1000 * 2^133) = 1 * V2.Sound.readLimit := by rw [hr, one_mul]
        _ ≤ V2.Sound.RO.factor * V2.Sound.readLimit :=
          mul_le_mul_of_nonneg_right hfac (by norm_num [V2.Sound.readLimit, V2.Sound.unit133])
    have hupper : (659 : ℝ) / (1000 * 2^133) ≤ ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using
        (Rat.cast_le (K := ℝ)).mpr hread
    have halg := mul_le_mul_of_nonneg_left hupper (show (0 : ℝ) ≤ ((2^96 + 1124 * 2^20 : ℕ) : ℝ) by positivity)
    unfold error B3.overhead Work.algebra
    dsimp only
    have hc_nn : (0 : ℝ) ≤ Work.coupling (2^20) (2^96 + 1124 * 2^20) := by
      unfold Work.coupling V2.Sound.RO.radix; positivity
    have hnum : (4794856149 : ℝ) / 10^21 <
        ((2^96 + 1124 * 2^20 : ℕ) : ℝ) * ((659 : ℝ) / (1000 * 2^133)) +
          (Work.birthday (2^96 + 1124 * 2^20) + Work.marked (2^96 + 1124 * 2^20)) := by
      norm_num [Work.birthday, Work.marked, Nat.choose_two_right, V2.Sound.RO.radix]
    change (4794856149 : ℝ) / 10^21 <
      D (2^20) (2^96) + (Work.coupling (2^20) (2^96 + 1124 * 2^20) +
        (((2^96 + 1124 * 2^20 : ℕ) : ℝ) * ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) +
          (Work.birthday (2^96 + 1124 * 2^20) + Work.marked (2^96 + 1124 * 2^20))))
    calc (4794856149 : ℝ) / 10^21
        < ((2^96 + 1124 * 2^20 : ℕ) : ℝ) * ((659 : ℝ) / (1000 * 2^133)) +
            (Work.birthday (2^96 + 1124 * 2^20) + Work.marked (2^96 + 1124 * 2^20)) := hnum
      _ ≤ 0 + (0 + (((2^96 + 1124 * 2^20 : ℕ) : ℝ) * ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) +
            (Work.birthday (2^96 + 1124 * 2^20) + Work.marked (2^96 + 1124 * 2^20)))) := by
          linarith [halg]
      _ ≤ D (2^20) (2^96) + (Work.coupling (2^20) (2^96 + 1124 * 2^20) +
            (((2^96 + 1124 * 2^20 : ℕ) : ℝ) * ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) +
              (Work.birthday (2^96 + 1124 * 2^20) + Work.marked (2^96 + 1124 * 2^20)))) := by
          gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Extract9.Figures.fresh Extract9.ownerBound surcharge
    rw [Extract9.Figures.work.2.1]
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, cappedWork, workCurve]
  · unfold Extract9.Figures.fresh Extract9.ownerBound surcharge
    rw [Extract9.Figures.work.2.1]
    norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, cappedWork, workCurve]
  · unfold Extract9.Figures.total Joint3.limit
    rw [Extract9.Figures.work.2.1]
    have hlt1 : error (2^20) (2^96) +
        keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 128) 694830985250098409742224369647616 +
        surcharge 128 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 128 694830985250098409742224369647616 < 1 := by
      have hrec := Extract9.Figures.recovery
      norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
        treeCostLinear, surcharge, cappedWork, workCurve] at hrec ⊢
      linarith [hrec]
    rw [min_eq_right hlt1.le]
    have hrest : (1837732749 : ℝ) / 10^14 - (4794856149 : ℝ) / 10^21 <
        keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 128) 694830985250098409742224369647616 +
        surcharge 128 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 128 694830985250098409742224369647616 := by
      norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
        treeCostLinear, surcharge, cappedWork, workCurve]
    have hsub := add_lt_add halg_lb hrest
    have hsum : (1837732749 : ℝ) / 10^14 <
        error (2^20) (2^96) + keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 128) 694830985250098409742224369647616 +
        surcharge 128 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 128 694830985250098409742224369647616 := by
      convert hsub using 1 <;> ring
    exact lt_of_lt_of_le hsum (le_add_of_nonneg_left hD_nn)
  · unfold Extract9.Figures.total Joint3.limit
    rw [Extract9.Figures.work.2.1]
    have hlt1 : error (2^20) (2^96) +
        keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 155) 694830985250098409742224369647616 +
        surcharge 155 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 155 694830985250098409742224369647616 < 1 := by
      have hrec := Extract9.Figures.recovery
      norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
        treeCostLinear, surcharge, cappedWork, workCurve] at hrec ⊢
      linarith [hrec]
    rw [min_eq_right hlt1.le]
    have hrest : (4931867014 : ℝ) / 10^21 - (4794856149 : ℝ) / 10^21 <
        keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 155) 694830985250098409742224369647616 +
        surcharge 155 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 155 694830985250098409742224369647616 := by
      norm_num [keyCost, FG.Capacity.exclusions, V2.Sound.p, searches, workDesign,
        treeCostLinear, surcharge, cappedWork, workCurve]
    have hsub := add_lt_add halg_lb hrest
    have hsum : (4931867014 : ℝ) / 10^21 <
        error (2^20) (2^96) + keyCost (2^20 + 5 * 2^20) (2^20) (2^20) 694830985250098409742224369647616 6 +
        searches (workDesign 155) 694830985250098409742224369647616 +
        surcharge 155 (2^20) (2^20) 694830985250098409742224369647616 +
        treeCostLinear 155 694830985250098409742224369647616 := by
      convert hsub using 1 <;> ring
    exact lt_of_lt_of_le hsum (le_add_of_nonneg_left hD_nn)

#print axioms probe_ownerPreD1_false_unmetered
#print axioms probe_exclusions_exact
#print axioms probe_extract9_operational_excludes_ext
#print axioms probe_chain_scope_and_pin5_ops
#print axioms probe_expose_includes_change_salt
#print axioms probe_figures_lower_bounds
end Extract9RefProbe
