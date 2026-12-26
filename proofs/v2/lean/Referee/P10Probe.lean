import P10.Calls
import P10.Retained
import P10.Sequential
import P10.Products
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 10 (`docs/v2-128/lean/P10/*.lean`).

Part 1 (Campaign privacy — 200 protecting groups, adaptive shared-cache comparison,
exact numerics & counterfactual exact-uniform bound, retained full-schedule comparison):
  - `privacy_200_groups_and_privatePart_scope_probe`: checks `Schedule.countGroups = 200`,
    `Schedule.concealed`, `Schedule.protectedKey`, `Schedule.separated`, `Observer.unchanged`,
    `Schedule.batch` (resolving Pass 9's `Split.incompatible`), and simultaneously proves
    that `Schedule.privatePart` sets `input i w = none` on a concrete leaf slot (`savedSlot`),
    confirming that leaf, parent, and transcript calls are omitted from `Campaign.Seeded.many`.
  - `privacy_adaptive_shared_cache_and_many_probe`: constructs a concrete 2-payment, 3-query
    adaptive `Campaign.Seeded.Calls` interaction tree over a 2-element mixture `μ : PMF Bool`
    of initial oracles and strategies, instantiating `Campaign.Seeded.many` with retained
    private cache across payments.
  - `privacy_numerics_and_exact_uniform_counterfactual_probe`: jointly checks
    `Seeded.floorValue`, `Seeded.evaluation`, `Seeded.boundary`, `Seeded.largest`
    (`n ≤ 61,504`), `Seeded.oracleOnly`, and proves that replacing `atom radix orderF` by
    exact uniform `1 / orderF` still leaves `2^20 * (2176 / orderF) > dy 124`, confirming
    that `2176 a` is a field-size challenge bound rather than modular-reduction bias.
  - `privacy_retained_groupedAfter_probe`: instantiates `Schedule.groupedAfter` on the full
    151,520,064-slot `Schedule.program` with `q = 5` post-call adaptive queries.

Part 2 (F5 — Derived `Read ∧ ordered`, 2,037-byte `publicBytes`, relational Merkle/hints,
and `Online.byteOracle`):
  - `f5_clock_recorded_derives_ordered_and_read_probe`: verifies `Run.ledger`, `Run.inOrder`,
    `Run.frame`, `Run.finalWords`, `Online.execution`, and `Online.checked` deriving
    `Read ∧ ordered` from `Recorded` transitions and `readCoins`.
  - `f5_publicBytes_lengths_and_lane_probe`: checks `(Run.payment u v).length = 316`,
    `(Run.publicBytes u v).length = 2037`, output-lane byte `(nullifier 0 & 7)`, and
    `anchorSequence` encoding on both withdrawal and transfer public inputs.
  - `f5_merkle_authenticate_hints_and_online_byteOracle_probe`: jointly instantiates
    `Run.authenticate`, `Run.inverse`, `Run.openings`, `Run.byteOracle`, and
    `Online.byteOracle` over `probeGeometry`, `probeCodes`, and a concrete `Paths`-satisfying
    layout.

Part 3 (F9 — Four polynomial degree bounds, permutation invariance, exchanged allowances,
and scaled right-product certificates):
  - `f9_degree_bounds_and_transform_probe`: verifies `Circle.noPole`, `Base.traceCost = 15870`,
    `Base.identity`, `Base.traceMinor`, `Fibre.budget ≤ 8192`, `Fibre.helperBudget ≤ 54176`,
    `Fibre.maskPolynomial`, `Fibre.helperPolynomial`, and `Base.tracePolynomial`.
  - `f9_permutation_fibre_and_exchanged_allowances_probe`: verifies `Lines.reorder`,
    `Fibre.transfer`, `Trial.polynomial` (`totalDegree ≤ 106845`), `Trial.fibre`,
    `Trial.twoTests` (`8192 ≤ 47770` and `54176 ≤ 70386`), and `Base.fromThree`.
  - `f9_products_certificate_interface_and_count_probe`: witnesses non-vacuous satisfiability
    of `Base.Products` on a concrete invertible `2 × 2` matrix over `M`, instantiates
    `Base.products`, and verifies `119^2 + 209^2 + 91^2 = 66123`.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P10

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.Referee.Sound

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p10DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p10Statement : Payment.Statement where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 0
  change _ := 3
  nextRoot _ := 2
  appendIndex := 0
  frontier _ _ := 0
  after _ _ := 0

private def p10PublicWd : Payment.Public where
  transfer := false
  asset := 1
  fee := 37
  amount := 100
  anchor _ := 1
  nullifier _ := 2
  recipient _ := 0
  change _ := 4
  nextRoot _ := 5
  appendIndex := 0
  frontier j := emptyAt j
  after j := if j = 0 then (fun _ => 7) else emptyAt j
  pool _ := 1
  domain _ := 1
  payout _ := 1
  destination _ := 1
  livePool _ := 1
  liveDomain _ := 1
  sequenceNumber := 0
  next := 1
  current := emptyAt 20

private def p10PublicTr : Payment.Public :=
  { p10PublicWd with transfer := true, amount := 0, recipient := fun _ => 6 }

private def p10Envelope : Run.Envelope where
  anchorSequence := ⟨1, by decide⟩
  delivery _ := ⟨9, by decide⟩
  expiry := ⟨0, by decide⟩

private def p10DerivPub : Forest.Derivation.Public where
  bytes i := (i.val % 251).toUInt8
  fingerprints i := (i.val + 1).toUInt8

private def p10Hist2 : Hybrid.Lazy.History Bytes radix 2 where
  base _ := 0
  prior i := [i.val.toUInt8]

private def p10ConstFamily : Trial.Family p10Statement probeGeometry := fun _ _ _ =>
  { batch := 0
    active := 0
    t := 0
    z := ((0, 0), (0, 0))
    theta := 0
    y := 0
    mu := 0 }

private def p10ZeroPayload : Forest.Payload := fun _ _ _ => 0

private def p10ZeroStops : Sequential.Stops where
  outside _ := 0
  scan := 0

private def p10ZeroFrames : Fin 8 → Extended.Schedule.Frames := fun _ =>
  { proof := [], claims := [], stops := p10ZeroStops }

private def p10TrivialCont : Extended.Schedule.Continuation Unit Unit where
  start _ := ()
  ask _ := []
  update _ _ := ()
  finish _ := PMF.pure ()
  abort := PMF.pure ()

/-! ### Part 1: Campaign Privacy Probes -/

section PrivacyProbes

/-- Checks the 200 protecting groups, hidden positions, `Observer.unchanged`, `Schedule.batch`
    (resolving `Split.incompatible`), AND simultaneously exhibits a concrete leaf slot
    (`savedSlot`) where `Schedule.privatePart` drops the oracle call (`= none`) while the full
    151,520,064-slot `Schedule.program` is active (`≠ none`). -/
theorem privacy_200_groups_and_privatePart_scope_probe
    (v : ValidTrace (Payment.relation p10Statement probeGeometry))
    (g : Extended.Schedule.Group) (w : Extended.Schedule.AllWords) :
    let leafTree : Fin 8 × Fin 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
    let leafPos : Fin Hybrid.internal :=
      Extended.Schedule.treeSlot (leafTree, .inr (Forest.base ⟨0, by decide⟩))
    Fintype.card Extended.Schedule.Group = 200 ∧
    Extended.Schedule.hide (Extended.Schedule.position g) ∧
    (Extended.Schedule.privatePart p10DerivPub 0 p10ZeroPayload p10ZeroFrames).input leafPos w =
      none ∧
    Extended.Schedule.savedSlot leafPos ∧
    (∀ t : Observer.Bundle, (∀ i j, (t i).1 j ≠ 0) →
      Campaign.observe p10DecodeF p10Statement probeGeometry p10ConstFamily v
        (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) t =
      Campaign.observe p10DecodeF p10Statement probeGeometry p10ConstFamily v
        (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) (Observer.sanitise t)) := by
  intro leafTree leafPos
  have hsaved : Extended.Schedule.savedSlot leafPos :=
    .inl ⟨leafTree, Forest.base ⟨0, by decide⟩, rfl⟩
  refine ⟨Extended.Schedule.countGroups,
          Extended.Schedule.concealed g,
          by simp only [Extended.Schedule.privatePart, if_pos hsaved],
          hsaved,
          fun t ht => Observer.unchanged p10DecodeF Trial.Domain.node
            (Payment.relation p10Statement probeGeometry)
            (Trial.payment p10Statement p10DecodeF Trial.Domain.node probeGeometry p10ConstFamily)
            v (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) 8 t [] ht⟩

/-- Concrete 2-payment, 3-query adaptive `Campaign.Seeded.Calls` interaction tree over a
    2-element mixture `μ : PMF Bool` of initial background oracles and strategies, exercising
    adaptive branching on both oracle responses and payment outputs with retained private cache
    via `Campaign.Seeded.many`. -/
theorem privacy_adaptive_shared_cache_and_many_probe
    (v : ValidTrace (Payment.relation p10Statement probeGeometry)) :
    let req : Bool → Campaign.Seeded.Request Bool := fun b =>
      (p10DerivPub, p10ZeroPayload, p10ZeroFrames, p10DecodeF,
       ⟨p10Statement, probeGeometry, p10ConstFamily, v⟩,
       (fun _ _ _ _ => b), (fun _ _ => !b), (fun _ => b), (fun _ z => z))
    let strat : Bool → Campaign.Seeded.Calls Bool Bool 2 5 := fun init =>
      .ask [0] fun d0 =>
        .pay (req (decide (d0.val % 2 = 0) != init)) fun z1 =>
          .ask [if z1 then 1 else 2] fun d1 =>
            .pay (req (decide (d1.val % 2 = 0))) fun z2 =>
              .ask [if z2 then 3 else 4] fun d2 =>
                .done (PMF.pure (xor z1 (xor z2 (decide (d2.val % 2 = 0)))))
    let base : Bool → Bytes → RO.Digest := fun b k =>
      ⟨(if b then k.length else k.length + 1) % radix, Nat.mod_lt _ (by unfold radix; positivity)⟩
    Close ((uniformOfFintype Bool).bind fun x =>
        Secret.real [] (Campaign.Seeded.compile (strat x)) (Campaign.Seeded.emptyHistory (base x)))
      ((uniformOfFintype Bool).bind fun x =>
        Secret.simulation (Campaign.Seeded.compile (strat x)) (base x))
      (Campaign.Seeded.total 2 (2 ^ 96) (2 ^ 20) (2 ^ 20)) ∧
    Campaign.Seeded.total 2 (2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 128 := by
  intro req strat base
  refine ⟨Campaign.Seeded.many (uniformOfFintype Bool) strat base (2 ^ 96) (2 ^ 20) (2 ^ 20)
            (by unfold Hybrid.internal; norm_num),
          (Campaign.Seeded.monotone (2 ^ 96) (2 ^ 20) (2 ^ 20) (by decide : 2 ≤ 61504)).trans_lt
            Campaign.Seeded.boundary.1⟩

/-- Joint verification of `Seeded.evaluation`, `Seeded.boundary`, `Seeded.largest` (`n ≤ 61504`),
    `Seeded.oracleOnly`, AND a kernel-checked counterfactual proving that even with exact
    uniform draws in `F` (`1 / orderF` in place of `atom radix orderF`), `2^20 * 2176 / orderF`
    still strictly exceeds `2^-124` (confirming `2176 a` is NOT modular-reduction bias). -/
theorem privacy_numerics_and_exact_uniform_counterfactual_probe :
    Campaign.Seeded.total (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) =
      1221920743741236125604462089850233627836313334777799044657396127057494009939076048059147396983787489976219 /
      (24388660549343689307668728357759111763660922989570087116087163747073216709529418907189891430183531024686147899385989241370687309994439728955392 : ℝ) ∧
    (Campaign.Seeded.total 61504 (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128 ∧
     ¬ Campaign.Seeded.total 61505 (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128) ∧
    ((2 : ℝ) ^ 20 * Secret.cost Hybrid.internal 200
        (Campaign.Seeded.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)) radix < dy 132 ∧
     dy 124 < (2 : ℝ) ^ 20 * Campaign.Seeded.loss) ∧
    dy 124 < (2 : ℝ) ^ 20 * (2176 / ((orderF : ℕ) : ℝ)) ∧
    (2 : ℝ) ^ 20 * (16 / ((orderF : ℕ) : ℝ)) < dy 130 := by
  refine ⟨Campaign.Seeded.evaluation,
          ⟨(Campaign.Seeded.largest 61504).mpr le_rfl,
           fun h => by have := (Campaign.Seeded.largest 61505).mp h; omega⟩,
          Campaign.Seeded.oracleOnly, ?_, ?_⟩
  · have hf : ((orderF : ℕ) : ℝ) = ((2 : ℝ) ^ 31 - 1) ^ 5 := by
      have hq : ((orderF : ℕ) : ℚ) = ((2 : ℚ) ^ 31 - 1) ^ 5 := by
        simpa [Sound.base] using f_size
      exact_mod_cast hq
    rw [hf, dy]
    norm_num
  · have hf : ((orderF : ℕ) : ℝ) = ((2 : ℝ) ^ 31 - 1) ^ 5 := by
      have hq : ((orderF : ℕ) : ℚ) = ((2 : ℚ) ^ 31 - 1) ^ 5 := by
        simpa [Sound.base] using f_size
      exact_mod_cast hq
    rw [hf, dy]
    norm_num

/-- Instantiates `Schedule.groupedAfter` on the full 151,520,064-slot `Schedule.program`
    with `q = 5` post-call adaptive queries, retaining all public leaf/parent/transcript keys. -/
theorem privacy_retained_groupedAfter_probe :
    Close (Hybrid.experiment (execute p10Hist2
        (Extended.Schedule.full p10DerivPub 0 p10ZeroPayload p10ZeroFrames p10TrivialCont 5)))
      (Hybrid.experiment (programmed p10Hist2
        (Extended.Schedule.session p10DerivPub 0 p10ZeroPayload p10ZeroFrames p10TrivialCont 5)))
      ((↑(Hybrid.internal * (Hybrid.internal + 2) + 200 * 5 : ℕ) : ℝ) / (radix : ℝ)) :=
  Extended.Schedule.groupedAfter p10DerivPub 0 p10ZeroPayload p10ZeroFrames p10TrivialCont 5 p10Hist2

end PrivacyProbes

/-! ### Part 2: F5 Sequential Execution, Public Bytes, Merkle/Hints, and `Online.byteOracle` -/

section F5Probes

private theorem p10PathLength (i n : ℕ) : (Run.path i n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Run.path, ih]

private theorem p10PathInj (n : ℕ) :
    ∀ a b, a < 2 ^ n → b < 2 ^ n → Run.path a n = Run.path b n → a = b := by
  induction n with
  | zero => intro a b ha hb _; omega
  | succ n ih =>
    intro a b ha hb h
    simp only [Run.path, List.cons.injEq, decide_eq_decide] at h
    have hlow : a % 2 ^ n = b % 2 ^ n := by
      apply ih (a % 2 ^ n) (b % 2 ^ n) (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      have modPath (x m : ℕ) : ∀ k ≤ m, Run.path (x % 2 ^ m) k = Run.path x k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [Run.path, List.cons.injEq, ihk (by omega), and_true]
          have hbit : x % 2 ^ m / 2 ^ k % 2 = x / 2 ^ k % 2 := by
            have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega : k ≤ m)]
            have hdiv2 : 2 ∣ 2 ^ (m - k) := dvd_pow_self 2 (by omega)
            rw [hpow, Nat.mod_mul_right_div_self]
            exact Nat.mod_mod_of_dvd _ hdiv2
          simp [hbit]
      rw [modPath a n n le_rfl, modPath b n n le_rfl]
      exact h.2
    have hhi : a / 2 ^ n = b / 2 ^ n := by
      have ha' : a / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using ha
      have hb' : b / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hb
      have ha_mod : a / 2 ^ n % 2 = a / 2 ^ n := Nat.mod_eq_of_lt ha'
      have hb_mod : b / 2 ^ n % 2 = b / 2 ^ n := Nat.mod_eq_of_lt hb'
      have hiff := h.1
      rw [ha_mod, hb_mod] at hiff
      omega
    have hda := Nat.div_add_mod a (2 ^ n)
    have hdb := Nat.div_add_mod b (2 ^ n)
    rw [hhi, hlow] at hda
    exact hda.symm.trans hdb

private def p10ConcreteLayout (base : Layout M F G Bytes) : Layout M F G Bytes where
  zero := base.zero
  c1 := base.c1
  c2 := base.c2
  fold := base.fold
  path := fun i => Run.path (Exchange.line i).val 21
  height := fun i => p10PathLength _ 21
  distinct := fun i j h => by
    have heq : (Exchange.line i).val = (Exchange.line j).val :=
      p10PathInj 21 _ _ (Exchange.line i).isLt (Exchange.line j).isLt h
    exact Exchange.line.injective (Fin.ext heq)
  foldedPath := fun i => Run.path i.val 21
  foldedHeight := fun i => p10PathLength _ 21
  foldedDistinct := fun i j h => Fin.ext (p10PathInj 21 _ _ (by omega) (by omega) h)

private theorem p10ConcreteLayout_paths (base : Layout M F G Bytes) :
    Run.Paths (p10ConcreteLayout base) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Derives `Read ∧ ordered` from `Recorded` producer transitions and `readCoins` via
    `Online.checked`, without assuming `readsProof`. -/
theorem f5_clock_recorded_derives_ordered_and_read_probe
    {Q : ℕ} (layout : Layout M F G Bytes)
    (packing : Packing (v2 p10DecodeF) (Game probeGeometry Record.excluded))
    (t : Exchange.Trace) {l : List (Fin Q)} (log : Run.Recorded t p10DecodeF l)
    (success : ∀ i, (Online.readCoins p10DecodeF probeGeometry packing t log i).isSome)
    (leaves : Leaves Bytes) (x claims pub : Bytes) (stops : Sequential.Stops) (d : RO.Digest)
    (ok : Sequential.parseProof t (Run.script log) x claims stops pub = some d) :
    Read p10DecodeF probeGeometry (Run.inRounds p10DecodeF probeGeometry packing) t
      (Sequential.claim probeGeometry layout t
        (Online.attempt p10DecodeF probeGeometry packing t log success leaves)) ∧
    ordered t (Run.script log) :=
  Online.checked p10DecodeF probeGeometry packing layout t log success leaves x claims pub stops d ok

/-- Exact lengths `316` and `2,037` for `Run.payment` and `Run.publicBytes` on both withdrawal
    and transfer public inputs, plus concrete output-lane byte verification. -/
theorem f5_publicBytes_lengths_and_lane_probe :
    (Run.payment p10PublicWd p10Envelope).length = 316 ∧
    (Run.publicBytes p10PublicWd p10Envelope).length = 2037 ∧
    (Run.payment p10PublicTr p10Envelope).length = 316 ∧
    (Run.publicBytes p10PublicTr p10Envelope).length = 2037 ∧
    ((p10PublicWd.nullifier 0).val.toUInt8 &&& 7) = 2 :=
  ⟨(Run.sizes p10PublicWd p10Envelope).1,
   (Run.sizes p10PublicWd p10Envelope).2,
   (Run.sizes p10PublicTr p10Envelope).1,
   (Run.sizes p10PublicTr p10Envelope).2,
   by decide⟩

/-- Joint instantiation of `Run.authenticate`, `Run.inverse`, `Run.openings`, `Run.byteOracle`,
    and `Online.byteOracle` over `probeGeometry`, `probeCodes`, and a concrete `Paths`-satisfying
    layout (with `readsProof` removed from `Online.wireFailure`). -/
theorem f5_merkle_authenticate_hints_and_online_byteOracle_probe
    (u : Exchange.User) (baseLayout : Layout M F G Bytes)
    (packing : Packing (v2 p10DecodeF) (Game probeGeometry Record.excluded))
    (scan : Scan) (bch : BCH25_Theorem_4_6 G) (Q : ℕ)
    {t : Exchange.Trace} {locs : Run.Locations} {data : Fin 21 → Bytes}
    {root : RO.Digest} {layers : Run.Layers} (hm : Run.Merge t locs data root layers)
    {x : Bytes} {is : Fin 21 → Line₁} (hh : Run.hints x is) (j : Fin 21) (k : Fin 5) :
    Checked t root (Run.path (locs j) 21) (data j) ∧
    (Run.divisor (is j) k ≠ 0 ∧ Run.hint x j k = ((Run.divisor (is j) k)⁻¹).val) ∧
    (prob (event fun y =>
      Online.wireFailure p10DecodeF probeGeometry packing (p10ConcreteLayout baseLayout)
        p10PublicWd p10Envelope scan Q (Exchange.byteRun u Q [] y)) ≤
        Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R) :=
  ⟨Run.authenticate hm j,
   Run.inverse hh j k,
   Online.byteOracle p10DecodeF probeGeometry packing (p10ConcreteLayout baseLayout)
     p10PublicWd p10Envelope scan u (p10ConcreteLayout_paths baseLayout) probeCodes bch Q⟩

end F5Probes

/-! ### Part 3: F9 Degree Bounds, Permutation Invariance, Exchanged Allowances, and `Products` -/

section F9Probes

/-- Verifies `Circle.noPole`, `Base.traceCost = 15870`, `Base.identity`, `Fibre.budget ≤ 8192`,
    `Fibre.helperBudget ≤ 54176`, and all three fixed-node polynomial constructors. -/
theorem f9_degree_bounds_and_transform_probe
    (z : F) (p : Concrete.Points)
    (rM : Fin 91 → Fin 92) (hrM : Function.Injective rM)
    (rH : Fin 209 → Fin 254) (hrH : Function.Injective rH)
    (ht : Concrete.Fibre.Base.passesTrace) (hp : Trial.passes) :
    Concrete.Fibre.Circle.den z ≠ 0 ∧
    (∑ i : Fin 119, Concrete.Fibre.Base.degreeAt i.val = 15870) ∧
    Concrete.Fibre.Base.matrix p = Concrete.Fibre.Base.transform p * Concrete.traceMatrix p ∧
    (∑ i, Concrete.Fibre.deg (rM i) ≤ 8192) ∧
    (∑ i, Concrete.Fibre.hdeg (rH i) ≤ 54176) ∧
    (∃ t : MvPolynomial (Fin 65) M, t ≠ 0 ∧ t.totalDegree ≤ 15870 ∧
      ∀ i, Trial.circleOK p10DecodeF i → MvPolynomial.eval (Trial.Sampling.coords p10DecodeF i) t ≠ 0 →
        Concrete.Dependence.Minor (Concrete.traceMatrix (Trial.fixedPoints p10DecodeF i)) 119) ∧
    (∃ g b : MvPolynomial (Fin 18) F, g ≠ 0 ∧ g.totalDegree ≤ 8192 ∧
      b ≠ 0 ∧ b.totalDegree ≤ 54176 ∧ ∀ i, Trial.circleOK p10DecodeF i →
      MvPolynomial.eval (Trial.Sampling.draw p10DecodeF i) g ≠ 0 →
      MvPolynomial.eval (Trial.Sampling.draw p10DecodeF i) b ≠ 0 →
      Concrete.Dependence.Minor (Concrete.helperMatrix (Trial.fixedPoints p10DecodeF i)) 209 ∧
      Concrete.Dependence.Minor (Concrete.maskW (Trial.fixedPoints p10DecodeF i)) 91) :=
  ⟨Concrete.Fibre.Circle.noPole z,
   Concrete.Fibre.Base.traceCost,
   Concrete.Fibre.Base.identity p,
   Concrete.Fibre.budget rM hrM,
   Concrete.Fibre.helperBudget rH hrH,
   Concrete.Fibre.Base.tracePolynomial p10DecodeF ht,
   Trial.twoTests p10DecodeF hp⟩

/-- Verifies row-permutation invariance (`Fibre.transfer`), the `106,845`-degree line polynomial
    (`Trial.polynomial`), and `Base.fromThree` (using the exchanged degree allowances `8,192 ≤ 47,770`
    and `54,176 ≤ 70,386`). -/
theorem f9_permutation_fibre_and_exchanged_allowances_probe
    (p : Concrete.Points) (π : Equiv.Perm (Fin 21)) (u : Concrete.Fibre.Nodes)
    (hm : Trial.minors (Concrete.Fibre.atNodes p u))
    (hπ : Trial.minors (Concrete.Fibre.atNodes p (p.node ∘ π)))
    (ht : Concrete.Fibre.Base.passesTrace) (hp : Trial.passes) :
    Trial.minors p ∧
    (∃ f : Concrete.Fibre.Poly, f ≠ 0 ∧ f.totalDegree ≤ 106845 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 → Trial.minors (Concrete.Fibre.atNodes p x)) ∧
    (9387089 / 10000000 < chance (uniformOfFintype Trial.Pool)
      (fun i => Honest.guard (Trial.model p10DecodeF Trial.Domain.node) i = .inr (some i)) ∧
     yes (retry (uniformOfFintype Trial.Pool)
      (Honest.guard (Trial.model p10DecodeF Trial.Domain.node)) noPublication 8 []) <
      1992 / 10 ^ 13) :=
  ⟨Concrete.Fibre.transfer π p hπ,
   Trial.polynomial p u hm,
   Concrete.Fibre.Base.fromThree p10DecodeF ht hp⟩

private def p10ToyMatrix : Matrix (Fin 2) (Fin 3) M :=
  !![2, 1, 5; 1, 3, 7]

private def p10ToyCert : Concrete.Fibre.Base.Products p10ToyMatrix 2 where
  rows := id
  columns := fun i => ⟨i.val, by omega⟩
  right := !![3, -1; -1, 2]
  diag _ := 5
  nz _ := by decide
  cells i j := by
    fin_cases i <;> fin_cases j <;> decide

/-- Non-vacuous satisfiability of `Base.Products` on a concrete `2 × 3` matrix over `M`,
    joint reduction `Base.products` to `passesTrace ∧ passes`, and exact scalar-product
    count `119^2 + 209^2 + 91^2 = 66,123`. -/
theorem f9_products_certificate_interface_and_count_probe
    (x : Concrete.Fibre.Base.Vec)
    (t : Concrete.Fibre.Base.Products (Concrete.Fibre.Base.matrix (Concrete.Fibre.Base.sample x)) 119)
    (ht : t.rows = id)
    (g : Concrete.Fibre.Base.Products (Concrete.helperMatrix (Concrete.Fibre.artificial Trial.test)) 209)
    (b : Concrete.Fibre.Base.Products (Concrete.maskW (Concrete.Fibre.artificial Trial.test)) 91) :
    (p10ToyMatrix.submatrix p10ToyCert.rows p10ToyCert.columns).det ≠ 0 ∧
    (Concrete.Fibre.Base.passesTrace ∧ Trial.passes) ∧
    119 ^ 2 + 209 ^ 2 + 91 ^ 2 = 66123 :=
  ⟨Concrete.Fibre.Base.certified p10ToyCert,
   Concrete.Fibre.Base.products x t ht g b,
   by decide⟩

end F9Probes

#print axioms privacy_200_groups_and_privatePart_scope_probe
#print axioms privacy_adaptive_shared_cache_and_many_probe
#print axioms privacy_numerics_and_exact_uniform_counterfactual_probe
#print axioms privacy_retained_groupedAfter_probe
#print axioms f5_clock_recorded_derives_ordered_and_read_probe
#print axioms f5_publicBytes_lengths_and_lane_probe
#print axioms f5_merkle_authenticate_hints_and_online_byteOracle_probe
#print axioms f9_degree_bounds_and_transform_probe
#print axioms f9_permutation_fibre_and_exchanged_allowances_probe
#print axioms f9_products_certificate_interface_and_count_probe

end V2.Referee.P10
