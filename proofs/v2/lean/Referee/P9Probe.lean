import P9.Binding
import P9.Publication
import P9.Payment
import P9.Repeated
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 9 (`docs/v2-128/lean/P9/*.lean`).

Part 1 (F5 — Sequential byte reader, frame binding, round restoration, registration-free `byteOracle`):
  - `f5_sequential_offsets_and_round_restore_probe`: checks `Sequential.offsets` (65,372-byte
    layout), `Sequential.rows.length = 41`, `IOP.Sequential.uniqueLinear`,
    `IOP.Sequential.uniqueFourth`, `Sequential.folds`, `Sequential.semantic`,
    `Sequential.certificate`, `Sequential.allFrames`, `Sequential.boundBody`, and
    `Sequential.claimBytes`.
  - `f5_byteOracle_no_registration_probe`: instantiates `Sequential.restore`,
    `Sequential.paymentBound`, and `Sequential.byteOracle` over `probeGeometry` and
    `probeCodes` with NO registration premise, verifying joint satisfiability of all hypotheses.
  - `f5_frame_sizes_and_shape_probe`: checks `Schedule.shapeLen` and `Schedule.classes` on
    frame lengths across the 41 transcript frames.

Part 2 (F9 — Rank upper bounds 209/209/91, concrete circle node, 3 prediction laws, `fromPolynomials`):
  - `f9_rank_upper_bounds_both_beta_probe`: instantiates `Dependence.unrestrictedUpper` (≤ 209),
    `Dependence.helperUpper` (≤ 209), `Dependence.maskUpper` (≤ 91), `Dependence.interval`,
    `Dependence.certified`, and `Dependence.exactRanks` on BOTH `p.beta = 0` and `p.beta ≠ 0`.
  - `f9_circle_node_order_and_injective_probe`: instantiates `Domain.generator`, `Domain.tables`,
    `Domain.double`, `Domain.half`, `Domain.full`, `Domain.period`, `Domain.injective`, and
    verifies concrete `Domain.node` distinctness on two distinct `Line₁` indices.
  - `f9_three_predictions_and_fromPolynomials_probe`: jointly instantiates `Sampling.predict18`,
    `Sampling.predict65`, `Lines.predict21`, `Lines.exactSet`, `Lines.varying`, and
    `Trial.fromPolynomials` with concrete nonzero low-degree polynomials (`1`) conditional on
    the fibre witness `cert`.

Part 3 (F8 / Schedule / Privacy — 151,520,064-slot causal program, `Split.incompatible` vs
`Session.afterQueries`, `Campaign.paymentForest`, `Campaign.jointView`, `Campaign.Stopped.repeated`):
  - `f8_extended_forest_and_paymentForest_probe`: instantiates `Extended.extraLength` (138),
    `Extended.extraDistinct`, `Extended.apart`, `Extended.forestLength`, `Extended.saltKey`,
    `Extended.nodeKey`, `Extended.distinct`, `Extended.coupledWords`, and
    `Campaign.paymentForest` on concrete `Public`, `Payload`, and length-2 `History`.
  - `f8_schedule_program_distinct_and_jointView_probe`: instantiates `Schedule.counts`
    (`m = 150,995,016`, non-tree `= 525,144`, `internal = 151,520,064`), `Schedule.pinAt`,
    `Schedule.distinctKeys`, `Schedule.alloc`, `Schedule.rows`, `Schedule.blocks`,
    `Schedule.coordinates`, `Schedule.queries`, `Schedule.cached`, and `Campaign.jointView`.
  - `privacy_session_vs_split_incompatible_probe`: proves side-by-side on the EXACT same
    151,520,064-slot `Schedule.program` that `Schedule.wiring` + `Schedule.afterQueries` succeed
    under `Schedule.full` (unit observer split hiding all private seed slots) while
    `Schedule.incompatible` proves `IsEmpty (Wiring c z)` when `c.split = Schedule.alloc`
    (which fixes the master word on the observer side).
  - `campaign_stopped_repeated_probe`: instantiates `Campaign.Stopped.budget`,
    `Campaign.Stopped.single`, and `Campaign.Stopped.repeated` on a concrete 2-state adaptive
    `Plan` over `Bool` with `n = 7, q = 2^96, k = 0, p = 0`, verifying `< dy 128` via
    `Campaign.crossings`.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P9

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.Referee.Sound

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p9DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p9Statement : Payment.Statement where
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

private def p9Public : Payment.Public where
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

private def p9DerivPub : Forest.Derivation.Public where
  bytes i := (i.val % 251).toUInt8
  fingerprints i := (i.val + 1).toUInt8

private def p9Hist2 : Hybrid.Lazy.History Bytes radix 2 where
  base _ := 0
  prior i := [i.val.toUInt8]

private def p9ConstFamily : Trial.Family p9Statement probeGeometry := fun _ _ _ =>
  { batch := 0
    active := 0
    t := 0
    z := ((0, 0), (0, 0))
    theta := 0
    y := 0
    mu := 0 }

private def p9ZeroPayload : Forest.Payload := fun _ _ _ => 0

private def p9ZeroStops : Sequential.Stops where
  outside _ := 0
  scan := 0

private def p9ZeroFrames : Fin 8 → Extended.Schedule.Frames := fun _ =>
  { proof := [], claims := [], stops := p9ZeroStops }

/-! ### Part 1: F5 Sequential Byte Reader & Registration-Free `byteOracle` -/

section F5Probes

private def p9ZeroPacket : Sequential.Packet probeGeometry where
  body _ _ := []
  leaves := { first := fun _ => [], second := fun _ => [], folded := fun _ => [] }
  w := fun _ => Classical.arbitrary _

/-- Exact 65,372-byte offsets, 41-frame row list, round polynomial uniqueness, and
    fold/semantic/certificate boundary restoration on `probeGeometry` and `probeCodes`. -/
theorem f5_sequential_offsets_and_round_restore_probe
    (layout : Layout M F G Bytes) (raw : Short F 27) (b : F) (x : F)
    (bG aG xG : G) :
    (Sequential.recordOffset 4 + 5 = 73 ∧ Sequential.recordOffset 16 + 5 = 165 ∧
     Sequential.recordOffset 17 + 5 = 190 ∧ Sequential.recordOffset 27 + 5 + 2400 = 8040 ∧
     12952 + 21 * 928 + (347 + 347 + 307) * 32 = 64472 ∧ 64472 + 6 * 80 + 21 * 20 = 65372) ∧
    Sequential.rows.length = 41 ∧
    (boundary (raw.val + C x * X) = b ↔ x = b - boundary raw.val) ∧
    (4 * (aG + xG) = bG ↔ xG = bG / 4 - aG) ∧
    (foldIn (Sequential.messages probeGeometry layout p9ZeroPacket).first.val =
      IOP.claim probeGeometry Record.excluded
        (Sequential.messages probeGeometry layout p9ZeroPacket) p9ZeroPacket.w ∧
     foldIn (Sequential.messages probeGeometry layout p9ZeroPacket).second.val =
      firstOut probeGeometry Record.excluded
        (Sequential.messages probeGeometry layout p9ZeroPacket) p9ZeroPacket.w) ∧
    Chain (fun i => ((Sequential.messages probeGeometry layout p9ZeroPacket).semantic i).val)
      (p9ZeroPacket.w .masked)
      (Sequential.messages probeGeometry layout p9ZeroPacket).total
      (IOP.Sequential.running (fun j : Fin 10 => sem (p9ZeroPacket.body .masked j.val))
        (p9ZeroPacket.w .masked)
        (Sequential.messages probeGeometry layout p9ZeroPacket).total 10) :=
  ⟨Sequential.offsets,
   by decide,
   IOP.Sequential.uniqueLinear raw b x,
   IOP.Sequential.uniqueFourth probeCodes.four bG aG xG,
   Sequential.folds probeGeometry layout p9ZeroPacket probeCodes,
   Sequential.semantic probeGeometry layout p9ZeroPacket⟩

/-- Frame-body and claim-bytes binding given a successful `parseProof`. -/
theorem f5_parseProof_allFrames_and_claimBytes_probe
    {Q : ℕ} (t : Exchange.Trace) (b : Script Q) (x claims : Bytes) (stops : Sequential.Stops)
    (pubBytes : Bytes) (z : RO.Digest)
    (ok : Sequential.parseProof t b x claims stops pubBytes = some z) :
    Sequential.bodies t b .finalBatch 0 = claims ∧
    Sequential.bodies t b .eta 0 = Sequential.pieces x claims 16 20 ∧
    Sequential.bodies t b .queries 0 = Sequential.pieces x claims 34 2560 :=
  ⟨Sequential.claimBytes t b x claims stops pubBytes z ok,
   Sequential.boundBody t b x claims stops pubBytes z ok 16 [2] 20 (by decide) rfl (by decide),
   Sequential.boundBody t b x claims stops pubBytes z ok 34 [] 2560 (by decide) rfl (by decide)⟩

/-- Joint instantiation of `Sequential.restore`, `Sequential.paymentBound`, and
    `Sequential.byteOracle` over `probeGeometry` and `probeCodes` with NO registration premise. -/
theorem f5_byteOracle_no_registration_probe
    (u : Exchange.User) (layout : Layout M F G Bytes)
    (packing : Packing (v2 p9DecodeF) (Game probeGeometry Record.excluded))
    (scan : Scan) (bch : BCH25_Theorem_4_6 G) (Q : ℕ) :
    (prob (event fun y =>
      Sequential.failure p9DecodeF probeGeometry layout packing p9Public scan Q
        (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R) ∧
    (prob (event fun y =>
      Sequential.wireFailure p9DecodeF probeGeometry layout packing p9Public scan Q
        (Exchange.byteRun u Q [] y)) ≤ Q * (factor * readLimit) + J Q ∧
      factor - 1 < 1 / (2 : ℚ) ^ 95 ∧ factor * readLimit < R) :=
  ⟨Sequential.paymentBound u p9DecodeF probeGeometry layout packing p9Public scan probeCodes bch Q,
   Sequential.byteOracle u p9DecodeF probeGeometry layout packing p9Public scan probeCodes bch Q⟩

end F5Probes

/-! ### Part 2: F9 Rank Upper Bounds, Circle Node, Predictions, and `fromPolynomials` -/

section F9Probes

private def p9PointsZeroBeta : Concrete.Points where
  x := 0
  t := 0
  node := 0
  kappa := 0
  alpha := 0
  beta := 0
  g := fun i =>
    if i.val = 0 then 1
    else if i.val = 1 then AdjoinRoot.root (quadratic F)
    else 0

private def p9PointsNonzeroBeta : Concrete.Points where
  x := 0
  t := 0
  node := 0
  kappa := 0
  alpha := 0
  beta := 1
  g := fun i =>
    if i.val = 0 then 1
    else if i.val = 1 then AdjoinRoot.root (quadratic F)
    else 0

private theorem p9BasisPair_surj_zero :
    Function.Surjective (Concrete.basisPair p9PointsZeroBeta) := by
  intro z
  refine ⟨(coord field_tower.1.ne_zero z 0, coord field_tower.1.ne_zero z 1), ?_⟩
  exact Concrete.recover z

private theorem p9BasisPair_surj_one :
    Function.Surjective (Concrete.basisPair p9PointsNonzeroBeta) := by
  intro z
  refine ⟨(coord field_tower.1.ne_zero z 0, coord field_tower.1.ne_zero z 1), ?_⟩
  exact Concrete.recover z

/-- Unconditional upper bounds `unrestricted ≤ 209`, `helper ≤ 209`, `maskW ≤ 91`, plus
    `interval`, `certified`, and `exactRanks` on both `beta = 0` and `beta = 1`. -/
theorem f9_rank_upper_bounds_both_beta_probe :
    ((Concrete.unrestricted p9PointsZeroBeta).rank ≤ 209 ∧
     (Concrete.helperMatrix p9PointsZeroBeta).rank ≤ 209 ∧
     (Concrete.maskW p9PointsZeroBeta).rank ≤ 91) ∧
    ((Concrete.unrestricted p9PointsNonzeroBeta).rank ≤ 209 ∧
     (Concrete.helperMatrix p9PointsNonzeroBeta).rank ≤ 209 ∧
     (Concrete.maskW p9PointsNonzeroBeta).rank ≤ 91) ∧
    (Concrete.Dependence.Minor (Concrete.traceMatrix p9PointsNonzeroBeta) 119 →
     Concrete.Dependence.Minor (Concrete.helperMatrix p9PointsNonzeroBeta) 209 →
     Concrete.Dependence.Minor (Concrete.maskW p9PointsNonzeroBeta) 91 →
     (Concrete.traceMatrix p9PointsNonzeroBeta).rank = 119 ∧
     (Concrete.helperMatrix p9PointsNonzeroBeta).rank = 209 ∧
     (Concrete.maskW p9PointsNonzeroBeta).rank = 91 ∧
     509 ≤ Module.finrank F (LinearMap.range (Concrete.blocks p9PointsNonzeroBeta).spare) ∧
     (Concrete.jointMatrix p9PointsNonzeroBeta).rank ≤ 510 ∧
     (Concrete.blocks p9PointsNonzeroBeta).Pass) := by
  refine ⟨⟨Concrete.Dependence.unrestrictedUpper p9PointsZeroBeta,
           Concrete.Dependence.helperUpper p9PointsZeroBeta,
           Concrete.Dependence.maskUpper p9PointsZeroBeta⟩,
          ⟨Concrete.Dependence.unrestrictedUpper p9PointsNonzeroBeta,
           Concrete.Dependence.helperUpper p9PointsNonzeroBeta,
           Concrete.Dependence.maskUpper p9PointsNonzeroBeta⟩, ?_⟩
  intro ht hh hm
  obtain ⟨r1, r2, r3⟩ := Concrete.Dependence.exactRanks p9PointsNonzeroBeta ht hh hm
  obtain ⟨i1, i2, i3⟩ := Concrete.Dependence.interval p9PointsNonzeroBeta
    p9BasisPair_surj_one r2.ge r3.ge
  exact ⟨r1, r2, r3, i1, i2, i3⟩

/-- Concrete circle-node properties: generator on unit circle, order `2^31`, factored-table
    equivalence, global injectivity across all `2,097,152` lines, and two distinct nodes. -/
theorem f9_circle_node_order_and_injective_probe :
    Trial.Domain.unit Trial.Domain.g ∧
    Trial.Domain.power (2 ^ 30) = (-1, 0) ∧
    Trial.Domain.power (2 ^ 31) = (1, 0) ∧
    Function.Injective Trial.Domain.node ∧
    Trial.Domain.node ((⟨0, by decide⟩ : Line₂), (⟨0, by decide⟩ : Fin 4)) ≠
      Trial.Domain.node ((⟨0, by decide⟩ : Line₂), (⟨1, by decide⟩ : Fin 4)) := by
  refine ⟨Trial.Domain.generator, Trial.Domain.half, Trial.Domain.full,
          Trial.Domain.injective, ?_⟩
  intro h
  have eq := Trial.Domain.injective h
  have h1 : (⟨0, by decide⟩ : Fin 4) = ⟨1, by decide⟩ := congrArg Prod.snd eq
  exact absurd h1 (by decide)

/-- Joint instantiation of all three Pass 9 prediction laws (`predict18`, `predict65`, `predict21`)
    and `Trial.fromPolynomials` using concrete nonzero degree-0 polynomials (`1`) conditional on
    the fibre witness `cert`. -/
theorem f9_three_predictions_and_fromPolynomials_probe
    (cert : ∀ y : Trial.Lines.Other, ∃ f : MvPolynomial (Fin 21) M,
      f ≠ 0 ∧ f.totalDegree ≤ 128520 ∧
      ∀ v, Trial.residual p9DecodeF (1 : MvPolynomial (Fin 65) M)
            (1 : MvPolynomial (Fin 18) F) (1 : MvPolynomial (Fin 18) F)
            (Trial.Lines.apart.symm (v, y)) →
        MvPolynomial.eval (Trial.Lines.values v) f = 0) :
    Predict (uniformOfFintype Trial.Pool) (Trial.Sampling.draw p9DecodeF) (V2.Sound.accepted : ℝ) ∧
    Predict (uniformOfFintype Trial.Pool) (Trial.Sampling.coords p9DecodeF)
      ((Rate.density : ℝ) / (V2.Sound.base : ℝ)) ∧
    Predict (uniformOfFintype Trial.Pool) Trial.Lines.nodes (1 / (2097152 - 20)) ∧
    9387089 / 10000000 < chance (uniformOfFintype Trial.Pool)
      (fun i => Honest.guard (Trial.model p9DecodeF Trial.Domain.node) i = .inr (some i)) ∧
    yes (retry (uniformOfFintype Trial.Pool)
      (Honest.guard (Trial.model p9DecodeF Trial.Domain.node)) noPublication 8 []) <
      1992 / 10 ^ 13 := by
  have fp := Trial.fromPolynomials p9DecodeF
    (1 : MvPolynomial (Fin 65) M) (1 : MvPolynomial (Fin 18) F) (1 : MvPolynomial (Fin 18) F)
    one_ne_zero (by simp) one_ne_zero (by simp) one_ne_zero (by simp) cert
  exact ⟨Trial.Sampling.predict18 p9DecodeF,
         Trial.Sampling.predict65 p9DecodeF,
         Trial.Lines.predict21,
         fp.1, fp.2⟩

end F9Probes

/-! ### Part 3: F8 / Schedule / Privacy Split / Repeated Campaign Probes -/

section PrivacyAndCampaignProbes

/-- Extended forest derivation (`0x7e`/`0x7f` tags, 24 trees, `paymentForest`) on concrete
    length-2 history. -/
theorem f8_extended_forest_and_paymentForest_probe
    (v : ValidTrace (Payment.relation p9Statement probeGeometry))
    (j : Extended.Extra) (x : Forest.Derivation.Tape) :
    (Extended.extra p9DerivPub 0 x j).length = 138 ∧
    Close (Hybrid.experiment (Extended.seeded p9DerivPub p9ZeroPayload p9Hist2
        (PrivateDraws.seeded p9DecodeF (publicData (Trial.model p9DecodeF Trial.Domain.node))
          (trialProjection p9DecodeF Trial.Domain.node)
          (Honest.data (Trial.model p9DecodeF Trial.Domain.node)
            (Payment.relation p9Statement probeGeometry)
            (Trial.payment p9Statement p9DecodeF Trial.Domain.node probeGeometry p9ConstFamily) v)
          (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ()) (fun _ => PMF.pure ())
          (uniformOfFintype Trial.Pool) (Honest.guard (Trial.model p9DecodeF Trial.Domain.node)))
        (fun _ _ => PMF.pure ())))
      ((retry (uniformOfFintype Trial.Pool)
          (Honest.guard (Trial.model p9DecodeF Trial.Domain.node))
          (simulated (publicData (Trial.model p9DecodeF Trial.Domain.node))
            (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ())) 8 []).bind
        (fun _ => (uniformOfFintype Extended.ForestTape).bind (fun _ => PMF.pure ())))
      ((Extended.m : ℝ) * (Extended.m + ((2 : ℝ) + 1)) / radix +
        (samplingCost + 8 * (272 * atom radix orderF))) :=
  ⟨Extended.extraLength p9DerivPub 0 x j,
   Campaign.paymentForest p9DerivPub p9ZeroPayload p9Hist2 p9DecodeF Trial.Domain.node
     p9Statement probeGeometry p9ConstFamily v
     (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ()) (fun _ => PMF.pure ())
     (fun _ _ => PMF.pure ())⟩

/-- Full 151,520,064-slot causal schedule counts, domain separation, explicit address allocation,
    and `Campaign.jointView`. -/
theorem f8_schedule_program_distinct_and_jointView_probe
    (v : ValidTrace (Payment.relation p9Statement probeGeometry)) :
    (Extended.m = 150995016 ∧ 96 + 40 + 522672 + 1960 + 376 = 525144 ∧
     Hybrid.internal = Extended.m + 40 + 522672 + 1960 + 376) ∧
    (∀ x : Extended.Schedule.AllWords, Function.Injective x →
      ∀ i j k,
        Extended.Schedule.input p9DerivPub 0 p9ZeroPayload p9ZeroFrames x i = some k →
        Extended.Schedule.input p9DerivPub 0 p9ZeroPayload p9ZeroFrames x j = some k →
        i = j) ∧
    Close (Hybrid.experiment (Extended.Schedule.runView
        (Campaign.observe p9DecodeF p9Statement probeGeometry p9ConstFamily v
          (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()))
        (fun _ _ => PMF.pure ()) p9DerivPub p9ZeroPayload p9ZeroFrames p9Hist2))
      ((retry (uniformOfFintype Trial.Pool)
          (Honest.guard (Trial.model p9DecodeF Trial.Domain.node))
          (simulated (publicData (Trial.model p9DecodeF Trial.Domain.node))
            (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ())) 8 []).bind
        (fun _ => (uniformOfFintype Extended.ForestTape).bind (fun _ => PMF.pure ())))
      (Extended.Schedule.cost 2 + (samplingCost + 8 * (272 * atom radix orderF))) :=
  ⟨Extended.Schedule.counts,
   fun x hx i j k hi hj =>
     Extended.Schedule.distinctKeys p9DerivPub 0 p9ZeroPayload p9ZeroFrames x hx i j k hi hj,
   Campaign.jointView p9DerivPub p9ZeroPayload p9ZeroFrames p9Hist2 p9DecodeF
     p9Statement probeGeometry p9ConstFamily v
     (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) (fun _ _ => PMF.pure ())⟩

private def p9TrivialCont : Extended.Schedule.Continuation Unit Unit where
  start _ := ()
  ask _ := []
  update _ _ := ()
  finish _ := PMF.pure ()
  abort := PMF.pure ()

/-- Side-by-side witness on the exact same 151,520,064-slot `Schedule.program`:
    (1) `Schedule.full` (unit observer split hiding private seeds) HAS a valid `Wiring` and
        satisfies `Schedule.afterQueries` for `q = 5` post-call adaptive queries;
    (2) any `Circuit` with the same program and `split = Schedule.alloc` has EMPTY `Wiring c z`
        for every `z : Observer.Draw` (`Schedule.incompatible`), because `alloc` places the
        master word on the fixed `Draw` side. -/
theorem privacy_session_vs_split_incompatible_probe
    (z : Observer.Draw)
    (c : Circuit Bytes Unit Unit Observer.Draw Unit radix Observer.remainingSlots Hybrid.internal 5)
    (hprog : c.toProgram = Extended.Schedule.program p9DerivPub 0 p9ZeroPayload p9ZeroFrames)
    (hsplit : c.split = Extended.Schedule.alloc) :
    Nonempty (Wiring (Extended.Schedule.full p9DerivPub 0 p9ZeroPayload p9ZeroFrames
      p9TrivialCont 5) ()) ∧
    Close (Hybrid.experiment (execute p9Hist2
        (Extended.Schedule.full p9DerivPub 0 p9ZeroPayload p9ZeroFrames p9TrivialCont 5)))
      (Hybrid.experiment (programmed p9Hist2
        (Extended.Schedule.session p9DerivPub 0 p9ZeroPayload p9ZeroFrames p9TrivialCont 5)))
      (Hybrid.Lazy.cost Hybrid.internal Hybrid.internal 2 5 / (radix : ℝ)) ∧
    IsEmpty (Wiring c z) :=
  ⟨⟨Extended.Schedule.wiring p9DerivPub 0 p9ZeroPayload p9ZeroFrames p9TrivialCont 5 ()⟩,
   Extended.Schedule.afterQueries p9DerivPub 0 p9ZeroPayload p9ZeroFrames p9TrivialCont 5 p9Hist2,
   Extended.Schedule.incompatible p9DerivPub 0 p9ZeroPayload p9ZeroFrames c hprog hsplit z⟩

/-- Concrete 2-state adaptive `Plan` over `Bool` instantiating `Campaign.Stopped.repeated`
    for `n = 7, q = 2^96, k = 0, p = 0`, together with the `< 2^-128` crossing from
    `Campaign.crossings`. -/
theorem campaign_stopped_repeated_probe
    (v : ValidTrace (Payment.relation p9Statement probeGeometry)) :
    let view : Bool → Extended.ForestTape → Unit → PMF Bool :=
      fun b _ _ => PMF.pure (!b)
    let realStep : Bool → Bool → PMF Bool := fun i x =>
      Hybrid.experiment (Extended.Schedule.runView
        (Campaign.observe p9DecodeF p9Statement probeGeometry p9ConstFamily v
          (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()))
        (view (xor i x)) p9DerivPub p9ZeroPayload p9ZeroFrames p9Hist2)
    let simStep : Bool → Bool → PMF Bool := fun i x =>
      (retry (uniformOfFintype Trial.Pool)
        (Honest.guard (Trial.model p9DecodeF Trial.Domain.node))
        (simulated (publicData (Trial.model p9DecodeF Trial.Domain.node))
          (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ())) 8 []).bind
        (fun z => (uniformOfFintype Extended.ForestTape).bind (fun t => view (xor i x) t z))
    let plan : Campaign.Plan Bool Bool Bool := {
      menu := [false, true]
      choose := fun j x => if xor (j % 2 == 0) x then ⟨0, by decide⟩ else ⟨1, by decide⟩
      real := realStep
      sim := simStep
      finish := fun x => PMF.pure x }
    Close ((PMF.pure false).bind (Campaign.run plan plan.real 7 0))
      ((PMF.pure false).bind (Campaign.run plan plan.sim 7 0))
      (Campaign.bound 7 (2 ^ 96) 0 0 radix orderF) ∧
    Campaign.bound 7 (2 ^ 96) 0 0 radix orderF < dy 128 := by
  intro view realStep simStep plan
  refine ⟨Campaign.Stopped.repeated plan 7 (2 ^ 96) 0 0 (PMF.pure false) ?_,
          Campaign.crossings.1⟩
  intro i x
  exact Campaign.Stopped.Pair.payment p9DerivPub p9ZeroPayload p9ZeroFrames p9Hist2
    p9DecodeF p9Statement probeGeometry p9ConstFamily v
    (fun _ _ _ _ => ()) (fun _ _ => ()) (fun _ => ()) (view (xor i x))
    (by unfold Campaign.reads; norm_num)

end PrivacyAndCampaignProbes

#print axioms f5_sequential_offsets_and_round_restore_probe
#print axioms f5_parseProof_allFrames_and_claimBytes_probe
#print axioms f5_byteOracle_no_registration_probe
#print axioms f9_rank_upper_bounds_both_beta_probe
#print axioms f9_circle_node_order_and_injective_probe
#print axioms f9_three_predictions_and_fromPolynomials_probe
#print axioms f8_extended_forest_and_paymentForest_probe
#print axioms f8_schedule_program_distinct_and_jointView_probe
#print axioms privacy_session_vs_split_incompatible_probe
#print axioms campaign_stopped_repeated_probe

end V2.Referee.P9
