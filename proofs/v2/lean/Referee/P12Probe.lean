import P12.Result
import P12.Hashed
import P12.Liveness
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 12 (`docs/v2-128/lean/P12/*.lean`).

Part 1 (Zero knowledge, witness-leak rerun, and `Wire.ownerView` boundary):
  - `p12_witness_leak_projected_and_adaptive_probe`: reruns the predecessor's witness-leaking
    `Online.Arithmetic` (`p12LeakArith secret`, embedding `secret : Bool` verbatim in every
    `body` word) against Pass 12 at the owner campaign scale `n = 2^20, q = 2^96, k = p = 2^20`,
    proving that:
    (1) `Wire.projectedView` STILL holds unconditionally with bound `2^20 * Strict.loss < dy 201`
        even with `p12LeakArith secret` attached to `Online.Witness`, because `projectedCampaign`
        never reads `w.2.2.2 : Arithmetic`;
    (2) `Wire.adaptiveView` STILL holds unconditionally for `p12LeakArith secret`, because
        `exposureCost` absorbs the discrepancy into `min 1 (subtotal + exposureCost)`; and
    (3) the leaking `Online.body` produces distinct byte payloads on row 16 (`secret = true` vs
        `false`).
  - `p12_ownerView_blocks_distinguishable_leak_probe`: verifies that `Wire.interact` is
    syntactically witness-independent (identical across arbitrary witnesses `w0, w1`), and proves
    that for any adaptive `Client` and test `T` separating `Wire.real ... w0 t` from
    `Wire.real ... w1 t` by more than `2 * dy 128`, it is mathematically impossible for both
    `w0` and `w1` to satisfy `Wire.ownerView`'s hypothesis `exposureCost ≤ residual`.

Part 2 (Simulator format, domain extension, lazy consistency, and `publish` conflict boundary):
  - `p12_wire_simulator_format_and_publish_conflict_probe`: jointly verifies `Wire.statementBytes`
    (`2,037` bytes), `Wire.simulatorSize` (`65,372` bytes), `Wire.simulatorFormat`
    (`Sequential.format` on every output in the simulator's support), `Wire.enlarge`,
    `Wire.consistent`, and `Online.deferredIssue`, and proves concretely that `Online.publish h o`
    retains a prior store entry `h k = some v0` even when `released o` maps `k` to `v1 ≠ v0`.

Part 3 (Hashed guard coupling, exposure reduction, and exact campaign residual arithmetic):
  - `p12_hashed_guard_coupling_and_residual_probe`: jointly instantiates `Online.hashedGuard`
    (coupling the 8 `(live, verdict)` guard decisions under a single sampled oracle up to
    `collisions`), `Online.compare`, `Wire.available` (`dy 129 < residual < dy 128`),
    `Wire.ownerView`, and verifies tight decimal enclosures on `residual` and `residual / 2^20`.

Part 4 (4th minor degree, combined node degree, and uniform independent-pool publication liveness):
  - `p12_publication_degrees_and_uniform_liveness_probe`: jointly verifies
    `Concrete.Fibre.Four.degree` (`≤ 99,566`), `Concrete.Fibre.Four.polynomial`,
    `Concrete.Fibre.Four.testNodes` (`≤ 188,190`), `Honest.Trial.Four.upper`
    (`cost < 897443 / 10^7`), `Packed.Eval.uniform` (`> 9102557 / 10^7` per attempt and
    `< 4208 / 10^12` 8-attempt failure), and `Online.liveness` (`yes (aborted e w u) < 4208 / 10^12`
    uniformly over every valid witness `w` and complementary coordinates `u`).

Part 5 (All 167,884 symbolic minor entries proved in Lean with zero external script premises):
  - `p12_all_167884_entries_and_minor_tests_probe`: directly invokes `Packed.Eval.directEntries`
    (`319^2 = 101,761`), `Packed.Eval.traceEntries` (`119^2 = 14,161`),
    `Packed.Eval.helperEntries` (`209^2 = 43,681`), `Packed.Eval.maskEntries` (`91^2 = 8,281`),
    and `Packed.Eval.tests : Honest.Trial.Four.Tests`, verifying `101,761 + 14,161 + 43,681 + 8,281 = 167,884`.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P12

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Campaign.Seeded V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.Referee.Sound

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p12DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p12Addr (b : Fin 256) : Payment.Address := fun _ => b

private def p12PubData : Payment.Public where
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
  frontier := Payment.emptyAt
  after j := if j = 0 then (fun _ => 3) else Payment.emptyAt j
  pool := p12Addr ⟨1, by decide⟩
  domain := p12Addr ⟨2, by decide⟩
  payout := p12Addr ⟨3, by decide⟩
  destination := p12Addr ⟨4, by decide⟩
  livePool := p12Addr ⟨1, by decide⟩
  liveDomain := p12Addr ⟨2, by decide⟩
  sequenceNumber := 0
  next := 1
  current := Payment.emptyAt 20

private theorem p12PubValid : Payment.validPublic p12PubData := by
  have hne : ∀ (a : Fin 256), a.val ≠ 0 → p12Addr a ≠ 0 := by
    intro a ha h
    have h0 := congrFun h ⟨0, by decide⟩
    exact ha (congrArg Fin.val h0)
  refine ⟨⟨hne _ (by decide), hne _ (by decide), by decide,
           ⟨fun h => absurd h (by decide), fun h => absurd h (hne _ (by decide))⟩,
           fun _ => ⟨by decide, by decide, hne _ (by decide)⟩⟩,
          ⟨rfl, rfl, rfl, by decide, rfl, fun j _ hj => ?_⟩,
          ⟨by decide, fun _ => rfl, fun _ _ _ => rfl⟩,
          ⟨by decide, fun h => absurd h (by decide), fun j _ hbit => ?_⟩⟩
  · have hc : Payment.carry p12PubData.toStatement = 0 := by decide
    rw [hc] at hj ⊢
    simp [p12PubData, hj]
  · have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      simp [p12PubData] at hbit
    simp [p12PubData, hj0]

private def p12Envelope : Exchange.Strict.Run.Envelope where
  anchorSequence := ⟨0, by decide⟩
  delivery := p12Addr ⟨5, by decide⟩
  expiry := ⟨0, by decide⟩

private def p12PublicPayment : Wire.PublicPayment where
  data := p12PubData
  valid := p12PubValid
  envelope := p12Envelope
  fingerprints i := (i.val + 1).toUInt8

private def p12ConstFamily :
    Extended.Schedule.Rest → Trial.Family (Wire.statement p12PublicPayment).statement probeGeometry :=
  fun _ _ _ _ =>
    { batch := 0
      active := 0
      t := 0
      z := ((0, 0), (0, 0))
      theta := 0
      y := 0
      mu := 0 }

private def p12LeakArith (secret : Bool) : Online.Arithmetic where
  first _ _ _ := 0
  second _ _ _ _ := 0
  folded _ _ _ _ := 0
  body _ _ _ _ := if secret then 1 else 0

private def p12LeakWitness (v : ValidTrace (Payment.relation (Wire.statement p12PublicPayment).statement probeGeometry))
    (secret : Bool) : Online.Witness (Wire.statement p12PublicPayment) :=
  ⟨probeGeometry, v, p12ConstFamily, p12LeakArith secret⟩

private def p12PayClient : (n : ℕ) → Wire.Client Unit Bool n 0
  | 0 => .done (PMF.pure false)
  | n + 1 => .pay () (fun _ => p12PayClient n)

/-! ### Part 1: Zero Knowledge, Witness-Leak Rerun, and `Wire.ownerView` Boundary -/

section ZeroKnowledgeProbes

/-- Reruns the predecessor's witness-leaking `Arithmetic` (`p12LeakArith secret`) against
    Pass 12's `Wire.projectedView` and `Wire.adaptiveView` at the full owner campaign scale
    `n = 2^20, q = 2^96, k = p = 2^20`.
    Confirms that `Wire.projectedView` still holds with distance `< dy 201` (because
    `projectedCampaign` never calls `w.2.2.2 : Arithmetic`), `Wire.adaptiveView` still holds
    unconditionally (with `exposureCost` absorbing the leak into `min 1 (...)`), and the
    leaking `Online.body` writes distinct payloads on row 16 (`[1, 0, ...]` vs `[0, 0, ...]`). -/
theorem p12_witness_leak_projected_and_adaptive_probe
    (v : ValidTrace (Payment.relation (Wire.statement p12PublicPayment).statement probeGeometry))
    (secret : Bool) (wCoins : Online.Coins) (l : Online.Log) (i : Fin 8) :
    let family : Unit → Wire.PublicPayment := fun _ => p12PublicPayment
    let wit : (u : Unit) → Online.Witness (Wire.statement (family u)) :=
      fun _ => p12LeakWitness v secret
    let t := p12PayClient (2 ^ 20)
    (∀ exp pre r j, (p12LeakArith secret).body exp pre r j = if secret then 1 else 0) ∧
    Online.body ⟨(Wire.statement p12PublicPayment).bytes, p12LeakArith true⟩ wCoins l i 16 20 ≠
      Online.body ⟨(Wire.statement p12PublicPayment).bytes, p12LeakArith false⟩ wCoins l i 16 20 ∧
    Close
      (Wire.projectedCampaign (Wire.footprint t) p12DecodeF (Wire.statement ∘ family)
        (Wire.renderPayment p12DecodeF) wit (Wire.client t) Online.start)
      (Wire.interact p12DecodeF family t Online.start)
      (dy 201) ∧
    Close
      (Wire.real p12DecodeF family wit t)
      (Wire.interact p12DecodeF family t Online.start)
      (min 1
        ((2 ^ 20 : ℕ) *
            (Secret.cost Hybrid.internal 200
              (Strict.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)) radix +
              Strict.loss) +
          Wire.exposureCost p12DecodeF family wit t)) := by
  intro family wit t
  have hloss : ((2 ^ 20 : ℕ) : ℝ) * Strict.loss ≤ dy 201 := by
    rw [Strict.floorValue, dy]
    norm_num
  have hbody :
      Online.body ⟨(Wire.statement p12PublicPayment).bytes, p12LeakArith true⟩ wCoins l i 16 20 ≠
      Online.body ⟨(Wire.statement p12PublicPayment).bytes, p12LeakArith false⟩ wCoins l i 16 20 := by
    intro h
    have h0 := congrArg (fun bs => bs[0]?) h
    simp [Online.body, Online.words, p12LeakArith, le32] at h0
    exact absurd h0 (by decide)
  exact ⟨fun _ _ _ _ => rfl,
         hbody,
         (Wire.projectedView p12DecodeF family wit t).mono hloss,
         Wire.adaptiveView p12DecodeF family wit t (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _)⟩

/-- Demonstrates that, unlike Pass 11's `Online.owner`, Pass 12's `Wire.interact` is genuinely
    witness-independent: for any fixed `Client` `t` and test `T` whose acceptance probabilities on
    `Wire.real ... w0 t` and `Wire.real ... w1 t` differ by more than `2 * dy 128`, it is
    impossible for both `w0` and `w1` to satisfy `Wire.ownerView`'s hypothesis
    `exposureCost ≤ residual`. -/
theorem p12_ownerView_blocks_distinguishable_leak_probe
    {I V : Type} {r : ℕ}
    (family : I → Wire.PublicPayment)
    (w0 w1 : (i : I) → Online.Witness (Wire.statement (family i)))
    (t : Wire.Client I V (2 ^ 20) r)
    (queries : r ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20)
    (test : V → PMF Bool)
    (sep : 2 * dy 128 <
      |yes ((Wire.real p12DecodeF family w0 t).bind test) -
       yes ((Wire.real p12DecodeF family w1 t).bind test)|) :
    ¬ (Wire.exposureCost p12DecodeF family w0 t ≤ Wire.residual ∧
       Wire.exposureCost p12DecodeF family w1 t ≤ Wire.residual) := by
  rintro ⟨h0, h1⟩
  have b0 := Wire.ownerView p12DecodeF family w0 t queries h0 test
  have b1 := Wire.ownerView p12DecodeF family w1 t queries h1 test
  have tri :
      |yes ((Wire.real p12DecodeF family w0 t).bind test) -
       yes ((Wire.real p12DecodeF family w1 t).bind test)| ≤
      |yes ((Wire.real p12DecodeF family w0 t).bind test) -
       yes ((Wire.interact p12DecodeF family t Online.start).bind test)| +
      |yes ((Wire.real p12DecodeF family w1 t).bind test) -
       yes ((Wire.interact p12DecodeF family t Online.start).bind test)| := by
    have hsplit :
        yes ((Wire.real p12DecodeF family w0 t).bind test) -
          yes ((Wire.real p12DecodeF family w1 t).bind test) =
        (yes ((Wire.real p12DecodeF family w0 t).bind test) -
          yes ((Wire.interact p12DecodeF family t Online.start).bind test)) -
        (yes ((Wire.real p12DecodeF family w1 t).bind test) -
          yes ((Wire.interact p12DecodeF family t Online.start).bind test)) := by ring
    rw [hsplit]
    exact abs_sub _ _
  linarith

end ZeroKnowledgeProbes

/-! ### Part 2: Simulator Format, Domain Extension, Consistency, and `publish` Conflict -/

section SimulatorFormatProbes

attribute [local irreducible] Wire.gather Wire.scope

/-- Jointly verifies `Wire.statementBytes`, `Wire.simulatorSize` (`65,372` bytes),
    `Wire.simulatorFormat` (`Sequential.format`), `Wire.enlarge`, `Wire.consistent`,
    `Online.deferredIssue`, and the prior-store precedence conflict in `Online.publish`. -/
theorem p12_wire_simulator_format_and_publish_conflict_probe
    (v : ValidTrace (Payment.relation (Wire.statement p12PublicPayment).statement probeGeometry))
    (z : Online.Outcome)
    (hz : z ∈ (Online.simulate p12DecodeF
      (Wire.renderPayment p12DecodeF (Wire.statement p12PublicPayment))).support)
    (i : Fin 8) (s : Sound.Sample) (k : Bytes) (v0 v1 : RO.Digest) (hne : v0 ≠ v1) :
    let family : Unit → Wire.PublicPayment := fun _ => p12PublicPayment
    let wit : (u : Unit) → Online.Witness (Wire.statement (family u)) :=
      fun _ => p12LeakWitness v false
    let t : Wire.Client Unit Bool 0 1 := .ask [0] (fun d => .done (PMF.pure (decide (d.val = 0))))
    let R := Wire.domain p12DecodeF family wit t
    let hPrior : Deferred.Store := Function.update Online.start k (some v0)
    let oDisclose : Online.Outcome :=
      .published i s (fun j => if Online.disclose i s j then some (k, v1) else none)
    List.ofFn (Wire.statement p12PublicPayment).bytes.bytes =
      Exchange.Strict.Run.publicBytes p12PublicPayment.data p12PublicPayment.envelope ∧
    (List.ofFn (Wire.statement p12PublicPayment).bytes.bytes).length = 2037 ∧
    Wire.Fits (Wire.serialise z) ∧
    Wire.Format (Wire.serialise z) ∧
    Online.campaign (insert [99] R) p12DecodeF (Wire.statement ∘ family) wit (Wire.client t) =
      Wire.real p12DecodeF family wit t ∧
    Online.simulator R p12DecodeF (Wire.statement ∘ family) (Wire.renderPayment p12DecodeF)
      (Wire.client t) Online.start =
      Wire.interact p12DecodeF family t Online.start ∧
    Online.publish hPrior oDisclose k = some v0 ∧
    Online.publish hPrior oDisclose k ≠ some v1 := by
  intro family wit t R hPrior oDisclose
  have hbytes := Wire.statementBytes p12PublicPayment
  have hlen : (List.ofFn (Wire.statement p12PublicPayment).bytes.bytes).length = 2037 := by
    rw [hbytes]
    exact (Exchange.Strict.Run.sizes _ _).2
  have hsub : R ⊆ insert [99] R := Finset.subset_insert _ _
  have hfoot : Wire.footprint t ⊆ R := fun _ h => Finset.mem_union_left _ h
  have hpub : Online.publish hPrior oDisclose k = some v0 := by
    simp [Online.publish, hPrior]
  exact ⟨hbytes, hlen,
         Wire.simulatorSize p12DecodeF p12PublicPayment z hz,
         Wire.simulatorFormat p12DecodeF (Wire.statement p12PublicPayment) z hz,
         Wire.enlarge p12DecodeF family wit t (insert [99] R) hsub,
         Wire.consistent p12DecodeF family R t Online.start hfoot,
         hpub,
         by rw [hpub]; exact fun heq => hne (Option.some.inj heq)⟩

end SimulatorFormatProbes

/-! ### Part 3: Hashed Guard Coupling, Exposure Reduction, and Residual Arithmetic -/

section HashedGuardAndResidualProbes

/-- Jointly verifies `Online.hashedGuard` (coupling the 8 `(live, verdict)` pairs under one
    sampled oracle up to `collisions`), `Online.compare`, `Wire.available`, and tight rational
    enclosures on `Wire.residual` (`2.79524e-39 < residual < 2.79525e-39`) and `residual / 2^20`. -/
theorem p12_hashed_guard_coupling_and_residual_probe
    (R : Finset Bytes) (wCoins : Online.Coins)
    (c d : Online.Request) (h g : Deferred.Store)
    (v : ValidTrace (Payment.relation (Wire.statement p12PublicPayment).statement probeGeometry))
    (kCont : Online.Outcome → Online.Calls Bool 0 0) :
    let wit := p12LeakWitness v false
    Close
      (Online.hashed R p12DecodeF wCoins c h (8 * Online.widthAttempt) Online.order.symm)
      (Online.hashed R p12DecodeF wCoins d g (8 * Online.widthAttempt) Online.order.symm)
      (Online.collisions R p12DecodeF wCoins c d h g (8 * Online.widthAttempt) Online.order.symm) ∧
    Close
      (Online.integrated R p12DecodeF (.pay (Online.request wit) kCont) h)
      ((uniformOfFintype Extended.Schedule.AllWords).bind fun x =>
        let o := Online.report p12DecodeF (Wire.renderPayment p12DecodeF (Wire.statement p12PublicPayment)) wit x
        Online.integrated R p12DecodeF (kCont o) (Online.publish h o))
      (Online.risk R p12DecodeF wit (Wire.renderPayment p12DecodeF (Wire.statement p12PublicPayment)) kCont h) ∧
    (dy 129 < Wire.residual ∧ Wire.residual < dy 128) ∧
    ((279524291430885 / 10 ^ 53 : ℝ) < Wire.residual ∧
      Wire.residual < (279524291430886 / 10 ^ 53 : ℝ)) ∧
    ((266575137549291 / 10 ^ 59 : ℝ) < Wire.residual / (2 ^ 20 : ℝ) ∧
      Wire.residual / (2 ^ 20 : ℝ) < (266575137549292 / 10 ^ 59 : ℝ)) := by
  intro wit
  refine ⟨Online.hashedGuard R p12DecodeF wCoins c d h g,
          Online.compare R p12DecodeF wit
            (Wire.renderPayment p12DecodeF (Wire.statement p12PublicPayment)) kCont h,
          Wire.available, ?_, ?_⟩
  · unfold Wire.residual
    rw [Strict.evaluation, dy]
    norm_num
  · unfold Wire.residual
    rw [Strict.evaluation, dy]
    norm_num

end HashedGuardAndResidualProbes

/-! ### Part 4: 4th Minor Degree, Node Degree, and Uniform Publication Liveness -/

section PublicationLivenessProbes

/-- Jointly verifies `Concrete.Fibre.Four.degree` (`≤ 99,566`), `Concrete.Fibre.Four.polynomial`,
    `Concrete.Fibre.Four.testNodes` (`≤ 188,190`), `Honest.Trial.Four.upper` (`< 897443 / 10^7`),
    `Packed.Eval.uniform` (`> 91.02557%` per attempt and `< 4.208e-9` 8-attempt failure), and
    `Online.liveness` (`yes (aborted e w u) < 4.208e-9` uniformly over arbitrary valid witnesses
    `w` and complementary coordinates `u`, including private sampling failures). -/
theorem p12_publication_degrees_and_uniform_liveness_probe
    (r : Fin 319 → Fin 416) (hr : Function.Injective r)
    (p : Concrete.Points) (uNodes : Fin 21 → M)
    (hFour : Concrete.Fibre.Four.allFour (Concrete.Fibre.atNodes p uNodes))
    {a : Online.Input} (w : Online.Witness a) (u : Extended.Schedule.Rest) :
    (∑ i, Concrete.Fibre.Four.cost (r i) ≤ 99566) ∧
    (∃ b : MvPolynomial (Fin 18) F, b ≠ 0 ∧ b.totalDegree ≤ 99566 ∧
      ∀ i, Honest.Trial.circleOK p12DecodeF i →
        MvPolynomial.eval (Honest.Trial.Sampling.draw p12DecodeF i) b ≠ 0 →
        Concrete.Dependence.Minor
          (Concrete.maskMatrix (Honest.Trial.fixedPoints p12DecodeF i)) 319) ∧
    (∃ f : MvPolynomial (Fin 21) M, f ≠ 0 ∧ f.totalDegree ≤ 188190 ∧
      ∀ x, MvPolynomial.eval x f ≠ 0 →
        Concrete.Fibre.Four.allFour (Concrete.Fibre.atNodes p x)) ∧
    Honest.Trial.Four.cost < 897443 / 10000000 ∧
    (9102557 / 10000000 <
      chance (uniformOfFintype Trial.Pool)
        (fun i => StrictRank.check p12DecodeF Trial.Domain.node i = .inr (some i)) ∧
     yes (retry (uniformOfFintype Trial.Pool)
        (StrictRank.check p12DecodeF Trial.Domain.node) noPublication 8 []) < 4208 / 10 ^ 12) ∧
    yes (Online.aborted p12DecodeF w u) < 4208 / 10 ^ 12 := by
  have ⟨_, _, x, hx⟩ := Packed.Eval.tests
  exact ⟨Concrete.Fibre.Four.degree r hr,
         Concrete.Fibre.Four.polynomial p12DecodeF x hx,
         Concrete.Fibre.Four.testNodes p uNodes hFour,
         Honest.Trial.Four.upper,
         Packed.Eval.uniform p12DecodeF,
         Online.liveness p12DecodeF w u⟩

end PublicationLivenessProbes

/-! ### Part 5: All 167,884 Symbolic Minor Entries Proved in Lean -/

section MinorEntriesProbes

/-- Directly invokes all four symbolic entry-correspondence theorems (`319^2 + 119^2 + 209^2 + 91^2
    = 167,884` entries) and the resulting hypothesis-free `Packed.Eval.tests` witness. -/
theorem p12_all_167884_entries_and_minor_tests_probe :
    (∀ i j : Fin 319,
      Concrete.maskMatrix (Concrete.Fibre.artificial Packed.dTest)
        (Packed.select Packed.D.rows i) (Packed.select Packed.D.columns j) =
      algebraMap M F (Packed.matrix 319 Packed.D.lhs i j)) ∧
    (∀ i j : Fin 119,
      Concrete.Fibre.Base.matrix (Concrete.Fibre.Base.sample Packed.vector) i
        (Packed.select Packed.Trace.columns j) =
      Packed.matrix 119 Packed.Trace.lhs i j) ∧
    (∀ i j : Fin 209,
      Concrete.helperMatrix (Concrete.Fibre.artificial Trial.test)
        (Packed.select Packed.Helper.rows i) (Packed.select Packed.Helper.columns j) =
      algebraMap M G (Packed.matrix 209 Packed.Helper.lhs i j)) ∧
    (∀ i j : Fin 91,
      Concrete.maskW (Concrete.Fibre.artificial Trial.test)
        (Packed.Eval.maskRow i) (Packed.Eval.idx j.val) =
      algebraMap M F (Packed.matrix 91 Packed.Mask.lhs i j)) ∧
    Nonempty Honest.Trial.Four.Tests ∧
    319 ^ 2 + 119 ^ 2 + 209 ^ 2 + 91 ^ 2 = 167884 :=
  ⟨Packed.Eval.directEntries,
   Packed.Eval.traceEntries,
   Packed.Eval.helperEntries,
   Packed.Eval.maskEntries,
   ⟨Packed.Eval.tests⟩,
   by decide⟩

end MinorEntriesProbes

#print axioms p12_witness_leak_projected_and_adaptive_probe
#print axioms p12_ownerView_blocks_distinguishable_leak_probe
#print axioms p12_wire_simulator_format_and_publish_conflict_probe
#print axioms p12_hashed_guard_coupling_and_residual_probe
#print axioms p12_publication_degrees_and_uniform_liveness_probe
#print axioms p12_all_167884_entries_and_minor_tests_probe

end V2.Referee.P12
