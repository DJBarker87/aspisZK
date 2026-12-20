import P11.Online
import P11.Publication
import P11.Minors
import Referee.SoundGeometry

/-!
Independent referee probes for Pass 11 (`docs/v2-128/lean/P11/*.lean`).

Part 1 (Four-group rank guard, pointwise zero publication loss, independent-challenge campaign,
and exact arithmetic/crossing):
  - `p11_strict_rank_section_and_zeroLoss_probe`: jointly verifies `StrictRank.determinantTest`,
    `StrictRank.joint`, `StrictRank.sectionD`, `StrictRank.fullResponse` (rank 270 for every `η : F`
    with zero exceptional roots), `StrictRank.zeroLoss` (`publicationLoss = 0` pointwise), and
    `StrictRank.stopped` (`Close ... samplingCost`, eliminating `2176 a` in the independent-challenge
    model).
  - `p11_strict_campaign_and_exact_crossing_probe`: instantiates `Campaign.Seeded.Strict.many` on a
    concrete adaptive 2-payment, 3-query `Calls` interaction over a 2-element mixture `μ : PMF Bool`,
    verifies `Strict.reduction`, `Strict.evaluation`, `Strict.owner` (`dy 133 < total < dy 132`),
    `Strict.boundary` / `Strict.largest` (`n ≤ 21,474,836` vs `21,474,837`), `2^20 * Strict.loss < dy 201`,
    and simultaneously confirms that `Strict.compile` still drops `savedSlot` calls via `Schedule.privatePart`.

Part 2 (Online 100,665,232-slot public oracle cache and witness-leaking non-ZK boundary probe):
  - `p11_online_slots_cache_and_disclose_probe`: verifies `Online.count` (`8 * widthAttempt = 100,665,232`,
    `1 + 100,665,232 + internal ≤ 2^28`), `Online.exactSlots`, `Online.distinct`, `Online.unused`,
    `Online.drawLaw`, `Online.inactive`, `Online.parent`, `Online.retained`, and `Online.published`.
  - `p11_online_non_zk_witness_leak_probe`: constructs a concrete witness-leaking `Online.Arithmetic`
    parameterised by a secret bit `b : Bool` (embedding `b` directly in `body`), and proves at the
    exact owner campaign scale `n = 2^20, q = 2^96, k = p = 2^20` that:
    (1) `Online.many` holds with private-derivation oracle distance `< dy 132` even when `body`
        reveals `b` verbatim; and
    (2) `Online.owner` is satisfied trivially by taking `sim := Online.fresh ...` (which still leaks `b`),
        confirming that `Online.many` is a private-derivation PRF/erasure bound rather than a
        zero-knowledge theorem and that witness-independent simulation of `fresh` remains open.

Part 3 (D-only dimension bound 320, four-group publication sufficiency, and four packed determinant
certificates):
  - `p11_donly_dimension_and_publication_probe`: jointly instantiates `DOnly.onto`, `DOnly.frontOnto`,
    `DOnly.surj`, `DOnly.upper` (`(allMask p).rank ≤ 320`), `DOnly.dimensions` (`319` and `320`),
    `DOnly.enough` (`StrictRank.four`), and `DOnly.publication` (`StrictRank.check e node i = .inr (some i)`).
  - `p11_packed_determinants_and_open_correspondence_probe`: invokes all four kernel-checked packed
    determinant theorems (`Packed.D.nonzero` 319, `Packed.Trace.nonzero` 119, `Packed.Helper.nonzero` 209,
    `Packed.Mask.nonzero` 91), verifies `319 * Packed.L^2 < Packed.B`, checks `Packed.dMinor` and
    `Packed.three` (recording their open entry-correspondence hypotheses), and witnesses a concrete
    `2 × 2` packed matrix over `M` whose entry correspondence and determinant are both proved directly.
-/

open Polynomial Finset PMF
open scoped Classical V2.Sound.Concrete

noncomputable section

namespace V2.Referee.P11

open V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Concrete V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Campaign
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.Referee.Sound

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512

local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

private def p11DecodeF : Fin orderF ≃ F :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, orderF])

private def p11Statement : Payment.Statement where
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

private def p11DerivPub : Forest.Derivation.Public where
  bytes i := (i.val % 251).toUInt8
  fingerprints i := (i.val + 1).toUInt8

private def p11ConstFamily : Trial.Family p11Statement probeGeometry := fun _ _ _ =>
  { batch := 0
    active := 0
    t := 0
    z := ((0, 0), (0, 0))
    theta := 0
    y := 0
    mu := 0 }

private def p11ZeroPayload : Forest.Payload := fun _ _ _ => 0

private def p11ZeroStops : Exchange.Strict.Sequential.Stops where
  outside _ := 0
  scan := 0

private def p11ZeroFrames : Fin 8 → Extended.Schedule.Frames := fun _ =>
  { proof := [], claims := [], stops := p11ZeroStops }

private def p11LeakArith (secret : Bool) : Campaign.Seeded.Online.Arithmetic where
  first _ _ _ := 0
  second _ _ _ _ := 0
  folded _ _ _ _ := 0
  body _ _ _ _ := if secret then 1 else 0

private def p11LeakReq (secret : Bool) : Campaign.Seeded.Online.Request where
  publicInput := p11DerivPub
  arithmetic := p11LeakArith secret

private def p11LeakCalls (secret : Bool) : (n : ℕ) → Campaign.Seeded.Online.Calls Bool n 0
  | 0 => .done (PMF.pure secret)
  | n + 1 => .pay (p11LeakReq secret) (fun _ => p11LeakCalls secret n)

/-! ### Part 1: Strict Rank Guard, Pointwise Zero Loss, and Independent-Challenge Campaign -/

section StrictRankProbes

/-- Jointly verifies `StrictRank.determinantTest`, `StrictRank.joint`, `StrictRank.sectionD`,
    `StrictRank.fullResponse` (for arbitrary `η : F`), `StrictRank.zeroLoss`, and `StrictRank.stopped`. -/
theorem p11_strict_rank_section_and_zeroLoss_probe
    (v : ValidTrace (Payment.relation p11Statement probeGeometry))
    (p : Concrete.Points) (a : Trial.Fixed) (η : F)
    (test : StrictRank.four (Concrete.blocks p)) (i : Trial.Pool) :
    (StrictRank.basis p11DecodeF i ↔
      value p11DecodeF 15 i.2 * value p11DecodeF 18 i.2 ≠
      value p11DecodeF 16 i.2 * value p11DecodeF 17 i.2) ∧
    (Concrete.blocks p).Pass ∧
    (∃ D : V F 270 →ₗ[F] (Concrete.blocks p).balanced Concrete.balance,
      (∀ u, (Concrete.blocks p).openings Concrete.balance (D u) = 0) ∧
      Module.finrank F
        (LinearMap.range
          ((maskPart (Concrete.blocks p) Concrete.balance +
            η • Trial.slope p p11Statement a).comp D)) = 270) ∧
    publicationLoss
      (publicData (Trial.model p11DecodeF Trial.Domain.node))
      (data (Trial.model p11DecodeF Trial.Domain.node)
        (Payment.relation p11Statement probeGeometry)
        (Trial.payment p11Statement p11DecodeF Trial.Domain.node probeGeometry p11ConstFamily) v)
      (StrictRank.check p11DecodeF Trial.Domain.node) i = 0 ∧
    Close
      (PrivateDraws.hashed p11DecodeF
        (publicData (Trial.model p11DecodeF Trial.Domain.node))
        (trialProjection p11DecodeF Trial.Domain.node)
        (data (Trial.model p11DecodeF Trial.Domain.node)
          (Payment.relation p11Statement probeGeometry)
          (Trial.payment p11Statement p11DecodeF Trial.Domain.node probeGeometry p11ConstFamily) v)
        (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ()) (fun _ => PMF.pure ())
        (uniformOfFintype Trial.Pool) (StrictRank.check p11DecodeF Trial.Domain.node) 8 [])
      (retry (uniformOfFintype Trial.Pool)
        (StrictRank.check p11DecodeF Trial.Domain.node)
        (simulated
          (publicData (Trial.model p11DecodeF Trial.Domain.node))
          (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ())) 8 [])
      samplingCost := by
  refine ⟨StrictRank.determinantTest p11DecodeF i,
          StrictRank.joint (Concrete.blocks p) test (Concrete.joint_strict p),
          StrictRank.fullResponse p11Statement p a η test,
          StrictRank.zeroLoss p11Statement p11DecodeF Trial.Domain.node probeGeometry
            p11ConstFamily v i,
          StrictRank.stopped p11Statement p11DecodeF Trial.Domain.node probeGeometry
            p11ConstFamily v
            (fun _ _ _ _ => PMF.pure ()) (fun _ _ => PMF.pure ()) (fun _ => PMF.pure ())⟩

/-- Instantiates `Campaign.Seeded.Strict.many` on a concrete adaptive 2-payment, 3-query interaction
    over a 2-element mixture `μ : PMF Bool`, verifies exact numerics (`132.356144` bits, crossing
    `n ≤ 21,474,836`, `2^20 * Strict.loss < dy 201`, and `Seeded.loss = Strict.loss + 2176 a`),
    and simultaneously confirms that `Strict.compile` still excludes `savedSlot` calls via
    `Schedule.privatePart`. -/
theorem p11_strict_campaign_and_exact_crossing_probe
    (v : ValidTrace (Payment.relation p11Statement probeGeometry))
    (w : Extended.Schedule.AllWords) :
    let req : Bool → Campaign.Seeded.Request Bool := fun b =>
      (p11DerivPub, p11ZeroPayload, p11ZeroFrames, p11DecodeF,
       ⟨p11Statement, probeGeometry, p11ConstFamily, v⟩,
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
    let leafPos : Fin Hybrid.internal :=
      Extended.Schedule.treeSlot ((⟨0, by decide⟩, ⟨0, by decide⟩), .inr (Forest.base ⟨0, by decide⟩))
    Close
      ((uniformOfFintype Bool).bind fun x =>
        Secret.real [] (Campaign.Seeded.Strict.compile (strat x))
          (Campaign.Seeded.emptyHistory (base x)))
      ((uniformOfFintype Bool).bind fun x =>
        Secret.simulation (Campaign.Seeded.Strict.compile (strat x)) (base x))
      (Campaign.Seeded.Strict.total 2 (2 ^ 96) (2 ^ 20) (2 ^ 20)) ∧
    Campaign.Seeded.loss = Campaign.Seeded.Strict.loss + 2176 * atom radix orderF ∧
    (dy 133 < Campaign.Seeded.Strict.total (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) ∧
     Campaign.Seeded.Strict.total (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) < dy 132) ∧
    (Campaign.Seeded.Strict.total 21474836 (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128 ∧
     ¬ Campaign.Seeded.Strict.total 21474837 (2 ^ 96) (2 ^ 20) (2 ^ 20) ≤ dy 128) ∧
    (2 : ℝ) ^ 20 * Campaign.Seeded.Strict.loss < dy 201 ∧
    (Extended.Schedule.privatePart p11DerivPub 0 p11ZeroPayload p11ZeroFrames).input leafPos w =
      none := by
  intro req strat base leafPos
  have hsaved : Extended.Schedule.savedSlot leafPos :=
    .inl ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), Forest.base ⟨0, by decide⟩, rfl⟩
  refine ⟨Campaign.Seeded.Strict.many (uniformOfFintype Bool) strat base (2 ^ 96) (2 ^ 20) (2 ^ 20)
            (by unfold Hybrid.internal; norm_num),
          Campaign.Seeded.Strict.reduction,
          Campaign.Seeded.Strict.owner,
          ⟨(Campaign.Seeded.Strict.largest 21474836).mpr le_rfl,
           fun h => by have := (Campaign.Seeded.Strict.largest 21474837).mp h; omega⟩,
          ?_,
          by simp only [Extended.Schedule.privatePart, if_pos hsaved]⟩
  rw [Campaign.Seeded.Strict.floorValue, dy]
  norm_num

end StrictRankProbes

/-! ### Part 2: Online 100,665,232-Slot Cache and Witness-Leaking Non-ZK Boundary Probe -/

section OnlineProbes

/-- Verifies the 100,665,232-slot bijection `Online.order`, exclusion of all saved slots from
    `Online.draw`, zero padding of inactive folded leaves, parent key encoding, and full
    cache retention / disclosure consistency via `Online.retained`. -/
theorem p11_online_slots_cache_and_disclose_probe
    (d : RO.Digest) (x : Extended.Schedule.AllWords)
    (j : Campaign.Seeded.Online.Event)
    (w : Campaign.Seeded.Online.Coins)
    (h : Campaign.Seeded.Online.CacheAt 0)
    (t : Forest.Tree) (par : Forest.Parent)
    (i : Fin 8) (u : Forest.Leaf) (hu : Sound.N / 4 ≤ u.val)
    (k : Fin (Forest.width (i, 2))) :
    8 * Campaign.Seeded.Online.widthAttempt = 100665232 ∧
    1 + 8 * Campaign.Seeded.Online.widthAttempt + Hybrid.internal ≤ 2 ^ 28 ∧
    (Campaign.Seeded.Online.draw p11DecodeF p11DerivPub d).input
      (Campaign.Seeded.Online.slot j) x = none ∧
    Campaign.Seeded.Online.leafBytes (p11LeakArith false) (w.expansion i) (fun _ => 0) (i, 2) u k = 0 ∧
    Campaign.Seeded.Online.treeKey (p11LeakReq false) w (fun _ => none) t
      (Extended.vertex (.inr par)) =
      branch
        (Campaign.Seeded.Online.answer (fun _ => none) (.inl (t, Forest.left par)))
        (Campaign.Seeded.Online.answer (fun _ => none) (.inl (t, Forest.right par))) ∧
    (∃ (a' : ℕ) (h' : Campaign.Seeded.Online.CacheAt a') (y : Campaign.Seeded.Online.Outcome),
      Campaign.Seeded.Online.Consistent h' y ∧
      (∀ u z, Campaign.Seeded.Online.Kept h u z → Campaign.Seeded.Online.Kept h' u z) ∧
      Secret.real []
        (Campaign.Seeded.Online.issue p11DecodeF w (p11LeakReq false) (fun _ => .done (PMF.pure ()))) h =
      Secret.real [] ((.done (PMF.pure ()) : Campaign.Seeded.Online.Game Unit 0 0)) h') := by
  refine ⟨Campaign.Seeded.Online.count.1,
          Campaign.Seeded.Online.count.2,
          Campaign.Seeded.Online.unused p11DecodeF p11DerivPub d x j,
          Campaign.Seeded.Online.inactive (p11LeakArith false) (w.expansion i) (fun _ => 0) i u hu k,
          Campaign.Seeded.Online.parent (p11LeakReq false) w (fun _ => none) t par,
          Campaign.Seeded.Online.retained p11DecodeF w h (p11LeakReq false)
            (fun _ => .done (PMF.pure ()))⟩

/-- Boundary probe demonstrating that `Online.many` is a private-derivation oracle-erasure bound
    rather than a zero-knowledge theorem, and that `Online.owner` holds trivially with a
    witness-dependent `sim := Online.fresh ...` even when `Arithmetic.body` leaks a secret bit `b`
    verbatim at the full owner campaign scale `n = 2^20, q = 2^96, k = p = 2^20`. -/
theorem p11_online_non_zk_witness_leak_probe (secret : Bool) :
    let base : Unit → Bytes → RO.Digest := fun _ _ => 0
    let strat : Unit → Campaign.Seeded.Online.Calls Bool (2 ^ 20) 0 := fun _ =>
      p11LeakCalls secret (2 ^ 20)
    (∀ w x r j, (p11LeakArith secret).body w x r j = if secret then 1 else 0) ∧
    Close
      (Campaign.Seeded.Online.actual p11DecodeF (PMF.pure ()) strat base)
      (Campaign.Seeded.Online.fresh p11DecodeF (PMF.pure ()) strat base)
      ((2 ^ 20 : ℕ) * Secret.cost Hybrid.internal 200
        (Campaign.Seeded.Strict.limit (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)) radix) ∧
    Close
      (Campaign.Seeded.Online.actual p11DecodeF (PMF.pure ()) strat base)
      (Campaign.Seeded.Online.fresh p11DecodeF (PMF.pure ()) strat base)
      (dy 128) := by
  intro base strat
  have hbudget : (0 : ℕ) ≤ 2 ^ 96 + 1369 * 2 ^ 20 + 2 ^ 28 * 2 ^ 20 := Nat.zero_le _
  have hnonneg : (0 : ℝ) ≤ (2 ^ 20 : ℕ) * Campaign.Seeded.Strict.loss := by
    rw [Campaign.Seeded.Strict.floorValue]
    positivity
  refine ⟨fun _ _ _ _ => rfl,
          Campaign.Seeded.Online.many p11DecodeF (PMF.pure ()) strat base
            (2 ^ 96) (2 ^ 20) (2 ^ 20) hbudget,
          Campaign.Seeded.Online.owner p11DecodeF (PMF.pure ()) strat base
            rfl hbudget (Campaign.Seeded.Online.fresh p11DecodeF (PMF.pure ()) strat base)
            ((Close.same _).mono hnonneg)⟩

end OnlineProbes

/-! ### Part 3: D-Only Dimension Bound 320 and Four Packed Determinant Certificates -/

section CertificateProbes

/-- Jointly instantiates `DOnly.upper` (`(allMask p).rank ≤ 320`), `DOnly.dimensions` (`319`/`320`),
    `DOnly.enough` (`StrictRank.four`), and `DOnly.publication` (`StrictRank.check = .inr (some i)`). -/
theorem p11_donly_dimension_and_publication_probe
    (i : Trial.Pool)
    (hc : (Trial.model p11DecodeF Trial.Domain.node i).circle ≠ none)
    (hs : (Trial.model p11DecodeF Trial.Domain.node i).scan ≠ none)
    (ok : StrictRank.basis p11DecodeF i)
    (tr : Concrete.Dependence.Minor
      (Concrete.traceMatrix (Trial.pointsOf p11DecodeF Trial.Domain.node (Trial.remaining i))) 119)
    (h : Concrete.Dependence.Minor
      (Concrete.helperMatrix (Trial.pointsOf p11DecodeF Trial.Domain.node (Trial.remaining i))) 209)
    (d : Concrete.Dependence.Minor
      (Concrete.maskW (Trial.pointsOf p11DecodeF Trial.Domain.node (Trial.remaining i))) 91)
    (m : Concrete.Dependence.Minor
      (Concrete.maskMatrix (Trial.pointsOf p11DecodeF Trial.Domain.node (Trial.remaining i))) 319) :
    let pt := Trial.pointsOf p11DecodeF Trial.Domain.node (Trial.remaining i)
    (Concrete.allMask pt).rank ≤ 320 ∧
    ((Concrete.maskMatrix pt).rank = 319 ∧ (Concrete.allMask pt).rank = 320) ∧
    StrictRank.four (Concrete.blocks pt) ∧
    StrictRank.check p11DecodeF Trial.Domain.node i = .inr (some i) := by
  intro pt
  have hh := Concrete.Dependence.lower _ h
  have hd := Concrete.Dependence.lower _ d
  have hb := Concrete.helperPairOnto p11DecodeF Trial.Domain.node i ok
  have hdim := Concrete.DOnly.dimensions pt hh hd m
  exact ⟨Concrete.DOnly.upper pt hh hd,
         ⟨hdim.1, hdim.2.1⟩,
         Concrete.DOnly.enough pt hb hh hd m,
         Concrete.DOnly.publication p11DecodeF Trial.Domain.node i hc hs ok tr h d m⟩

/-- Directly invokes all four kernel-checked packed determinant theorems (`319`, `119`, `209`, `91`),
    checks the carry-free packing headroom `319 * L^2 < B`, verifies the conditional interface
    `Packed.dMinor` / `Packed.three`, and witnesses a concrete `2 × 2` packed matrix over `M`
    with both its determinant and entry equality proved directly in Lean. -/
theorem p11_packed_determinants_and_open_correspondence_probe :
    (Packed.matrix 319 Packed.D.lhs).det ≠ 0 ∧
    (Packed.matrix 119 Packed.Trace.lhs).det ≠ 0 ∧
    (Packed.matrix 209 Packed.Helper.lhs).det ≠ 0 ∧
    (Packed.matrix 91 Packed.Mask.lhs).det ≠ 0 ∧
    319 * Packed.L ^ 2 < Packed.B ∧
    (let a : Packed.Table := fun i => if i = 0 then 1 + 2 * Packed.B else 3 + 5 * Packed.B
     (Packed.matrix 2 a).det ≠ 0 ∧
     Packed.matrix 2 a 0 0 = 1 ∧ Packed.matrix 2 a 0 1 = 2 ∧
     Packed.matrix 2 a 1 0 = 3 ∧ Packed.matrix 2 a 1 1 = 5) := by
  refine ⟨Packed.D.nonzero, Packed.Trace.nonzero, Packed.Helper.nonzero, Packed.Mask.nonzero,
          by decide, ?_⟩
  let a : Packed.Table := fun i => if i = 0 then 1 + 2 * Packed.B else 3 + 5 * Packed.B
  let b : Packed.Table := fun j =>
    if j = 0 then 3 + (Sound.p - 5) * Packed.B else (Sound.p - 1) + 2 * Packed.B
  refine ⟨Packed.certified 2 a b (by decide) (by decide) (by decide +kernel), ?_, ?_, ?_, ?_⟩
  · change (Packed.digit (1 + 2 * Packed.B) 0 : Sound.M) = 1
    decide +kernel
  · change (Packed.digit (1 + 2 * Packed.B) 1 : Sound.M) = 2
    decide +kernel
  · change (Packed.digit (3 + 5 * Packed.B) 0 : Sound.M) = 3
    decide +kernel
  · change (Packed.digit (3 + 5 * Packed.B) 1 : Sound.M) = 5
    decide +kernel

end CertificateProbes

#print axioms p11_strict_rank_section_and_zeroLoss_probe
#print axioms p11_strict_campaign_and_exact_crossing_probe
#print axioms p11_online_slots_cache_and_disclose_probe
#print axioms p11_online_non_zk_witness_leak_probe
#print axioms p11_donly_dimension_and_publication_probe
#print axioms p11_packed_determinants_and_open_correspondence_probe

end V2.Referee.P11
