import Geom.Soundness
import Priv.P15.NonVacuity
import Priv.P16.Numerics
import Priv.P16.NonVacuity

/-!
# Linking ported privacy and simulation-soundness theorems with `v2Geometry`

The `P14`/`P15` privacy theorems (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`,
`ownerPrivacyMaxN`) do not carry an external `Geometry` parameter in their conclusions, because
each honest payment witness packages its own `Geometry` together with a `Valid (Payment.relation s D)`
trace.  By contrast, the `P16` simulation-soundness and redirect-resistance theorems
(`simSoundExtractable`, `simSoundUnforgeable`, `simSoundExtractable_owner`,
`simSoundUnforgeable_owner`, and the nine `redirect_*` corollaries) are explicitly parametric
over `(D : Geometry M F G)` with `C₀ : Codes D`, `packing`, `layout`, `hp : Run.Paths layout`,
and `scan`.

This module links both families directly to the concrete V2 circle geometry `v2Geometry` and
its code-existence witness `v2Codes` (`Geom/Codes.lean`), together with `v2EquivF`, `v2Packing`,
the byte-accurate Merkle layout `v2Layout` (`v2Paths : Run.Paths v2Layout`), and `v2Scan`
(`Geom/Soundness.lean`):

1. Because `v2Geometry.b = algebraMap M F = V2.Referee.Sound.probeGeometry.b`, `Payment.relation`
   coincides definitionally on `v2Geometry` and `probeGeometry`.  Hence `P15`'s concrete masked
   withdrawal trace `wTraceLog` is a valid trace of `Payment.relation wStmt v2Geometry`, and
   `wWitness_v2` constructs a `RealWitnesses` family backed by `v2Geometry` itself.
2. Every headline privacy theorem (`campaignPrivacy`, `ownerPrivacy130`, `ownerPrivacy`,
   `ownerPrivacyMaxN`) is instantiated on `wWitness_v2` and `v2EquivF`.
3. Every geometry-parametric `P16` headline theorem (`simSoundExtractable`,
   `simSoundUnforgeable`, `simSoundExtractable_owner`, `simSoundUnforgeable_owner`, and all nine
   `redirect_*` corollaries) is specialised to `(v2EquivF, v2Geometry, v2Packing, v2Layout,
   v2Paths, v2Codes, v2Scan)` and instantiated non-vacuously on `wWitness_v2`.

The only remaining external cryptographic/mathematical assumption on the soundness branch is
`bch : BCH25_Theorem_4_6 G` (plus the random-oracle idealisation and prover-to-model assumptions
A1--A5 documented in `PORT436-PRIV.md`).
-/

noncomputable section
namespace V2.ZK.GeomLink

open PMF V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run
open V2.Sound.Geom
open V2.ZK V2.ZK.Honest V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15 V2.SimSound V2.SimSound.NonVacuity
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

/-! ### 1. Exact agreement of `Payment.relation` on `v2Geometry` -/

/-- `v2Geometry` and `probeGeometry` carry the same base-field embedding `algebraMap M F`. -/
theorem v2Geometry_b_eq : v2Geometry.b = V2.Referee.Sound.probeGeometry.b := rfl

/-- `Payment.relation` depends on the geometry only through `D.b`, so it agrees definitionally
on `v2Geometry` and `probeGeometry`. -/
theorem payment_relation_v2Geometry (s : Payment.Statement) :
    Payment.relation s v2Geometry = Payment.relation s V2.Referee.Sound.probeGeometry := rfl

/-- `P15`'s concrete masked withdrawal trace `wTraceLog` satisfies `Payment.relation` on `v2Geometry`. -/
theorem wTraceLog_valid_v2 : Valid (Payment.relation wStmt v2Geometry) wTraceLog :=
  wTraceLog_valid

/-! ### 2. Real-V2 witness family backed by `v2Geometry` and privacy instantiations -/

attribute [local irreducible] wTraceLog realArith

/-- Honest payment witness for `wFamily` backed directly by `v2Geometry` and `v2EquivF`. -/
def wWitness_v2 : ∀ _ : Unit, V2.ZK.Campaign.Seeded.Online.Witness (statement (wFamily ())) :=
  fun _ =>
    ⟨v2Geometry,
     ⟨wTraceLog, by rw [show (statement (wFamily ())).statement = wStmt from wPublic_stmt_eq]; exact wTraceLog_valid_v2⟩,
     fun _ _ _ _ => ⟨0, 0, 0, ((0, 0), (0, 0)), 0, 0, 0⟩,
     realArith v2EquivF (statement wPublic) (Attempted.coeffWitness wTraceLog) (wActOf ())⟩

/-- `wWitness_v2` satisfies `RealWitnesses` for `v2EquivF` on `v2Geometry`. -/
theorem wRealWitnesses_v2 : RealWitnesses v2EquivF wFamily wWitness_v2 wActOf := by
  intro i
  cases i
  refine ⟨⟨wTraceCoeff_normal, rfl⟩, ?_⟩
  exact validPayment_of_valid (statement wPublic) v2Geometry
    ⟨wTraceLog, by rw [wPublic_stmt_eq]; exact wTraceLog_valid_v2⟩

/-- Non-vacuous `campaignPrivacy` on `v2Geometry` (`n = 1, r = 1, q = 1, k = p = 0`). -/
theorem v2_campaignPrivacy_one :
    Close (Wire.real v2EquivF wFamily wWitness_v2 onePaymentClient)
      (Wire.interact v2EquivF wFamily onePaymentClient start)
      (Joint.campaignBound 1 1 0 0) :=
  Joint.campaignPrivacy v2EquivF wFamily wWitness_v2 wActOf onePaymentClient 1 0 0 (by omega)
    wRealWitnesses_v2

/-- Non-vacuous `ownerPrivacy130` on `v2Geometry` (`n = k = p = 2^20, q = 2^96`, bound `2^-130`). -/
theorem v2_ownerPrivacy130 :
    Close (Wire.real v2EquivF wFamily wWitness_v2 (repeatPayClient (2 ^ 20)))
      (Wire.interact v2EquivF wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 130) :=
  Joint.ownerPrivacy130 v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20)) (by omega)
    wRealWitnesses_v2

/-- Non-vacuous `ownerPrivacy` on `v2Geometry` (`n = k = p = 2^20, q = 2^96`, bound `2^-128`). -/
theorem v2_ownerPrivacy :
    Close (Wire.real v2EquivF wFamily wWitness_v2 (repeatPayClient (2 ^ 20)))
      (Wire.interact v2EquivF wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 128) :=
  Joint.ownerPrivacy v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20)) (by omega)
    wRealWitnesses_v2

/-- Non-vacuous `ownerPrivacyMaxN` on `v2Geometry` (`n = 4,962,934`, bound `2^-128`). -/
theorem v2_ownerPrivacyMaxN :
    Close (Wire.real v2EquivF wFamily wWitness_v2 (repeatPayClient 4962934))
      (Wire.interact v2EquivF wFamily (repeatPayClient 4962934) start)
      (dy 128) :=
  Joint.ownerPrivacyMaxN v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient 4962934) le_rfl (by omega)
    wRealWitnesses_v2

/-! ### 3. Geometry-specialised `P16` simulation soundness on `v2Geometry` + `v2Codes` + `v2Layout` -/

/-- General simulation-extractability specialised to `(v2EquivF, v2Geometry, v2Packing, v2Layout,
v2Paths, v2Codes, v2Scan)`: the geometry, code-existence, packing, Merkle layout, and fibre scan
hypotheses are all discharged concretely. -/
theorem v2_simSoundExtractable {I V : Type} {n r : ℕ}
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses v2EquivF family w actOf)
    (bch : BCH25_Theorem_4_6 G)
    (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF family w (record t [] [])).map
        (fun x => decide (freshForged family v2EquivF v2Geometry v2Packing v2Layout Pred r (projectView x)))) ≤
      yes ((simWorldLaw v2EquivF n r).map
        (fun sw => decide (simExtracted family v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred t sw))) +
      simSoundBound n r q k p :=
  simSoundExtractable v2EquivF family w actOf t q k p queries hreal
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- General simulation-unforgeability specialised to `(v2EquivF, v2Geometry, v2Packing, v2Layout,
v2Paths, v2Codes, v2Scan)`. -/
theorem v2_simSoundUnforgeable {I V : Type} {n r : ℕ}
    (family : I → PublicPayment) (w : ∀ i, V2.ZK.Campaign.Seeded.Online.Witness (statement (family i)))
    (actOf : ∀ _ : I, ActiveFn) (t : Client I V n r)
    (q k p : ℕ) (queries : r ≤ q + 1369 * k + 2 ^ 28 * p)
    (hreal : RealWitnesses v2EquivF family w actOf)
    (bch : BCH25_Theorem_4_6 G)
    (Pred : Payment.Public → Envelope → Prop)
    (hnoWit : ∀ p' env', Pred p' env' → ¬ ∃ y, Valid (Payment.relation p'.toStatement v2Geometry) y) :
    yes ((Wire.real v2EquivF family w (record t [] [])).map
        (fun x => decide (freshForged family v2EquivF v2Geometry v2Packing v2Layout Pred r (projectView x)))) ≤
      simSoundBound n r q k p :=
  simSoundUnforgeable v2EquivF family w actOf t q k p queries hreal
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred hnoWit

/-- Witness-free statement predicate relative to `v2Geometry`. -/
def v2WitnessFreePred (p' : Payment.Public) (_ : Envelope) : Prop :=
  ¬ ∃ y, Valid (Payment.relation p'.toStatement v2Geometry) y

/-! ### 4. Concrete non-vacuous instantiations on `v2Geometry` and `v2Layout` -/

/-- Non-vacuous `simSoundExtractable` at `onePaymentClient` on `v2Geometry` + `v2Layout`. -/
theorem v2_nonvacuous_simSoundExtractable_one
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record onePaymentClient [] [])).map
        (fun x => decide (freshForged wFamily v2EquivF v2Geometry v2Packing v2Layout Pred 1 (projectView x)))) ≤
      yes ((simWorldLaw v2EquivF 1 1).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred onePaymentClient sw))) +
      simSoundBound 1 1 1 0 0 :=
  v2_simSoundExtractable wFamily wWitness_v2 wActOf onePaymentClient 1 0 0 (by omega)
    wRealWitnesses_v2 bch Pred

/-- Non-vacuous `simSoundExtractable_owner` at `n = 2^20, q = 2^96, k = p = 2^20` on `v2Geometry`. -/
theorem v2_nonvacuous_simSoundExtractable_owner
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (freshForged wFamily v2EquivF v2Geometry v2Packing v2Layout Pred 0 (projectView x)))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundExtractable_owner v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    le_rfl (Nat.zero_le _) wRealWitnesses_v2 v2Geometry v2Packing v2Layout v2Paths
    v2Codes bch v2Scan Pred

/-- Non-vacuous `simSoundUnforgeable_owner` at `n = 2^20, q = 2^96, k = p = 2^20` on `v2Geometry`. -/
theorem v2_nonvacuous_simSoundUnforgeable_owner (bch : BCH25_Theorem_4_6 G) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (freshForged wFamily v2EquivF v2Geometry v2Packing v2Layout v2WitnessFreePred 0 (projectView x)))) ≤
      (6591 / 10000 : ℝ) * dy 37 :=
  simSoundUnforgeable_owner v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    le_rfl (Nat.zero_le _) wRealWitnesses_v2 v2Geometry v2Packing v2Layout v2Paths
    v2Codes bch v2Scan v2WitnessFreePred (fun _ _ h => h)

/-- Non-vacuous `redirect_recipient` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_recipient
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = true ∧
          (∀ i ∈ (projectView x).2, p'.recipient ≠ (wFamily i).data.recipient) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_recipient v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_destination` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_destination
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.destination ≠ (wFamily i).data.destination) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_destination v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_delivery` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_delivery
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, env'.delivery ≠ (wFamily i).envelope.delivery) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_delivery v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_amount` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_amount
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧ p'.transfer = false ∧
          (∀ i ∈ (projectView x).2, p'.amount ≠ (wFamily i).data.amount) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_amount v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_fee` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_fee
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.fee ≠ (wFamily i).data.fee) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_fee v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_nullifier` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_nullifier
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.nullifier ≠ (wFamily i).data.nullifier) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_nullifier v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_payout` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_payout
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.payout ≠ (wFamily i).data.payout) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_payout v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_asset` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_asset
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.asset ≠ (wFamily i).data.asset) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_asset v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Non-vacuous `redirect_transfer` on `v2Geometry` + `v2Layout` at `n = 2^20`. -/
theorem v2_nonvacuous_redirect_transfer
    (bch : BCH25_Theorem_4_6 G) (Pred : Payment.Public → Envelope → Prop) :
    yes ((Wire.real v2EquivF wFamily wWitness_v2 (record (repeatPayClient (2 ^ 20)) [] [])).map
        (fun x => decide (∃ p' env', Pred p' env' ∧
          (∀ i ∈ (projectView x).2, p'.transfer ≠ (wFamily i).data.transfer) ∧
          acceptsOnTrace v2EquivF v2Geometry v2Packing v2Layout p' env' 0 (projectView x).1))) ≤
      yes ((simWorldLaw v2EquivF (2 ^ 20) 0).map
        (fun sw => decide (simExtracted wFamily v2EquivF v2Geometry v2Packing v2Layout v2Scan Pred (repeatPayClient (2 ^ 20)) sw))) +
      simSoundBound (2 ^ 20) 0 (2 ^ 96) (2 ^ 20) (2 ^ 20) :=
  redirect_transfer v2EquivF wFamily wWitness_v2 wActOf (repeatPayClient (2 ^ 20))
    (2 ^ 96) (2 ^ 20) (2 ^ 20) (Nat.zero_le _) wRealWitnesses_v2
    v2Geometry v2Packing v2Layout v2Paths v2Codes bch v2Scan Pred

/-- Closed summary linking `v2Geometry`, `v2Codes`, `v2Layout` (`v2Paths`), `P15`'s real masked
withdrawal witness, owner-budget privacy (`< 2^-130`), and owner-budget simulation soundness
(`< (6591/10000) * 2^-37` raw, `> 133.60` work-normalised bits). -/
theorem v2_geom_priv_summary :
    Payment.validPublic wData ∧
    Codes v2Geometry ∧
    Valid (Payment.relation wStmt v2Geometry) wTraceLog ∧
    RealWitnesses v2EquivF wFamily wWitness_v2 wActOf ∧
    Run.Paths v2Layout ∧
    Close (Wire.real v2EquivF wFamily wWitness_v2 (repeatPayClient (2 ^ 20)))
      (Wire.interact v2EquivF wFamily (repeatPayClient (2 ^ 20)) start)
      (dy 130) ∧
    simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) < (6591 / 10000 : ℝ) * dy 37 ∧
    (simSoundBound (2 ^ 20) ownerR (2 ^ 96) (2 ^ 20) (2 ^ 20) / (2 ^ 96 : ℝ)) ^ 5 < dy 668 :=
  ⟨wData_validPublic, v2Codes, wTraceLog_valid_v2, wRealWitnesses_v2, v2Paths,
   v2_ownerPrivacy130, owner_simSoundBound_lt, owner_simSoundBound_work_normalised.2.1⟩

#print axioms v2Geometry_b_eq
#print axioms payment_relation_v2Geometry
#print axioms wTraceLog_valid_v2
#print axioms wRealWitnesses_v2
#print axioms v2_campaignPrivacy_one
#print axioms v2_ownerPrivacy130
#print axioms v2_ownerPrivacy
#print axioms v2_ownerPrivacyMaxN
#print axioms v2_simSoundExtractable
#print axioms v2_simSoundUnforgeable
#print axioms v2_nonvacuous_simSoundExtractable_one
#print axioms v2_nonvacuous_simSoundExtractable_owner
#print axioms v2_nonvacuous_simSoundUnforgeable_owner
#print axioms v2_nonvacuous_redirect_recipient
#print axioms v2_nonvacuous_redirect_destination
#print axioms v2_nonvacuous_redirect_delivery
#print axioms v2_nonvacuous_redirect_amount
#print axioms v2_nonvacuous_redirect_fee
#print axioms v2_nonvacuous_redirect_nullifier
#print axioms v2_nonvacuous_redirect_payout
#print axioms v2_nonvacuous_redirect_asset
#print axioms v2_nonvacuous_redirect_transfer
#print axioms v2_geom_priv_summary

end V2.ZK.GeomLink
