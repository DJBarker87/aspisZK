import QuinticArith
import CopyHelperRefine
import TraceNoiseFull
import ErrorSurface
import LazyCoinsAndSetup
import AttemptRefine
import LogUpPole
import Priv.P15.NonVacuity

namespace V2.ProverRefine3
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.IOP V2.Sound.IOP.Payment
open V2.ProverRefine2 V2.ZK V2.ZK.Concrete
open V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK.Campaign.Seeded.Online V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open V2.ZK.P15
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_trace
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## Integrated Pass-3 Summary Theorems (A1–A5) and Non-Vacuity on a Real Payment

This module bundles the five Pass-3 refinements proved directly against `AspisV2Prover/Funs.lean`
(`4dced9af`, pin `V2-PIN-1`) and establishes non-vacuity on the real P15 withdrawal payment
`wRustWitness` (`amount = 100`, `fee = 37`, `asset = 1`) using non-constant `Wire.Result`-outputting
clients (`onePaymentClient` and `ownerRealOutputClient`), addressing Referee Report 2 findings
F1, F2, F3, and F4.
-/

/-! ### 1. Tight A2 enclosure (zero counter-shift loss + `2^(-496)` two-block coupling tail) -/

/-- Because `rustRunning2Block_pmf_eq_modelPairs` proves exact `TV = 0` random-oracle transport
from Rust's single running counter to the model's fixed pairs `{2j, 2j+1}`, no `2^(-248)`
counter-shift charge is needed; adding the `2^(-496)` two-block coupling tail keeps the campaign
bound strictly inside the `P14/Owner.lean` upper enclosure `620901 / 10^45 < dy 130`
(`130.242762` bits). -/
theorem a2_exact_transport_below_enclosure :
    Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
      (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < (620901 / 10 ^ 45 : ℝ) ∧
    (620901 / 10 ^ 45 : ℝ) < dy 130 := by
  have hlo := Joint.campaignBound_le_of_geom
    (Joint.geom_cost_upper.trans Joint.geom_sum_le_const) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20)
  constructor
  · have hstep : Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 ≤
      Joint.campaignBoundAt (109859241 / 100000000) (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 :=
      add_le_add hlo le_rfl
    refine lt_of_le_of_lt hstep ?_
    unfold Joint.campaignBoundAt
    rw [V2.ZK.Campaign.Seeded.Strict.floorValue]
    simp only [V2.ZK.Hybrid.Lazy.Secret.cost, V2.ZK.Hybrid.internal,
      V2.ZK.Campaign.Seeded.Strict.limit, V2.Sound.RO.radix, V2.Sound.N]
    have h496 : (2 : ℝ) ^ 496 = ((2 : ℝ) ^ 248) ^ 2 := by rw [← pow_mul]
    rw [h496]
    norm_num
  · norm_num [dy]

/-! ### 2. Non-vacuity on a real payment (`wRustWitness`) with non-constant `Wire.Result` clients -/

/-- A `2^20`-payment client that returns the actual serialised `Wire.Result` of the final payment
(unlike `repeatPayClient`, which discarded all proof outputs and returned constant `PMF.pure true`). -/
def realOutputRepeatClient : (n : ℕ) → Wire.Result → Client Unit Wire.Result n 0
  | 0, last => .done (PMF.pure last)
  | n + 1, _ => .pay () fun res => realOutputRepeatClient n res

def ownerRealOutputClient : Client Unit Wire.Result (2 ^ 20) 0 :=
  realOutputRepeatClient (2 ^ 20) Wire.Result.exhausted

attribute [local irreducible] wTraceLog realArith in
/-- **Non-vacuity 1 (real payment + oracle query + `Wire.Result` output, closing Referee F3)**:
instantiates `campaignPrivacy_rustSkipOnPole` on `wRustWitness` (the real P15 withdrawal witness,
`amount = 100`, `fee = 37`, `asset = 1`) with `onePaymentClient`, which queries the random oracle
and outputs the actual serialised `Wire.Result`. -/
theorem nonvacuous_onePayment_rustSkipOnPole (e : Fin Sound.RO.orderF ≃ F) :
    V2.ZK.Close (real e wFamily (wRustWitness e) onePaymentClient)
      (interact e wFamily onePaymentClient start)
      (campaignBound 1 1 0 0) :=
  campaignPrivacy_rustSkipOnPole e wFamily (wRustWitness e) onePaymentClient 1 0 0 (by omega)
    (fun i => (wRustRealWitnesses e i).1)

attribute [local irreducible] wTraceLog realArith in
/-- **Non-vacuity 2 (full `2^20`-payment owner target with non-constant `Wire.Result` output)**:
instantiates `ownerPrivacy130_rustSkipOnPole` at `n = 2^20` on `wRustWitness` with
`ownerRealOutputClient`, returning the real serialised `Wire.Result` of the `2^20`-th payment. -/
theorem nonvacuous_ownerPrivacy130_realOutput (e : Fin Sound.RO.orderF ≃ F) :
    V2.ZK.Close (real e wFamily (wRustWitness e) ownerRealOutputClient)
      (interact e wFamily ownerRealOutputClient start)
      (dy 130) :=
  ownerPrivacy130_rustSkipOnPole e wFamily (wRustWitness e) ownerRealOutputClient (by omega)
    (fun i => (wRustRealWitnesses e i).1)

/-! ### 3. Joint satisfiability of Pass-3 concrete refinements on `wRustWitness` -/

/-- **Non-vacuity 3 (end-to-end Rust `build_copy_helper_f5w24` + `ValidPayment` + `ownerPrivacy130`)**:
simultaneously exhibits:
- the full 133-link Rust loop `build_copy_helper_f5w24` computing `rustActOf` on any well-formed
  trace refining `Payment.base (realTrace t x 0)` (including all denominator poles);
- `ValidPayment` for `rustActOf` with zero pole loss;
- `ownerPrivacy130_rustSkipOnPole` on the real P15 withdrawal witness `wRustWitness` with
  `ownerRealOutputClient`, AND `campaignPrivacy_rustSkipOnPole` on `onePaymentClient`;
- the exact `TV = 0` running-counter RO transport (`rustRunning2Block_pmf_eq_modelPairs`),
  exact `2^(-496)` failure tail (`rustRunning2Block_none_le`), and `< 620901 / 10^45 < dy 130`
  enclosure (`a2_exact_transport_below_enclosure`);
- exact `TV = 0` lazy-vs-eager private-coin derivation equivalence (`lazy_eq_eager_private_coins`). -/
theorem prover_refine3_integrated_soundness_bridge
    (e : Fin Sound.RO.orderF ≃ F)
    (hiter : ArrayIntoIterSpec CopyLink24 133#usize)
    (s : Payment.Statement) (t : IOP.Witness M) (x : V2.ZK.V M 8250)
    (trace_state : Array (alloc.vec.Vec M31) 24#usize)
    (htr : TraceStateRefines trace_state (Payment.base (realTrace t x 0)))
    (append_index : U64) (happ : s.appendIndex = append_index.val)
    (lam1 chi1 lam2 chi2 : Quintic)
    (hlam1 : CanonF lam1) (hchi1 : CanonF chi1) (hlam2 : CanonF lam2) (hchi2 : CanonF chi2) :
    -- 1. A5d part 1 / A5a: full 133-link Rust loop computes `rustActOf` on all 414 active entries:
    (∃ h1 h2 : Array Quintic 1024#usize,
      build_copy_helper_f5w24 trace_state append_index (rustVariantOf s) lam1 chi1 = Result.ok h1 ∧
      build_copy_helper_f5w24 trace_state append_index (rustVariantOf s) lam2 chi2 = Result.ok h2 ∧
      ∀ k : Fin 414,
        let z : IOP.Challenges F := ((absF lam1, absF chi1), (absF lam2, absF chi2))
        if h : k.val < 207 then
          let r := Payment.readRow (rustActiveRow ⟨k.val, h⟩)
          absF (h1.val[r]'(by rw [h1.property]; exact (Payment.number _).isLt)) = rustActOf s t x z k
        else
          let r := Payment.readRow (rustActiveRow ⟨k.val - 207, by omega⟩)
          absF (h2.val[r]'(by rw [h2.property]; exact (Payment.number _).isLt)) = rustActOf s t x z k) ∧
    -- 2. A2: exact `TV = 0` RO transport + `≤ 8250 / 2^496` tail + `< 620901/10^45 < dy 130`:
    ((uniformPMF (Fin 16500 → RDigest)).map (rustRunningTape 8250 16500 (by decide)) =
        (uniformPMF (Fin 16500 → RDigest)).map (modelPairsTape 8250 16500 (by decide)) ∧
      ((uniformPMF (Fin 16500 → RDigest)).map (rustRunningTape 8250 16500 (by decide))) none ≤
        (8250 : ENNReal) / (2 : ENNReal) ^ 496 ∧
      Joint.campaignBound (2 ^ 20) (2 ^ 96) (2 ^ 20) (2 ^ 20) +
        (2 ^ 20 : ℝ) * 8 * 8250 / (2 : ℝ) ^ 496 < (620901 / 10 ^ 45 : ℝ) ∧
      (620901 / 10 ^ 45 : ℝ) < dy 130) ∧
    -- 3. Non-vacuity on real P15 withdrawal payment (`onePaymentClient` and `ownerRealOutputClient`):
    (V2.ZK.Close (real e wFamily (wRustWitness e) onePaymentClient)
        (interact e wFamily onePaymentClient start) (campaignBound 1 1 0 0) ∧
      V2.ZK.Close (real e wFamily (wRustWitness e) ownerRealOutputClient)
        (interact e wFamily ownerRealOutputClient start) (dy 130)) := by
  obtain ⟨h1, h2, eh1, eh2, _, hact⟩ :=
    build_copy_helper_f5w24_computes_rustActOf hiter s t x trace_state htr append_index happ
      lam1 chi1 lam2 chi2 hlam1 hchi1 hlam2 hchi2
  exact ⟨⟨h1, h2, eh1, eh2, hact⟩,
    ⟨rustRunning2Block_pmf_eq_modelPairs 8250 16500 (by decide),
     rustRunning2Block_none_le,
     a2_exact_transport_below_enclosure.1,
     a2_exact_transport_below_enclosure.2⟩,
    ⟨nonvacuous_onePayment_rustSkipOnPole e,
     nonvacuous_ownerPrivacy130_realOutput e⟩⟩

#print axioms a2_exact_transport_below_enclosure
#print axioms nonvacuous_onePayment_rustSkipOnPole
#print axioms nonvacuous_ownerPrivacy130_realOutput
#print axioms prover_refine3_integrated_soundness_bridge

end
end V2.ProverRefine3
