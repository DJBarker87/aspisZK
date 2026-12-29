import nkmodel.RankNK
import nkmodel.PrivacyNK
import AspisV2ProverPin8.Funs
import ArithDecision
import OrderedBound15

/-!
# Shared Lane Interfaces for V2-PIN-8 Wallet Refinement (`ArithInterfaceNK`)

Declares the exact Lean interface structures documented in `docs/v2-128/nkwallet/INTERFACE.md`
connecting the three parallel lanes (`mask`, `join`, `arith`):

1. `MaskInterfaceNK`: the NK balanced-masking model (`809` inactive rows, `215` active rows,
   `D` balancing row `960`, `2,362` spare field columns, `8,246` relation-free base draws,
   `139` copy links, `pin8DomainTagBytes`, `V2Model.NK.Rank.fourNK`, and `V2Model.NK.Privacy.D_NK`).
2. `JoinInterfaceNK`: the NK prover/client execution and campaign coupling (`join10` + `proof..proof9`
   ported to `AspisV2ProverPin8` and `AspisV2ClientPin8`), including `arithmeticNK`, `stageIffNK`,
   `decisionNK`, `campaignNK`, and `HonestDeviceAllocationsNK`.

This module introduces zero axioms and zero `sorry`s; every field is a plain structure parameter
discharged when the `mask` and `join` lane modules are composed with `nkwallet/arith`.
-/

noncomputable section
namespace V2.NKWallet.Arith

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online V2.ZK3.Campaign.Seeded.Online.Wire
open V2.MultiRho3 V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open V2.Coupling.R3 V2.Coupling.Fifteen
open V2Model V2Model.NK V2Model.NK.Rank V2Model.NK.Privacy
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

/-- Named allocation-success premise for the V2-PIN-8 prover (`AspisV2ProverPin8`).
Reuses `V2.Coupling.Fifteen.Arith.HonestDeviceAllocations` verbatim because
`AspisV2ProverPin8.Types` is identical to `AspisV2Prover.Types` and
`AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new = AspisV2Prover.f5w24_prover.SharedLoPoints.new`.
Allocation success is always a named premise, never an axiom. -/
abbrev HonestDeviceAllocationsProverNK (lo hi : SharedLoPoints) : Prop :=
  V2.Coupling.Fifteen.Arith.HonestDeviceAllocations lo hi

/-- Interface supplied by the `mask` lane (`docs/v2-128/nkwallet/mask/`):
the NK-ported balanced masking model over `inactiveBoolNK` (809 inactive rows, 215 active rows,
`D` balancing row `960`, `2,362` spare columns, `139` copy links, `pin8DomainTagBytes`). -/
structure MaskInterfaceNK (I V : Type) (K : Type) [Fintype K] (r : ℕ) where
  /-- Validated split-key witness predicate per `(key, payment)`. -/
  ValidWitnessNK : K → I → Type
  /-- Public payment family indexed by `(key, payment)`. -/
  pay : K → I → Wire.PublicPayment
  /-- Per-payment NK arithmetic request under the `139`-link split-key layout. -/
  reqNK : (x : K) → (j : I) → Online.Request
  /-- Finite eager-oracle query coverage set `S x` under `R3.FieldOrder.layout`. -/
  tableNK : K → Finset Bytes
  /-- Per-attempt NK live predicate (`live12NK`, matching `V2Model.NK.Rank.fourNK` and
  `V2Model.NK.Rank.traceMatrixNK`). -/
  live12NK : MultiRho3.Hash → Digest → Online.Request → Fin 8 → Prop
  /-- Per-payment NK model output on `(H, q, j, s0)`. -/
  modelOutNK : MultiRho3.Hash → (I → Online.Request) → I → Digest → Wire.Result
  /-- Adaptive-campaign sampling-good event under `R3.FieldOrder.layout`. -/
  sampledNK : {n k : ℕ} → MultiRho3.Hash → (I → Online.Request) → Wire.Client I V n k → (Fin n → Digest) → Prop
  /-- Sampling splits across `Wire.Client` constructors (`done`, `ask`, `pay`). -/
  sampledNK_ask : ∀ {n k : ℕ} (h : MultiRho3.Hash) (q : I → Online.Request)
    (key : Bytes) (f : Digest → Wire.Client I V n k) (s : Fin n → Digest),
    sampledNK h q (.ask key f) s → sampledNK h q (f (h key)) s
  sampledNK_pay : ∀ {n k : ℕ} (h : MultiRho3.Hash) (q : I → Online.Request)
    (j : I) (f : Wire.Result → Wire.Client I V n k) (s : Fin (n + 1) → Digest),
    sampledNK h q (.pay j f) s →
      sampledNK h q (f (modelOutNK h q j (s 0))) (Fin.tail s)
  /-- Ideal NK simulation distribution (`V2Model.NK.Privacy.D_NK nMax r ≤ 620901 / 10^45`). -/
  simulationNK : PMF K → (K → Wire.Client I V nMax r) → PMF (K × Live.CampaignOut I V)

/-- Interface supplied by the `join` lane (`docs/v2-128/nkwallet/join/`):
`join10` (`Running`..`Hooks15`) and `proof..proof9` client/worker execution ported onto
`AspisV2ProverPin8` and `AspisV2ClientPin8`. -/
structure JoinInterfaceNK {I V K : Type} [Fintype K] {r : ℕ}
    (M : MaskInterfaceNK I V K r) where
  /-- Translated PIN-8 prover/client input pair `(pub, trace)`. -/
  InputPairNK : Type
  /-- Translated PIN-8 client hook bundle. -/
  HooksNK : Type
  /-- Translated PIN-8 client driver over `(H, hooks, other, client, seeds, log)`. -/
  driveNK : MultiRho3.Hash → HooksNK → (Retry5.Output → Wire.Result) →
    {n k : ℕ} → Wire.Client I V n k → (Fin n → Digest) → Trace → PMF (Live.CampaignOut I V)
  /-- Per-attempt deterministic NK arithmetic agreement predicate (`Decision15.arithmetic`
  ported to `AspisV2ProverPin8`). -/
  arithmeticNK : MultiRho3.Hash → InputPairNK → Digest → SharedLoPoints → SharedLoPoints →
    Online.Request → Fin 8 → Prop
  /-- Per-payment stage agreement predicate (`Fourteen.stages` ported to `AspisV2ProverPin8`). -/
  stagesNK : MultiRho3.Hash → InputPairNK → Digest → SharedLoPoints → SharedLoPoints →
    Online.Request → Prop
  /-- Per-client-tree accuracy predicate (`Fourteen.Adaptive.accurate` ported to PIN-8). -/
  accurateNK : {n k : ℕ} → MultiRho3.Hash → (I → Online.Request) → (I → InputPairNK) →
    SharedLoPoints → SharedLoPoints → Wire.Client I V n k → (Fin n → Digest) → Prop
  /-- Decision implication: per-live-attempt `arithmeticNK` implies `stagesNK`. -/
  decision_stagesNK : ∀ (h : MultiRho3.Hash) (u : InputPairNK) (s : Digest)
    (lo hi : SharedLoPoints) (q : Online.Request),
    (∀ i : Fin 8, M.live12NK h s q i → arithmeticNK h u s lo hi q i) →
    stagesNK h u s lo hi q
  /-- Structural rules for `accurateNK` on `Wire.Client`. -/
  accurateNK_done : ∀ (h : MultiRho3.Hash) (q : I → Online.Request) (u : I → InputPairNK)
    (lo hi : SharedLoPoints) (v : PMF V) (s : Fin 0 → Digest),
    accurateNK h q u lo hi (.done v) s
  accurateNK_ask : ∀ {n k : ℕ} (h : MultiRho3.Hash) (q : I → Online.Request) (u : I → InputPairNK)
    (lo hi : SharedLoPoints) (key : Bytes) (f : Digest → Wire.Client I V n k) (s : Fin n → Digest),
    accurateNK h q u lo hi (f (h key)) s →
    accurateNK h q u lo hi (.ask key f) s
  accurateNK_pay : ∀ {n k : ℕ} (h : MultiRho3.Hash) (q : I → Online.Request) (u : I → InputPairNK)
    (lo hi : SharedLoPoints) (j : I) (f : Wire.Result → Wire.Client I V n k) (s : Fin (n + 1) → Digest),
    M.sampledNK h q (.pay j f) s →
    stagesNK h (u j) (s 0) lo hi (q j) →
    accurateNK h q u lo hi (f (M.modelOutNK h q j (s 0))) (Fin.tail s) →
    accurateNK h q u lo hi (.pay j f) s
  /-- Client boundary predicates (`Client.built`, `Client.linked`, `Client.stored`). -/
  ClientBoundaryNK : (K → I → InputPairNK) → SharedLoPoints → SharedLoPoints →
    (∀ x, MultiRho3.Randomness (M.tableNK x) nMax → HooksNK) → Prop
  /-- Adaptive mismatch probability on `(keys, lo, hi, rust, client)`. -/
  mismatchNK : PMF K → SharedLoPoints → SharedLoPoints → (K → I → InputPairNK) →
    (K → Wire.Client I V nMax r) → ℝ
  /-- `mismatchNK` is bounded by the `avg` of `¬ accurateNK` under `sampledNK`. -/
  mismatchNK_le : ∀ (keys : PMF K) (lo hi : SharedLoPoints) (rust : K → I → InputPairNK)
    (client : K → Wire.Client I V nMax r),
    mismatchNK keys lo hi rust client ≤
      avg keys fun x => Honest.chance (coins (M.tableNK x) nMax) fun z =>
        M.sampledNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (M.reqNK x) (client x) z.2 ∧
        ¬ accurateNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (M.reqNK x) (rust x)
            lo hi (client x) z.2
  /-- Campaign comparison theorem (`Campaign15.campaign` ported to NK, with `D_NK nMax r`). -/
  campaignNK : ∀ (keys : PMF K) (rust : K → I → InputPairNK) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result) (client : K → Wire.Client I V nMax r)
    (a : ∀ x, MultiRho3.Randomness (M.tableNK x) nMax → HooksNK),
    ClientBoundaryNK rust lo hi a →
    AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo) →
    AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi) →
    r ≤ rMax →
    Close
      (keys.bind fun x => (coins (M.tableNK x) nMax).bind fun z =>
        (driveNK (Fourteen.Adaptive.oracle M.tableNK (n := nMax) x z) (a x z) other (client x) z.2 []).map
          fun v => (x, v))
      (M.simulationNK keys client)
      (D_NK nMax r + (seedCollisionLossNK + mismatchNK keys lo hi rust client))

end V2.NKWallet.Arith
