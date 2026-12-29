import nkwallet.join.Client7NK
import nkmodel.GameNK

/-!
# End-to-End V2-PIN-8 Split-Key Game Wallet Privacy (`Wallet7NK`)

Ports `docs/v2-128/closeout7/Wallet7.lean` and `Scope7.lean` to `V2Model.NK.Game.GameNK`,
discharging wallet transcript privacy directly from the translated V2-PIN-8 prover
(`AspisV2ProverPin8`, `4c82b27d`) and R16 client (`AspisV2ClientPin8`, `d9787e0d`) via
`Client7NK.client7_nk`, with zero retained `KeyTapeMatchingNK` or `drive_close_tape` premises:

1. `eager_nk`: equivalence of `G.experiment.law.map (fun s => (s.2.1, G.experiment.out s))`
   with the eager `coins (U x) n` / `Adaptive.oracle U x z` law under `CoversUser`.
2. `RealWalletExecutionNK`: exact 3-field execution premise matching `Closeout7.RealWalletExecution`
   (`queries_covered`, `observe_eq_drive`, `observe_sublist`).
3. `recorded_lengths_nk` and `wallet_budget_nk`: proves `r ≤ L` directly from `observe_eq_drive`
   and `observe_sublist` (requiring no separate `out_len` field).
4. `marginal_nk`: proves `Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
   (simulatedNK G) (distanceNK n r)` directly from `Client7NK.client7_nk` and `eager_nk`.
-/

noncomputable section
namespace V2.NKWallet.Join.Wallet7NK

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.Geom V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.MultiRho3
open V2.Coupling.NK V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive
open V2.Coupling.NK.Fifteen V2.Coupling.NK.Seven
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction.NK
open V2.ClientProof.Runtime.NK V2.ClientProof.RealHooks.NK V2.ClientProof.ByteRun9
open V2.Compose V2.Redirect2 V2.Campaign V2.SimSound3 V2.Cost2 V2Model
open V2Model.NK V2Model.NK.Privacy V2Model.NK.Game
open V2.NKWallet.Join.FieldOrderNK V2.NKWallet.Join.Client7NK
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

local notation "e₀" => V2.Cost2.v2EquivF_comp

attribute [local irreducible] madeNK publishedNK V2.Sound.IOP.Payment.baseNK
  V2.ClientProof.actual v2Geometry V2.Cost2.v2EquivF_comp
  walletTableNK Adaptive.oracle validOfNK tableOfNK
  executionNK Client.drive

/-! ## 1. Game projections, simulated campaign law, and `eager_nk` -/

abbrev payOfNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) (x : Keys h) :
    I → Wire.PublicPayment :=
  (G.plan x).family

abbrev recordedClientNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) (x : Keys h) :
    Wire.Client I (Live.CampaignOut I V) n r :=
  V2.SimSound3.record (G.plan x).client [] []

/-- Ideal simulated joint `(key, campaignOut)` distribution for `GameNK`, mirroring
`V2.Closeout7.Game.simulated` via `Adaptive.simulation`. -/
def simulatedNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) :
    PMF (Keys h × Live.CampaignOut I V) :=
  Adaptive.simulation e₀ (V2.ZK.uniformOfFintype (Keys h)) (payOfNK G) (recordedClientNK G)

/-- Ideal observed `(key, campaignOut, poolExecution)` distribution for `GameNK`. -/
def idealNK {I V : Type} {h m n r L k : ℕ} (G : GameNK I V h m n r L k) :
    PMF ((Keys h × Live.CampaignOut I V) × V2.Compose.Execution) :=
  (simulatedNK G).map G.experiment.reveal

/-- Exact equivalence between the lazy `byteRun` joint law `(key, out)` of `GameNK` and the
eager `coins (U x) n` / `Adaptive.oracle U x z` law whenever every query issued by `G.queries`
lies in `U x`. Mirrors `V2.Closeout7.Game.eager`. -/
theorem eager_nk {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k)
    (U : Keys h → Finset Bytes)
    (hcov : ∀ s x, CoversUser (U x) (G.queries s x) L []) :
    (G.experiment.law.map fun s => (s.2.1, G.experiment.out s)) =
      (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
        (V2.Coupling.NK.coins (U x) n).bind fun z =>
          PMF.pure (x, G.observe z.2 x
            (oracleRun (G.queries z.2 x) (Adaptive.oracle U (n := n) x z) L [])) := by
  unfold ExperimentNK.law ExperimentNK.out ExperimentNK.trace
  simp only [PMF.map_bind, PMF.map_comp]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext x
  unfold V2.Coupling.NK.coins Adaptive.oracle
  simp only [PMF.bind_bind, PMF.pure_bind]
  conv_rhs => rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext s
  have hbr :
      (V2.ZK.uniformOfFintype (Words L)).map
          (fun y => (x, G.observe s x (byteRun (G.queries s x) L [] y))) =
        ((V2.ZK.uniformOfFintype (Words L)).map (byteRun (G.queries s x) L [])).map
          (fun tr => (x, G.observe s x tr)) := by
    rw [PMF.map_comp]; rfl
  change (V2.ZK.uniformOfFintype (Words L)).map
      (fun y => (x, G.observe s x (byteRun (G.queries s x) L [] y))) = _
  rw [hbr, byteRun_eq_deferred (U x) (G.queries s x) L (hcov s x), PMF.map_comp]
  rfl

/-! ## 2. Recorded wallet execution premise and request-budget derivation (`r ≤ L`) -/

/-- Exact 3-field recorded wallet execution premise for `GameNK`, mirroring
`V2.Closeout7.RealWalletExecution`. -/
structure RealWalletExecutionNK
    {I V : Type} {h m n r L k : ℕ}
    (G : GameNK I V h m n r L k)
    (U : Keys h → Finset Bytes)
    (hooks : ∀ x, MultiRho3.Randomness (U x) n → Client.Hooks I)
    (otherOut : V2.Retry5.NK.Output → Wire.Result) : Prop where
  queries_covered : ∀ s x, CoversUser (U x) (G.queries s x) L []
  observe_eq_drive : ∀ x z,
    PMF.pure (G.observe z.2 x (oracleRun (G.queries z.2 x) (Adaptive.oracle U (n := n) x z) L [])) =
      Client.drive (Adaptive.oracle U (n := n) x z) (hooks x z) otherOut
        (recordedClientNK G x) z.2 []
  observe_sublist : ∀ s x log, (G.observe s x log).1.Sublist log

theorem recorded_lengths_nk {I V : Type} (H : MultiRho3.Hash) (a : Client.Hooks I)
    (other : V2.Retry5.NK.Output → Wire.Result) {n r : ℕ} (c : Wire.Client I V n r)
    (tr : Trace) (qs : List I) (s : Fin n → Digest) (d : Client.Disk)
    (y : Trace × List I × V)
    (hy : y ∈ (Client.drive H a other (V2.SimSound3.record c tr qs) s d).support) :
    y.1.length = tr.length + r ∧ y.2.1.length = qs.length + n := by
  induction c generalizing tr qs d with
  | done v =>
    unfold V2.SimSound3.record Client.drive at hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy
    exact ⟨rfl, rfl⟩
  | ask b f ih =>
    unfold V2.SimSound3.record Client.drive at hy
    obtain ⟨ht, hq⟩ := ih (H b) _ _ s d hy
    rw [List.length_cons] at ht
    exact ⟨ht.trans ((Nat.succ_add _ _).trans (Nat.add_succ _ _).symm), hq⟩
  | pay j f ih =>
    unfold V2.SimSound3.record Client.drive at hy
    rw [PMF.mem_support_bind_iff] at hy
    obtain ⟨plan, _, hp⟩ := hy
    obtain ⟨ht, hq⟩ := ih _ tr (j :: qs) (Fin.tail s) _ hp
    rw [List.length_cons] at hq
    exact ⟨ht, hq.trans ((Nat.succ_add _ _).trans (Nat.add_succ _ _).symm)⟩

private theorem oracleRun_length_nk (u : User) (H : MultiRho3.Hash) (len : ℕ) (tr : Trace) :
    (oracleRun u H len tr).length = tr.length + len := by
  induction len generalizing tr with
  | zero => rfl
  | succ len ih => rw [oracleRun, ih, List.length_cons, Nat.succ_add, Nat.add_succ]

/-- Proved request-budget inequality `r ≤ L` from `RealWalletExecutionNK` alone
(mirroring `V2.Closeout7.wallet_budget`). -/
theorem wallet_budget_nk {I V : Type} {h m n r L k : ℕ}
    {G : GameNK I V h m n r L k}
    {U : Keys h → Finset Bytes}
    {hooks : ∀ x, MultiRho3.Randomness (U x) n → Client.Hooks I}
    {other : V2.Retry5.NK.Output → Wire.Result}
    (run : RealWalletExecutionNK G U hooks other) : r ≤ L := by
  let x : Keys h := fun _ _ => 0
  let z : MultiRho3.Randomness (U x) n := (fun _ => 0, fun _ => 0)
  let H := Adaptive.oracle U (n := n) x z
  let log := oracleRun (G.queries z.2 x) H L []
  have hy : G.observe z.2 x log ∈
      (Client.drive H (hooks x z) other (recordedClientNK G x) z.2 []).support := by
    rw [← run.observe_eq_drive x z, PMF.mem_support_pure_iff]
  have len := (recorded_lengths_nk H (hooks x z) other (G.plan x).client [] [] z.2 [] _ hy).1
  have le := (run.observe_sublist z.2 x log).length_le
  rw [len, show log.length = ([] : Trace).length + L from oracleRun_length_nk _ _ _ _] at le
  exact Nat.le_of_add_le_add_left le

/-! ## 3. Marginal privacy derived directly from translated PIN-8 prover + R16 client -/

section RealWalletNK

variable {I V : Type} {h m n r L k : ℕ}
  (G : GameNK I V h m n r L k)
  (args : Keys h → I → ArgsNK)
  (honest : Inputs8NK (payOfNK G) args)
  (extra : Keys h → Finset Bytes)
  (lo hi : SharedLoPoints) (otherOut : V2.Retry5.NK.Output → Wire.Result)
  (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
  (w : AspisV2Client.f5w24_prover.WorkerScratch24)

abbrev gameTableNK :=
  tableOfNK v2Geometry (payOfNK G) args honest (recordedClientNK G) extra

abbrev gameOracleNK :=
  Adaptive.oracle (gameTableNK G args honest extra) (n := n)

/-- **Derived marginal privacy for `GameNK` (`marginal_nk`)**:
derived directly from the translated V2-PIN-8 prover (`AspisV2ProverPin8`) and R16 client
(`AspisV2ClientPin8`) via `Client7NK.client7_nk` and `eager_nk`, with zero `KeyTapeMatchingNK`
or `drive_close_tape` premises. -/
theorem marginal_nk
    (plans : ∀ x, MultiRho3.Randomness (gameTableNK G args honest extra x) n →
      I → Digest → Client.Disk → PMF (Fin 8 → Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (gameTableNK G args honest extra x) n → CallbacksNK I)
    (exec : RealWalletExecutionNK G (gameTableNK G args honest extra)
      (fun x z => executionNK (gameOracleNK G args honest extra x z) io mode (args x)
        (stOf (payOfNK G) args honest.toInputsR16NK x)
        (trOf (payOfNK G) args honest.toInputsR16NK x)
        (supplyOf w) (plans x z) (cb x z))
      otherOut)
    (alloc : HonestDeviceAllocations10NK w lo hi)
    (published : ∀ x z,
      publicationNK (gameOracleNK G args honest extra x z) mode (supplyOf w) (cb x z)) :
    Close (G.experiment.law.map fun s => (s.2.1, G.experiment.out s))
      (simulatedNK G)
      (distanceNK n r) := by
  have hlaw :
      (G.experiment.law.map fun s => (s.2.1, G.experiment.out s)) =
        (V2.ZK.uniformOfFintype (Keys h)).bind fun x =>
          (V2.Coupling.NK.coins (gameTableNK G args honest extra x) n).bind fun z =>
            (Client.drive (gameOracleNK G args honest extra x z)
              (executionNK (gameOracleNK G args honest extra x z) io mode (args x)
                (stOf (payOfNK G) args honest.toInputsR16NK x)
                (trOf (payOfNK G) args honest.toInputsR16NK x)
                (supplyOf w) (plans x z) (cb x z))
              otherOut (recordedClientNK G x) z.2 []).map fun v => (x, v) := by
    rw [eager_nk G (gameTableNK G args honest extra) exec.queries_covered]
    apply congrArg (PMF.bind _)
    funext x
    apply congrArg (PMF.bind _)
    funext z
    rw [← exec.observe_eq_drive x z]
    unfold PMF.map
    rw [PMF.pure_bind]
    rfl
  rw [hlaw]
  exact client7_nk (V2.ZK.uniformOfFintype (Keys h)) v2Geometry
    (payOfNK G) args honest (recordedClientNK G) extra lo hi otherOut io mode w
    plans cb alloc published

end RealWalletNK

#print axioms eager_nk
#print axioms wallet_budget_nk
#print axioms marginal_nk

end V2.NKWallet.Join.Wallet7NK
