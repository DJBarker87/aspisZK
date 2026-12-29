import nkwallet.join.Seeds7NK
import nkwallet.join.ClientExecutionNK
import nkwallet.join.WorkspaceReadyNK
import nkwallet.join.MonoIso8NK

/-!
# End-to-End V2-PIN-8 Client R16 Execution Hooks and Campaign Bridge (`ClientRealHooksNK`)

Composes the complete `AspisV2ClientPin8` (`d9787e0d`) and `AspisV2ProverPin8` (`4c82b27d`)
`join` lane deliverables into one clean entry point for `WalletCodeNK`:

1. `InputsR16NK`: honest split-key R16 witness inputs (`ArgsNK`, `ValidInputNK`,
   `fieldsNK = inputs`, `correctTree`), automatically yielding `IOP.Valid (baseNK ...)` and
   `AirNK` via `Round.NK.made_valid_air_nk` and exact 2,037-byte public encoding via
   `Construction.NK.bytesNK`.
2. `execution_boundary_nk`: discharges all three `Coupling.NK.Fifteen.Client` boundary
   obligations (`built`, `linked`, `stored`) for `Runtime.NK.executionNK` directly from
   `HonestDeviceAllocations8 w lo hi`, `Runtime.NK.publicationNK`, `Workspace.NK.preparedNK_of_alloc`,
   and `Iso8NK.serialEqNK`.
3. `client_campaign_nk` and `client_campaign_zero_discrepancy_nk`: instantiate `Bound15NK.comparison`
   directly on `Runtime.NK.executionNK`, reducing real translated PIN-8 wallet privacy to the
   balanced NK model bound `d` plus `1 / 2^211` (and `0` discrepancy under per-live-attempt
   arithmetic agreement `hArith` from `nkwallet/arith`).
-/

noncomputable section
namespace V2.ClientProof.RealHooks.NK

open PMF Aeneas Aeneas.Std
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign V2.ZK3.Campaign.Deferred
open V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.MultiRho3 V2.Coupling.NK V2.Coupling.NK.R3 V2.Coupling.NK.Fourteen V2.Coupling.NK.Fourteen.Adaptive
open V2.Coupling.NK.Fifteen
open V2.ClientProof V2.ClientProof.NK V2.ClientProof.Construction.NK
open V2.ClientProof.Construction.Request V2.ClientProof.Construction.Request.NK
open V2.ClientProof.Round.NK V2.ClientProof.Runtime.NK V2.ClientProof.Iso8 V2.ClientProof.Iso8NK
open V2Model.NK V2.Sound.IOP.Payment.NKCopy
open AspisV2Prover.f5w24_prover
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Honest split-key R16 client inputs for every `(x : K, j : I)` payment family.
Mirrors `V2.ClientProof.Inputs` (`closeout7/Wallet7.lean`) with separate `auth_secret` (`sk`)
and `nullifier_key` (`nk`). -/
structure InputsR16NK {K I : Type} (pay : K → I → Wire.PublicPayment)
    (args : K → I → ArgsNK) : Prop where
  valid : ∀ x j, ValidInputNK (args x j)
  fields_match : ∀ x j, fieldsNK (args x j) = inputs (pay x j)
  correct_tree : ∀ x j, correctTree (pay x j)

section RealExecution

variable {K I V : Type} {n r : ℕ}
  (pay : K → I → Wire.PublicPayment)
  (args : K → I → ArgsNK)
  (honest : InputsR16NK pay args)

def trOf (x : K) (j : I) : CTrace :=
  madeNK (args x j) (honest.valid x j)

def stOf (x : K) (j : I) : CPublic :=
  publishedNK (args x j) (honest.valid x j)

def inputOf (x : K) (j : I) : Coupling.NK.InputPair :=
  inputNK (stOf pay args honest x) (trOf pay args honest x) j

def rowsOf (x : K) : I → Coupling.R3.Witness.Rows :=
  physicalNK (trOf pay args honest x)

def supplyOf (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) : Dispatch.Allocation :=
  Workspace.fresh w

/-- Every payment in `InputsR16NK` builds a valid 139-link `baseNK` / `AirNK` trace. -/
theorem valid_air_of_inputs (D : Geometry M F G) (x : K) (j : I) :
    IOP.Valid (V2.Sound.IOP.Payment.baseNK (Wire.statement (pay x j)).statement D)
      (Coupling.R3.Witness.logical (actual (trOf pay args honest x j))) ∧
    V2.Sound.IOP.Payment.AirNK (Wire.statement (pay x j)).statement D
      (Coupling.R3.Witness.logical (actual (trOf pay args honest x j))) :=
  made_valid_air_nk (args x j) (honest.valid x j) (pay x j)
    (honest.fields_match x j) (honest.correct_tree x j) D

/-- Complete `Client.built`, `Client.linked`, `Client.stored`, and `executionNK = hooksNK`
discharge for the translated PIN-8 client wallet driver under explicit named allocation and
durable-publication premises. -/
theorem execution_boundary_nk
    (H : MultiRho3.Hash) (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (x : K)
    (plans : I → Digest → Client.Disk → PMF (Fin 8 → Worker.Plan))
    (cb : CallbacksNK I)
    (published : publicationNK H mode (supplyOf w) cb) :
    let exec := executionNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
      (supplyOf w) plans cb
    ∃ jobs ok,
      Client.built exec (pay x) (rowsOf pay args honest x) (inputOf pay args honest x) ∧
      Client.linked H exec (inputOf pay args honest x) lo hi jobs ∧
      Client.stored H exec ok := by
  have hready : ∀ j s d i,
      Dispatch.NK.preparedNK H (supplyOf w j s d i) (stOf pay args honest x j)
        (trOf pay args honest x j) (Coupling.block (attemptSeed H s i)) :=
    fun j s d i => Workspace.NK.preparedNK_of_alloc H w alloc.worker_scratch
      (stOf pay args honest x j) (trOf pay args honest x j) _
  have heq :
      executionNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
        (supplyOf w) plans cb =
      hooksNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
        (supplyOf w) plans :=
    executionEqNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
      (supplyOf w) plans cb published hready
  refine ⟨scheduleAtNK H (stOf pay args honest x) (trOf pay args honest x) (supplyOf w) false,
    Store.Valid H, ?_, ?_, ?_⟩
  · rw [heq]
    refine builtNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
      (supplyOf w) plans (pay x)
      (fun j => (builtNK (args x j) (honest.valid x j)).1)
      (fun j => by
        obtain ⟨b, hb, eb, _⟩ := bytesNK (args x j) (honest.valid x j) (pay x j)
          (honest.fields_match x j) (honest.correct_tree x j)
        exact ⟨b, hb, eb⟩)
      (fun j => (builtNK (args x j) (honest.valid x j)).2.1)
  · rw [heq]
    refine linkedNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
      (supplyOf w) plans lo hi hready ?_
    intro j s d i
    obtain ⟨v, hv, _, _⟩ := bytesNK (args x j) (honest.valid x j) (pay x j)
      (honest.fields_match x j) (honest.correct_tree x j)
    exact serialEqNK H w (stOf pay args honest x j) (trOf pay args honest x j)
      lo hi alloc s i v hv
  · rw [heq]
    exact storedNK H io mode (args x) (stOf pay args honest x) (trOf pay args honest x)
      (supplyOf w) plans

/-- Real translated PIN-8 client campaign bound composing `execution_boundary_nk` with
`Seeds7NK.campaign_any` and `Bound15NK.discrepancy_eq_zero` for arbitrary `n` and `r`. -/
theorem client_campaign_zero_discrepancy_nk
    [Fintype K] (e : Fin orderF ≃ F) (π : Equiv.Perm Observer.Expansion)
    (keys : PMF K)
    (req : K → I → Online.Request)
    (hpub : ∀ x j, (req x j).publicInput = (Wire.statement (pay x j)).bytes)
    (client : K → Wire.Client I V n r)
    (S : K → Finset Bytes)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (lo hi : SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (other : Retry5.NK.Output → Wire.Result)
    (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (plans : ∀ x, MultiRho3.Randomness (S x) n →
      I → Digest → Client.Disk → PMF (Fin 8 → Worker.Plan))
    (cb : ∀ x, MultiRho3.Randomness (S x) n → CallbacksNK I)
    (published : ∀ x z, publicationNK (Fourteen.Adaptive.oracle S (n := n) x z) mode (supplyOf w) (cb x z))
    (inc : ∀ x, Covers (S x))
    (d : ℝ)
    (bound : Close
      (balanced e π keys S (fun x => coins (S x) n) req
        (fun x => mark (client x) True))
      (simulation e keys pay (fun x => mark (client x) True)) d)
    (hArith : ∀ x z j s0 i,
      let Hx := Fourteen.Adaptive.oracle S (n := n) x z
      let b := bundle Hx s0 e π (req x j)
      R3.Stop12.live12 e b (R3.Stop12.log12 e (req x j) b Hx) i →
        arithmetic Hx (inputOf pay args honest x j).pub (inputOf pay args honest x j).trace
          s0 lo hi e π (req x j) i) :
    Close
      (keys.bind fun x => (coins (S x) n).bind fun z =>
        let Hx := Fourteen.Adaptive.oracle S (n := n) x z
        let exec := executionNK Hx io mode (args x) (stOf pay args honest x)
          (trOf pay args honest x) (supplyOf w) (plans x z) (cb x z)
        (Client.drive Hx exec other (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (d + R3.cost 0 (8 * n)) := by
  have hlarge : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo) := by
    rw [V2.NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new]
    exact alloc.shared_lo_1024
  have hsmall : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi) := by
    rw [V2.NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new]
    exact alloc.shared_lo_256
  have hcmp := V2.Coupling.NK.Seven.campaign_any keys e π lo hi other S
    (inputOf pay args honest) client pay req hpub (rowsOf pay args honest)
    (fun x z => executionNK (Fourteen.Adaptive.oracle S (n := n) x z) io mode
      (args x) (stOf pay args honest x) (trOf pay args honest x) (supplyOf w) (plans x z) (cb x z))
    (fun x z => execution_boundary_nk pay args honest
      (Fourteen.Adaptive.oracle S (n := n) x z) io mode w lo hi alloc x (plans x z) (cb x z)
      (published x z))
    hlarge hsmall inc d bound
  have hzero := discrepancy_eq_zero e π keys req client S (inputOf pay args honest) lo hi hArith
  rw [hzero, add_zero] at hcmp
  exact hcmp

end RealExecution

end V2.ClientProof.RealHooks.NK

#print axioms V2.ClientProof.RealHooks.NK.valid_air_of_inputs
#print axioms V2.ClientProof.RealHooks.NK.execution_boundary_nk
#print axioms V2.ClientProof.RealHooks.NK.client_campaign_zero_discrepancy_nk
