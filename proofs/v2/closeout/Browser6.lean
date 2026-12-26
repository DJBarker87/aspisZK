import Rel2RelBrowserV4
import ClientTenBound15

noncomputable section
namespace V2.Wrap4
open Aeneas Aeneas.Std
open V2.Coupling V2.Coupling.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {K I : Type} {r : ℕ} [Fintype K] (keys : PMF K)
    (pay : K → I → Wire.PublicPayment) (args : K → I → Args)
    (honest : HonestInputPrecondition10 pay args r)
    (lo hi : SharedLoPoints) (io : Store.DurableStorage)
    (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)

local notation "e₀" => V2.Cost2.v2EquivF_comp
local notation "D₀" => V2.Sound.Geom.v2Geometry
local notation "tr" => (fun x j => Construction.made (args x j) (honest.valid x j))
local notation "st" => (fun x j => Construction.published (args x j) (honest.valid x j))
local notation "stmt" => (fun x j => wrap4StmtOfClient (st x j))
local notation "traceOf" => (fun x j => ClientProof.trace (tr x j))
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)
local notation "lanes" => (fun x j => Construction.allFamilies _ (honest.valid x j) _
  (honest.fields_match x j) D₀ (Construction.Auxiliary.families _ (honest.valid x j) _
  (honest.fields_match x j) D₀ (ClientProof.Round.madeBlockEquations (args x j) (honest.valid x j)
    (pay x j) (honest.fields_match x j) (honest.correct_tree x j) D₀)))
local notation "pairs" => (fun x j => Construction.includeBalance (paymentStatement (pay x j)) _
  (honest.valid x j) (Construction.Auxiliary.links _ _ (honest.valid x j)
    (ClientProof.Round.madeBlockLinks (args x j) (honest.valid x j)
      (pay x j) (honest.fields_match x j) (honest.correct_tree x j))))
local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D₀ (args x j) (honest.valid x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D₀ (pay x) (relation x))

/-- The observer sees the complete framed body for each payment. Preparation and
receipt verification refer to the same oracle as the worker and observer. -/
def PagePrivacy : Prop :=
  ∀ {T A R V : Type}
    (ti : AspisV2Wrap4.local_payment_v2.RpcBridgeTransport24 T)
    (ai : AspisV2Wrap4.local_payment_v2.PrepareHost24 A)
    (ri : AspisV2Wrap4.local_payment_v2.RawTraceBuilder24 R)
    (env : K → I → ExecuteEnv24 T A R)
    (req : K → I → AspisV2Wrap4.aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
    (hints : K → I → Array Std.U8 4#usize) (carrier : K → I → alloc.vec.Vec Std.U8)
    (parallel : K → I → Bool) (observer : K → BrowserClient I V nMax r)
    (extra : K → Finset Bytes),
    let client := fun x => compileFramedBrowserClient (req x) (stmt x) (hints x) (carrier x) (observer x)
    let S := Fifteen.table e₀ R3.FieldOrder.layout D₀ pay valid client extra
    let H := Fourteen.Adaptive.oracle S (n := nMax)
    ∀ (plans : ∀ x, MultiRho3.Randomness (S x) nMax →
        I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
      (cb : ∀ x, MultiRho3.Randomness (S x) nMax → Runtime.Callbacks I),
    let B := fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
      supply (plans x z) (cb x z)
    (∀ x z, DurablePublicationContract (H x z) mode supply (cb x z)) →
    (∀ x z j, ∃ t a b, AspisV2Wrap4.local_payment_v2.prepare_payment_core_24_with_digest
      ti ai ri (roDigest32At (H x z)) (env x j).input (env x j).live_leaves (env x j).anchor_leaves
      (env x j).transport (env x j).host (env x j).trace_builder () =
      .ok (.Ok (mkPreparedCore (req x j) (stmt x j) (traceOf x j) (hints x j) (carrier x j)), t, a, b)) →
    (∀ x z j s d plan, Wrap4ProofVerified (roDigest32At (H x z)) () (stmt x j)
      (Client.receipt (H x z) (B x z) j s d plan).out) →
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (emittedBrowserExecuteFramedDrive (H x z) (B x z) ti ai ri (roDigest32At (H x z)) ()
        (env x) (parallel x) (observer x) z.2 []).map fun v => (x, v))
      (simulation e₀ keys pay client) (620901 / 10^45 + 1 / 2^211)

theorem browser_privacy6 (alloc : HonestDeviceAllocations10 w lo hi) :
    PagePrivacy keys pay args honest io mode w := by
  intro T A R V ti ai ri env req hints carrier parallel observer extra client S H plans cb B pub prep verified
  have eq (x : K) (z : MultiRho3.Randomness (S x) nMax) :
      emittedBrowserExecuteFramedDrive (H x z) (B x z) ti ai ri (roDigest32At (H x z)) ()
        (env x) (parallel x) (observer x) z.2 [] =
      Client.drive (H x z) (B x z) (fun _ => .failedSeed) (client x) z.2 [] := by
    rw [emittedBrowserExecuteFramedDrive_eq_new (H x z) (B x z) ti ai ri
      (roDigest32At (H x z)) () (env x) (req x) (stmt x) (traceOf x)
      (hints x) (carrier x) (parallel x) (prep x z)]
    exact emittedBrowserNewFramedDrive_eq_clientDrive (H x z) (B x z) (roDigest32At (H x z)) ()
      (req x) (stmt x) (traceOf x) (hints x) (carrier x) (parallel x) (verified x z) (observer x) z.2 []
  simp only [eq]
  exact clientTen keys D₀ pay args honest client extra lo hi (fun _ => .failedSeed)
    io mode w plans cb alloc pub

#print axioms browser_privacy6
end V2.Wrap4
