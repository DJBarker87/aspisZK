import ClientBound15
import ClientCopies
noncomputable section
namespace V2.Coupling.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3 ClientProof
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 150000

attribute [local irreducible] Construction.made Construction.published Payment.Pin3.relation
  Construction.RemainingLanes Construction.Copies ClientProof.actual
def paymentStatement (p : Wire.PublicPayment) := (Wire.statement p).statement

variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (ok : ∀ x j, Construction.ValidInput (args x j))

local notation "tr" => (fun x j => Construction.made (args x j) (ok x j))
local notation "st" => (fun x j => Construction.published (args x j) (ok x j))

variable (lanes : ∀ x j, Construction.RemainingLanes (Wire.statement (pay x j)).statement D (Construction.made (args x j) (ok x j)))
    (pairs : ∀ x j, Construction.Copies (Wire.statement (pay x j)).statement (Construction.made (args x j) (ok x j)))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)

local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D (args x j) (ok x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "S" => table e traceOrder D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (alloc : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (lanes y j) (pairs y j))) client extra x) nMax →
      I → Digest → Client.Disk → Fin 8 → ClientProof.Dispatch.Allocation)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (lanes y j) (pairs y j))) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))

variable (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
  (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (lanes y j) (pairs y j))) client extra x) nMax →
    Runtime.Callbacks I)
local notation "B" => (fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
  (alloc x z) (plans x z) (cb x z))

theorem constructedComparison
    (published : ∀ x z, Runtime.publication (H x z) mode (alloc x z) (cb x z))
    (enc : ∀ x j, ∃ b, (st x j).encode_public_bytes = .ok (.Ok b) ∧
      ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pay x j)).bytes.bytes)
    (ready : ∀ x z j s d i, ClientProof.Dispatch.prepared (H x z) (alloc x z j s d i)
      (st x j) (tr x j) (block (attemptSeed (H x z) s i)))
    (serialEq : ∀ x z j s d i, Fourteen.Worker.serial
      (Runtime.scheduleAt (H x z) (st x) (tr x) (alloc x z) false j s d i) =
      trial (H x z) (ClientProof.statement (st x j)) (ClientProof.trace (tr x j)) s lo hi i)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) (budget : r ≤ rMax) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z) (B x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  exact clientComparison e keys D pay args st tr relation client extra lo hi other io mode alloc plans cb
    published (fun x j => (Construction.built _ (ok x j)).1) enc
    (fun x j => (Construction.built _ (ok x j)).2.1) ready serialEq large small budget

#print axioms constructedComparison
end V2.Coupling.Fifteen
