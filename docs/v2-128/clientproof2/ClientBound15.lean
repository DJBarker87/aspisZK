import Bound15
import ClientExecution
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

-- Specialisation of coupling15/Bound15.lean to the translated payment builder,
-- the client session with a shared oracle, and the browser reservation log.
variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args) (st : K → I → CPublic) (tr : K → I → CTrace)
    (relation : ∀ x j, IOP.Valid (Payment.Pin3.relation (Wire.statement (pay x j)).statement D)
      (R3.Witness.logical (actual (tr x j))))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)

local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "S" => table e traceOrder D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (alloc : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness (tr y) D (pay y) (relation y)) client extra x) nMax →
      I → Digest → Client.Disk → Fin 8 → ClientProof.Dispatch.Allocation)
    (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness (tr y) D (pay y) (relation y)) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))
local notation "A" => (fun x z => Runtime.hooks (H x z) io mode (args x) (st x) (tr x)
  (alloc x z) (plans x z))

variable (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
  (fun y => Runtime.witness (tr y) D (pay y) (relation y)) client extra x) nMax →
    Runtime.Callbacks I)
local notation "B" => (fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
  (alloc x z) (plans x z) (cb x z))

theorem clientComparison
    (published : ∀ x z, Runtime.publication (H x z) mode (alloc x z) (cb x z))
    (success : ∀ x j, call (args x j) = .ok (.Ok (tr x j,st x j)))
    (enc : ∀ x j, ∃ b, (st x j).encode_public_bytes = .ok (.Ok b) ∧
      ProverRefine2.bytes b.val = List.ofFn (Wire.statement (pay x j)).bytes.bytes)
    (cols : ∀ x j, Runtime.Columns (tr x j))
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
  have same : B = A := by
    funext x z
    exact Runtime.executionEq _ _ _ _ _ _ _ _ _ (published x z) (ready x z)
  rw [same]
  refine comparison e keys D pay valid client extra rust lo hi other A ?_ large small budget
  intro x z
  refine ⟨Runtime.scheduleAt (H x z) (st x) (tr x) (alloc x z) false,Store.Valid (H x z),?_,?_,?_⟩
  · exact Runtime.built (H x z) io mode (args x) (st x) (tr x) (alloc x z) (plans x z) D (pay x) (relation x) (success x) (enc x) (cols x)
  · exact Runtime.linked (H x z) io mode (args x) (st x) (tr x) (alloc x z) (plans x z) lo hi (ready x z) (serialEq x z)
  exact Runtime.stored (H x z) io mode (args x) (st x) (tr x) (alloc x z) (plans x z)

#print axioms clientComparison
end V2.Coupling.Fifteen
