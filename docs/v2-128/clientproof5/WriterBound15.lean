import SubmittedBound15
import SecretChecks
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


variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (args : K → I → Args)
    (ok : ∀ x j, Construction.ValidInput (args x j))

local notation "tr" => (fun x j => Construction.made (args x j) (ok x j))
local notation "st" => (fun x j => Construction.published (args x j) (ok x j))

variable (fields : ∀ x j, Construction.Request.fields (args x j) = Construction.Request.inputs (pay x j))
    (families : ∀ x j, Construction.Auxiliary.Blocks (Wire.statement (pay x j)).statement D (Construction.made (args x j) (ok x j)))
    (links : ∀ x j, Construction.Auxiliary.BlockLinks (Wire.statement (pay x j)).statement (Construction.made (args x j) (ok x j)))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
    (io : Store.DurableStorage) (mode : AspisV2Client.f5w24_prover.wallet_driver.Selected)

local notation "lanes" => (fun x j => Construction.allFamilies _ (ok x j) _ (fields x j) D (Construction.Auxiliary.families _ (ok x j) _ (fields x j) D (families x j)))
local notation "pairs" => (fun x j => Construction.includeBalance (paymentStatement (pay x j)) _ (ok x j) (Construction.Auxiliary.links _ _ (ok x j) (links x j)))
local notation "relation" => (fun x j => Construction.validTrace (paymentStatement (pay x j))
  D (args x j) (ok x j) (lanes x j) (pairs x j))
local notation "valid" => (fun x => Runtime.witness (tr x) D (pay x) (relation x))
local notation "rust" => (fun x => Runtime.input (st x) (tr x))
local notation "S" => table e traceOrder D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

variable (w : AspisV2Client.f5w24_prover.WorkerScratch24)
local notation "supply" => (fun (_ : I) (_ : Digest) (_ : Client.Disk) (_ : Fin 8) => Workspace.fresh w)
variable (plans : ∀ x, MultiRho3.Randomness (table e traceOrder D pay (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (Construction.Auxiliary.families _ (ok y j) _ (fields y j) D (families y j)))
        (Construction.includeBalance _ _ (ok y j) (Construction.Auxiliary.links _ _ (ok y j) (links y j))))) client extra x) nMax →
      I → Digest → Client.Disk → PMF (Fin 8 → Fourteen.Worker.Plan))

variable (cb : ∀ x, MultiRho3.Randomness (table e traceOrder D pay
  (fun y => Runtime.witness
      (fun j => Construction.made (args y j) (ok y j)) D (pay y)
      (fun j => Construction.validTrace (paymentStatement (pay y j)) D (args y j)
        (ok y j) (Construction.allFamilies _ (ok y j) _ (fields y j) D (Construction.Auxiliary.families _ (ok y j) _ (fields y j) D (families y j)))
        (Construction.includeBalance _ _ (ok y j) (Construction.Auxiliary.links _ _ (ok y j) (links y j))))) client extra x) nMax →
    Runtime.Callbacks I)
local notation "B" => (fun x z => Runtime.execution (H x z) io mode (args x) (st x) (tr x)
  supply (plans x z) (cb x z))

theorem writerComparison
    (new : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (published : ∀ x z, Runtime.publication (H x z) mode supply (cb x z))
    (after : ∀ x j, Construction.Request.correctTree (pay x j))
    (jobs : ∀ x z j s i, Workspace.tasks (H x z) w
      (st x j) (tr x j) (block (attemptSeed (H x z) s i)))
    (suffix : ∀ x z j s i, ClientProof.Seeded.checkedSuffix (H x z) w
      (st x j) (tr x j) lo hi (block (attemptSeed (H x z) s i)))
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) (budget : r ≤ rMax) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z) (B x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  exact submittedComparison e keys D pay args ok fields
    (fun x j => Construction.Auxiliary.families _ (ok x j) _ (fields x j) D (families x j))
    (fun x j => Construction.Auxiliary.links _ _ (ok x j) (links x j))
    client extra lo hi other io mode w plans cb new published after jobs
    (fun x z j s i => ClientProof.Seeded.includeErrors _ _ _ _ _ _ _ (suffix x z j s i))
    large small budget

#print axioms writerComparison
end V2.Coupling.Fifteen
