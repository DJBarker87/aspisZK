import Hooks15
noncomputable section
namespace V2.Coupling.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Twelve Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {K I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    [Fintype K] (keys : PMF K) (D : Geometry M F G)
    (pay : K → I → Wire.PublicPayment)
    (valid : ∀ x j, ValidTrace (Payment.Pin3.relation (Wire.statement (pay x j)).statement D))
    (client : K → Wire.Client I V nMax r) (extra : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.Output → Wire.Result)
local notation "W" => Twelve.payment e D pay valid
local notation "R" => (fun x => requests (pay x) (W x))
local notation "S" => table e traceOrder D pay valid client extra
local notation "H" => Fourteen.Adaptive.oracle S (n := nMax)

theorem atRequest (h : MultiRho3.Hash) (t : InputPair) (q : Request) (s : Digest) :
    Fourteen.stages h t.pub t.trace s lo hi e (bundle h s e traceOrder q)
      (MultiRho3.logOf e h q (bundle h s e traceOrder q)) ↔
    branches h t.pub t.trace s lo hi e traceOrder q :=
  (Fourteen.stageIff _ _ _ _ _ _ _ _ _).trans (attempt _ _ _ _ _ _ _ _ _).symm

theorem campaign (a : ∀ x, MultiRho3.Randomness (S x) nMax → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (Twelve.rows D pay valid x) (rust x) ∧
      Client.linked (H x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (H x z) (a x z) ok)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) (budget : r ≤ rMax) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z) (a x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + Fourteen.Adaptive.mismatch keys e traceOrder lo hi S R rust client)) := by
  choose jobs ok build link store using calls
  let pool : ∀ x z, Pool (H x z) (rust x) lo hi :=
    fun x z => ⟨jobs x z, (a x z).plans, fun j s d i => (link x z j s d i).2⟩
  have h := wallet e traceOrder keys D pay valid client extra rust lo hi other pool large small budget
  unfold threaded at h
  simp only [Fourteen.Adaptive.serialise] at h
  have eq : ∀ x z, Client.drive (H x z) (a x z) other (client x) z.2 [] =
      Fourteen.Adaptive.wallet (H x z) (R x) (rust x) lo hi other (client x) z.2 [] :=
    fun x z => Client.adapt _ _ _ (W x) _ _ _ _ _ _ _ (build x z) (link x z) (store x z)
      _ _ _ (store x z).1
  simp only [eq]
  exact h
#print axioms atRequest
#print axioms campaign
end V2.Coupling.Fifteen
