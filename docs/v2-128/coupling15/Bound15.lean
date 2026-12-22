import Campaign15
import Decision15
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

variable (h : MultiRho3.Hash) (q : I → Request) (u : I → InputPair)
local notation "B" => (fun j s => bundle h s e traceOrder (q j))

def aligned : {n k : ℕ} → Wire.Client I V n k → (Fin n → Digest) → Prop
  | _,_,.done _,_ => True
  | _,_,.ask key f,s => aligned (f (h key)) s
  | _,_,.pay j f,s =>
    let b := B j (s 0)
    (∀ i, R3.Stop12.live12 e b (MultiRho3.logOf e h (q j) b) i →
       arithmetic h (u j).pub (u j).trace (s 0) lo hi e traceOrder (q j) i) ∧
    aligned (f (Fourteen.Adaptive.model e traceOrder h q j (s 0))) (Fin.tail s)

theorem agree {n k : ℕ} (t : Wire.Client I V n k) (s : Fin n → Digest)
    (good : sampled e traceOrder h q t s) (eq : aligned e lo hi h q u t s) :
    accurate e traceOrder h q u lo hi t s := by
  induction t with
  | done => trivial
  | ask key f ih => exact ih _ _ good eq
  | pay j f ih =>
    rw [aligned] at eq
    rw [Fourteen.Adaptive.sampled] at good
    rw [accurate]
    exact ⟨good.1,(atRequest e lo hi h (u j) (q j) (s 0)).mpr
      (decision _ _ _ _ _ _ _ _ _ eq.1),ih _ _ good.2 eq.2⟩

def discrepancy := avg keys fun x => Honest.chance (coins (S x) nMax) fun z =>
  sampled e traceOrder (H x z) (R x) (client x) z.2 ∧
    ¬aligned e lo hi (H x z) (R x) (rust x) (client x) z.2

theorem estimate :
    Fourteen.Adaptive.mismatch keys e traceOrder lo hi S R rust client ≤
    discrepancy e keys D pay valid client extra rust lo hi := by
  unfold Fourteen.Adaptive.mismatch discrepancy
  apply Wire.meanMono
  intro x
  unfold Honest.chance
  apply Wire.meanMono
  intro z
  split
  · next bad =>
      exact le_of_eq (ite_eq_left ⟨bad.1,fun a => bad.2 (agree _ _ _ _ _ _ _ _ bad.1 a)⟩).symm
  · split <;> norm_num

theorem comparison (a : ∀ x, MultiRho3.Randomness (S x) nMax → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (Twelve.rows D pay valid x) (rust x) ∧
      Client.linked (H x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (H x z) (a x z) ok)
    (large : SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : SharedLoPoints.new 256#usize = .ok (.Ok hi)) (budget : r ≤ rMax) :
    Close (keys.bind fun x => (coins (S x) nMax).bind fun z =>
      (Client.drive (H x z) (a x z) other (client x) z.2 []).map fun v => (x,v))
      (simulation e keys pay client)
      (620901/10^45 + (1 / 2^211 + discrepancy e keys D pay valid client extra rust lo hi)) := by
  intro test
  exact (campaign e keys D pay valid client extra rust lo hi other a calls large small budget test).trans
    (add_le_add_right (add_le_add_right (estimate e keys D pay valid client extra rust lo hi) _) _)
#print axioms agree
#print axioms estimate
#print axioms comparison
end V2.Coupling.Fifteen
