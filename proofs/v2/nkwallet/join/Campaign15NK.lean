import nkwallet.join.Hooks15NK

noncomputable section
namespace V2.Coupling.NK.Fifteen
open ZK3.Honest ZK3.Campaign.Deferred
open PMF Sound Sound.IOP Sound.RO Sound.RO.Exchange ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open MultiRho3 Fourteen.Adaptive R3 AspisV2Prover f5w24_prover
open Wire.Joint Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {K I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (π : Equiv.Perm Observer.Expansion)
    [Fintype K] (keys : PMF K)
    (pay : K → I → Wire.PublicPayment)
    (req : K → I → Online.Request)
    (hpub : ∀ x j, (req x j).publicInput = (Wire.statement (pay x j)).bytes)
    (rows : K → I → Coupling.R3.Witness.Rows)
    (client : K → Wire.Client I V n r)
    (S : K → Finset Bytes)
    (rust : K → I → InputPair) (lo hi : SharedLoPoints)
    (other : Retry5.NK.Output → Wire.Result)
local notation "R" => req
local notation "H" => Fourteen.Adaptive.oracle S (n := n)
local notation "C" => (fun x => coins (S x) n)
local notation "T" => (fun x => mark (client x) True)

theorem atRequest (h : MultiRho3.Hash) (t : InputPair) (q : Request) (s : Digest) :
    Fourteen.stages h t.pub t.trace s lo hi e (bundle h s e π q)
      (R3.Stop12.log12 e q (bundle h s e π q) h) ↔
    branches h t.pub t.trace s lo hi e π q :=
  (Fourteen.stageIff _ _ _ _ _ _ _ _ _).trans (attempt _ _ _ _ _ _ _ _ _).symm

include hpub in
theorem campaign (a : ∀ x, MultiRho3.Randomness (S x) n → Client.Hooks I)
    (calls : ∀ x z, ∃ jobs ok,
      Client.built (a x z) (pay x) (rows x) (rust x) ∧
      Client.linked (H x z) (a x z) (rust x) lo hi jobs ∧
      Client.stored (H x z) (a x z) ok)
    (large : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2ProverPin8.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi))
    (inc : ∀ x, Covers (S x)) (size : n = 2^20)
    (d : ℝ)
    (bound : Close (balanced e π keys S C R T) (simulation e keys pay T) d) :
    Close (keys.bind fun x => (coins (S x) n).bind fun z =>
      (Client.drive (H x z) (a x z) other (client x) z.2 []).map fun v => (x, v))
      (simulation e keys pay client)
      (d + (1 / 2^211 + Fourteen.Adaptive.mismatch keys e π lo hi S R rust client)) := by
  choose jobs ok build link store using calls
  let pool : ∀ x z, Pool (H x z) (rust x) lo hi :=
    fun x z => ⟨jobs x z, (a x z).plans, fun j s d i => (link x z j s d i).2⟩
  have h := walletBound e π keys S R pay client rust lo hi other pool large small inc size d bound
  unfold threaded at h
  simp only [Fourteen.Adaptive.serialise] at h
  have eq : ∀ x z, Client.drive (H x z) (a x z) other (client x) z.2 [] =
      Fourteen.Adaptive.wallet (H x z) (R x) (rust x) lo hi other (client x) z.2 [] :=
    fun x z => Client.adapt _ _ _ (req x) (hpub x) _ _ _ _ _ _ _ (build x z) (link x z) (store x z)
      _ _ _ (store x z).1
  simp only [eq]
  exact h

#print axioms atRequest
#print axioms campaign
end V2.Coupling.NK.Fifteen
