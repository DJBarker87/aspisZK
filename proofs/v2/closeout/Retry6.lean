import Bounds
import WalletJoint

noncomputable section
namespace V2.Complete
open Aeneas Aeneas.Std AspisV2Prover f5w24_prover
open V2.Sound V2.Sound.Geom V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.Coupling V2.Coupling.Fifteen V2.Coupling.Fifteen.Arith
open V2.Coupling.R3 V2.Coupling.R3.Stop12 V2.ProverRefine2
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
local notation "e₀" => V2.Cost2.v2EquivF_comp
attribute [local irreducible] V2.Cost2.v2EquivF_comp MultiRho3.logOf Wire.Joint.realArith
  Wire.Attempted.coeffWitness V2.Helper3.rustActOf V2.Coupling.Fifteen.bundle
  honestReq honestW honestL trial

/-- A publishing guard returns its own challenges. A rejection requests a retry.
The transcript error terminates the loop and is charged separately. -/
theorem refines_live_row (W : Online.Coins) (L : Online.Log) (t : Fin 8 → Retry5.Trial)
    (runs : AtLive12 e₀ W L t) (i : Fin 8) (live : live12 e₀ W L i) :
    Retry5.RefinesAttemptAt (StrictRank.check12 e₀ Trial.Domain.node)
        (idx i, t i) (challenges (replies L i)) ∧
    (verdict12 e₀ L i = .inr none → t i = .ok (.Err .Transcript)) := by
  refine ⟨⟨?_, ?_⟩, runs.scan i live⟩
  · intro z hz
    have same := ((StrictRank.publishes12 _ _ _ _).mp hz).2.2.2
    subst z
    obtain ⟨_, q, hq⟩ := verdict_inr_some_parts L i hz
    obtain ⟨out, ranks, ho, _⟩ := runs.emit i live hz q hq
    exact ⟨out, ranks, ho⟩
  · intro reason hr
    exact Or.inl (runs.reject i live (by unfold verdict12; rw [hr]; rfl))

section Wallet
variable {I : Type} (pay : Unit → I → Wire.PublicPayment) (args : Unit → I → ClientProof.Args)
    {r : ℕ} (honest : ClientProof.HonestInputPrecondition10 pay args r) (j : I)
    (lo hi : SharedLoPoints) (allocP : HonestDeviceAllocations lo hi)
    (H : MultiRho3.Hash) (s : Digest) (i : Fin 8)
local notation "u" => walletInput pay args honest j
local notation "v" => walletValid pay args honest j
local notation "W" => honestW (pay () j) v H s
local notation "L" => honestL (pay () j) v H s

include allocP in
theorem wallet_row_refines (live : live12 e₀ W L i) :
    let a := OpenHash.V2.Retry5.schedule (host H) (fast H) (u).pub (u).trace (block s) lo hi 0#u8 8 rfl i
    Retry5.RefinesAttemptAt (StrictRank.check12 e₀ Trial.Domain.node) a (challenges (replies L i)) ∧
    (verdict12 e₀ L i = .inr none → a.2 = .ok (.Err .Transcript)) := by
  obtain ⟨ht, hp, hc⟩ := wallet_clauses pay args honest j
  have branches := Fifteen.decision H (u).pub (u).trace s lo hi e₀ R3.FieldOrder.layout
    (honestReq (pay () j) v)
    (honest_arith (pay () j) (honest.fingerprints () j) v u ht hp hc lo hi allocP H s)
  have runs : AtLive12 e₀ W L (trial H (u).pub (u).trace s lo hi) := by
    rw [honestL_eq, honestW_eq]
    exact (Fifteen.attempt H (u).pub (u).trace s lo hi e₀ R3.FieldOrder.layout
      (honestReq (pay () j) v)).mp branches
  rw [Coupling.row]
  exact refines_live_row W L _ runs i live

/- Specialise the same row to the translated driver, including its seed derivation. -/
include allocP in
theorem pinned_row_refines (live : live12 e₀ W L i)
    (hh : HostOracle (block ∘ H)) (hf : FastOracle (block ∘ H)) :
    let a := Retry5.schedule (u).pub (u).trace (block s) lo hi 0#u8 8 rfl i
    Retry5.RefinesAttemptAt (StrictRank.check12 e₀ Trial.Domain.node) a (challenges (replies L i)) ∧
    (verdict12 e₀ L i = .inr none → a.2 = .ok (.Err .Transcript)) := by
  have h := wallet_row_refines pay args honest j lo hi allocP H s i live
  have a : host H = aspis_prover.host_hashv := (funext hh).symm
  have b : fast H = speed_kernels.sha256_fast.sha256 := (funext hf).symm
  rw [a, b] at h
  exact h

end Wallet
#print axioms refines_live_row
#print axioms wallet_row_refines
#print axioms pinned_row_refines
end V2.Complete
