import CampaignWallet

noncomputable section
namespace V2.Coupling.R3
open AspisV2Prover f5w24_prover Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open Capacity Joint Attempted Helper3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {I : Type} (j : I) (e : Fin orderF ≃ Sound.F) (family : I → PublicPayment)
  (w : ∀ i, Online.Witness (statement (family i)))
  (input : I → InputPair) (digest : I → Digest) (lo hi : SharedLoPoints)
  (other : Retry5.Output → Wire.Result) (refusal : other refused = .failedSeed)

local notation "T" => (probe j 1 false)
local notation "A" => (SourceCoins e family T w)
local notation "W" => (wallet input digest lo hi other traceOrder e family w T)

include refusal in
theorem prior (a : A) :
    W [(digest j,a.2 0)] a = PMF.pure true := by
  unfold wallet
  simp only [probe,execute,actions,repeated _ _ _ _ _ _ _ _ (List.mem_singleton_self _)]
  simp [observe,refused,Aeneas.Std.Result.match.ok] at refusal ⊢
  simp [refusal]

/- Some fixed one-record history refutes pointwise refinement. With one
request the master vector is injective on every sample. -/
include refusal in
theorem historyGap
    (mask : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (rustActOf (statement (family i)).statement (coeffWitness (w i).2.1.1)) (w i).2.2.2) :
    (∀ a : A, Function.Injective a.2) ∧
    ∃ s : Digest, ¬ RefinesUntilFailure e family T w (W [(digest j,s)]) := by
  refine ⟨fun _ _ _ _ => Subsingleton.elim _ _, ?_⟩
  by_contra! all
  apply fullStore j e family w mask (fun _ _ => none)
  intro a
  have h := all (a.2 0) a
  rw [prior j e family w input digest lo hi other refusal a] at h
  exact h

/-- When attempt zero rejects, the first retry key is retained in the
initially empty store. Reusing its seed as a master stops before the body. -/
theorem retryThenMaster (H : Hash) (s d : Digest) (u : InputPair)
    (body : Fin 8 → List Bytes)
    (reject : trial H u.pub u.trace s lo hi 0 = .ok (.Err .Rejected))
    (distinct : H (retryKey s 1) ≠ s) :
    let z := (walk 8 (schedule H s d u lo hi body) []).store
    (d,s) ∈ z ∧ (d,H (retryKey s 1)) ∈ z ∧
      walk 8 (schedule H (H (retryKey s 1)) d u lo hi body) z = ⟨refused,z,[]⟩ ∧
      [s,H (retryKey s 1)].Nodup := by
  let x := schedule H s d u lo hi body
  have more : Retry5.classify (item (x 0)) = .inl (idx 0) := by
    change Retry5.classify (idx 0,trial H u.pub u.trace s lo hi 0) = _
    rw [reject]
    rfl
  have key : (Fin.tail x 0).key = (d,H (retryKey s 1)) := by
    change (x 1).key = _
    simp [x,schedule,retry]
  have keep : (d,H (retryKey s 1)) ∈ (walk 8 x []).store := by
    rw [walk,(fresh [] _).mpr List.not_mem_nil,more,← key]
    exact first 6 (Fin.tail x) _
  exact ⟨firstKey _ _ _ _ _ _ _ _, keep, repeated _ _ _ _ _ _ _ _ keep,
    by simp [Ne.symm distinct]⟩

#print axioms prior
#print axioms historyGap
#print axioms retryThenMaster
end V2.Coupling.R3
