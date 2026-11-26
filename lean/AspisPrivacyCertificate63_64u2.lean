import AspisPrivacyCertificate63_64u1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PTOP.AspisPrivacyCertificate56gP
open AspisRR.Round150.StableSelection
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Two explicit nonzero States suffice to avoid any specified State. -/
theorem exists_nonzero_ne64 (w : State) : ∃ z : State, nonzero z ∧ z ≠ w := by
  by_cases h : w 0 = 1
  · refine ⟨fun _ => 2,⟨0,by decide⟩,?_⟩
    intro same_added
    have value := congrFun same_added 0
    rw [h] at value
    norm_num at value
  · refine ⟨witnessState64,witnessState_nonzero64,?_⟩
    intro same_added
    apply h
    exact (congrFun same_added 0).symm

/-- The selected-cover interface in its exact hiddenRead form. -/
theorem selectedCover_hidden64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (cover_added : SelectedCoverRemaining62 s0 store publish0 actual)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (a : Bytes)
    (hidden_added : hiddenRead64 s0.publicInput.pubBytes
      (sim62 s0 store publish0 (sharedHash62 s0 store x) u) a) :
    ∃ j ∈ actual x u, u j ∈ windows57 s0.publicInput.pubBytes.length j a := by
  apply cover_added x u a hidden_added.1 hidden_added.2.1
  have ho := hidden_added.2.2
  cases hr : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 with
  | none => trivial
  | some o => simp only [hr] at ho ⊢; exact ho

/-- Provenance is forced on this branch: EVERY stable covered inventory must
select the actual source nonce. This does not assume every selected value
matches a window, and so applies beyond consumedInventory64. The ADDED
structural hypotheses are exactly the original stable/cover obligations. -/
theorem stable_cover_forces_reservation_nonce64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi)
    (actual : (↥(AD57 s0 store) → State) → (J57 → State) → Finset J57)
    (ext : (↥(AD57 s0 store) → State) → GuardedClass21 s0 → (J57 → State) → Finset J57)
    (stable_added : StableRemaining62 s0 store actual ext)
    (cover_added : SelectedCoverRemaining62 s0 store publish0 actual)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    Sum.inr (0,CoinField50.nonce) ∈ actual x u := by
  by_contra nonce_rest
  obtain ⟨z,nonzero_z,avoid⟩ := exists_nonzero_ne64 sec.nonce
  let v := patch u (actual x u) (fun _ => z)
  obtain ⟨sec',entropy_v,nonce_v⟩ := patch_entropy64 s0 u (actual x u) z sec nonzero_z nonce_rest entropy_added
  have reserved_v : ∃ old ∈ store, old.2 = sec'.nonce := by
    rw [nonce_v]
    exact reserved_added
  have class_same := classMap_reservation_congr64 s0 store x u v sec sec' entropy_added entropy_v reserved_added reserved_v
  have selection := stable_rest64 s0 store actual ext stable_added x u v class_same (by
    intro j rest
    simp only [v,patch,if_neg rest])
  let a := (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec'.nonce).address
  have hidden := reservation_precommit_hidden64 s0 store publish0 x v sec' precheck_added entropy_v reserved_v
  obtain ⟨j,member,window⟩ := selectedCover_hidden64 s0 store publish0 actual cover_added x v a hidden
  rw [selection] at member
  have replaced : v j = z := by simp only [v,patch,if_pos member]
  simp only [a,windows57] at window
  rw [windows56_frame s0.publicInput guard_added (.precommit s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec'.nonce) rfl] at window
  change v j ∈ [sec'.nonce] at window
  rw [replaced,nonce_v] at window
  exact avoid (List.mem_singleton.mp window)

#print axioms exists_nonzero_ne64
#print axioms selectedCover_hidden64
#print axioms stable_cover_forces_reservation_nonce64
end PTOP.AspisPrivacyCertificate62
