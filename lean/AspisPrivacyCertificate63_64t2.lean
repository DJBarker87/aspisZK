import AspisPrivacyCertificate63_64t1

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- All four AddressOnly observations for the provenance selection on two
actual reservation runs. Output, modes, shared flags and EVERY answer are
preserved; same-class and no-alias premises are unnecessary for this core.
ADDED local hypotheses name the two input branches and equal complementary
coordinates. This is not an AddressOnly claim for non-reservation runs. -/
theorem reservation_addressOnly_core64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u v : J57 → State)
    (sec sec' : Secrets) (precheck_added : publicPrecheck21 s0 = true)
    (entropy_u_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (entropy_v_added : getSecrets (coinsOf50 (jointCoins62 v) 0) (s0.data 0).available = .ok sec')
    (reserved_u_added : ∃ old ∈ store, old.2 = sec.nonce)
    (reserved_v_added : ∃ old ∈ store, old.2 = sec'.nonce)
    (rest_added : ∀ j, j ∉ reservationInventory64 s0 store x u → v j = u j) :
    let r := sim62 s0 store publish0 (sharedHash62 s0 store x) u
    let s := sim62 s0 store publish0 (sharedHash62 s0 store x) v
    r.2 = s.2 ∧
    AspisRR.Round150.pathShape (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 u)
      (hitCode62 s0 store publish0 (jointCoins62 u)) =
    AspisRR.Round150.pathShape (fun b => b = s0.publicInput.pubBytes) (sharedHash62 s0 store x) (tapeOf58 v)
      (hitCode62 s0 store publish0 (jointCoins62 v)) ∧
    r.1.map (fun a => decide (a.1 = s0.publicInput.pubBytes)) =
      s.1.map (fun a => decide (a.1 = s0.publicInput.pubBytes)) ∧
    ∀ j : Nat, r.1[j]?.map Prod.snd = s.1[j]?.map Prod.snd := by
  dsimp only
  rw [reservation_path64 s0 store publish0 x u sec precheck_added entropy_u_added reserved_u_added,
    reservation_path64 s0 store publish0 x v sec' precheck_added entropy_v_added reserved_v_added,
    sim_reservation64 s0 store publish0 x u sec precheck_added entropy_u_added reserved_u_added,
    sim_reservation64 s0 store publish0 x v sec' precheck_added entropy_v_added reserved_v_added]
  have ne_u := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce
  have ne_v := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec'.nonce
  have answer : v (.inl 1) = u (.inl 1) := rest_added (.inl 1) (by simp [reservationInventory64])
  refine ⟨rfl,rfl,?_,?_⟩
  · simp only [List.map_cons,List.map_nil,ne_u,ne_v,decide_true,decide_false]
  · intro j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => simpa only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.map_some] using congrArg some answer.symm
      | succ j => simp only [List.getElem?_cons_succ,List.getElem?_nil,Option.map_none]

#print axioms reservation_addressOnly_core64
end PTOP.AspisPrivacyCertificate62
