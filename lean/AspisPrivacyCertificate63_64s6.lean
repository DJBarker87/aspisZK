import AspisPrivacyCertificate63_64s5

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- The precommit cannot coincide with the shared statement, on any bytes. -/
theorem precommit_ne_statement64 (p : Bytes) (v : Fin 256) (dg n : State) :
    (ExtraFrame.precommit p v dg n).address ≠ p := by
  intro same_added
  have length := (extra_lengths35 p v 0 dg dg n n dg n 0).2.1
  rw [same_added] at length
  omega

/-- Full simulator run of a reservation stop. The only consumed tape cell is
physical position one; terminal output is the reservation tag. -/
theorem sim_reservation64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    let pv := sharedHash62 s0 store x s0.publicInput.pubBytes
    let a := (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant pv sec.nonce).address
    sim62 s0 store publish0 (sharedHash62 s0 store x) u =
      ([(s0.publicInput.pubBytes,pv),(a,u (.inl 1))],some (.inl .reservation)) := by
  dsimp only
  rw [← hitCode_run62,hitCode_reservation64 s0 store publish0 _ sec precheck_added entropy_added reserved_added]
  unfold AspisRR.Round147.run
  rw [AspisRR.Round146.direct_fresh]
  have ne := precommit_ne_statement64 s0.publicInput.pubBytes s0.variant
    (sharedHash62 s0 store x s0.publicInput.pubBytes) sec.nonce
  simp only [AspisRR.Round146.run,put,if_pos rfl,if_neg ne,if_neg ne.symm,Bool.false_eq_true,
    ite_false,ite_true,tapeOf58,dif_pos (show 0+1 < 28427056 by omega)]
  rfl

#print axioms precommit_ne_statement64
#print axioms sim_reservation64
end PTOP.AspisPrivacyCertificate62
