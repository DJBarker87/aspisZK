import AspisPrivacyCertificate63_69ak
import AspisPrivacyCertificate63_69aj

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeWidths35P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate56gP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62

/-- Transport the already compiled reached-read core through the exact
simulator log identity. All ADDED facts are local branch conditions. -/
theorem reached_precommit_log69 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (k : Fin 8) (target : Store) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (reached_added : Reached35 (nativeHash68 s0 store x u)
      (withCoins50 s0 (jointCoins62 u)) 8 0 store k.val target)
    (entropy_added : getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
      ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec) :
    let a := (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
      (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce).address
    (a,nativeHash68 s0 store x u a) ∈ (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 := by
  have log_added := sim_source_log65 s0 store publish0 (sharedHash62 s0 store x) u
  rw [sharedHash_anchor64] at log_added
  change (sim62 s0 store publish0 (sharedHash62 s0 store x) u).1 =
    (eval (nativeHash68 s0 store x u) (honestCallGuarded21 (withCoins50 s0 (jointCoins62 u)) store)).1 at log_added
  rw [log_added]
  exact reached_precommit_read69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
    store k target sec precheck_added reached_added entropy_added

#print axioms reached_precommit_log69
end PTOP.AspisPrivacyCertificate62
