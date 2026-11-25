import AspisPrivacyCertificate63_64s4

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate50P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] guarded33

/-- Exact lowered simulator code for the stopping branch. Its observable tag
contains no later-attempt coins or answer values. ADDED inputs are concrete
admission, successful entropy, and the duplicate store nonce. -/
theorem hitCode_reservation64 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (pc : PC50) (sec : Secrets)
    (precheck_added : publicPrecheck21 s0 = true)
    (entropy_added : getSecrets (coinsOf50 pc 0) (s0.data 0).available = .ok sec)
    (reserved_added : ∃ old ∈ store, old.2 = sec.nonce) :
    hitCode62 s0 store publish0 pc =
      .ask .memo s0.publicInput.pubBytes (fun pv =>
        .ask .memo (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant pv sec.nonce).address
          (fun _ => .done (.inl .reservation))) := by
  have entropy : getSecrets ((withCoins50 s0 pc).data 0).coins
      ((withCoins50 s0 pc).data 0).available = .ok sec := entropy_added
  unfold hitCode62 extendedCode62
  rw [guarded_reservation64 (withCoins50 s0 pc) store sec precheck_added entropy reserved_added]
  simp only [outputProgram_ask62,outputProgram_done62,emit62,terminalCall21,terminalOutcome21,
    erase33,toCode58,ExtraFrame.address]
  rfl

/-- The actual class map agrees on any two reservation runs. In particular,
this supplies the class invariance input to the unused-coin test. -/
theorem classMap_reservation_congr64 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u v : J57 → State) (sec sec' : Secrets)
    (entropy_u_added : getSecrets (coinsOf50 (jointCoins62 u) 0) (s0.data 0).available = .ok sec)
    (entropy_v_added : getSecrets (coinsOf50 (jointCoins62 v) 0) (s0.data 0).available = .ok sec')
    (reserved_u_added : ∃ old ∈ store, old.2 = sec.nonce)
    (reserved_v_added : ∃ old ∈ store, old.2 = sec'.nonce) :
    classMap62 s0 store x u = classMap62 s0 store x v := by
  have hu : getSecrets ((withCoins50 s0 (jointCoins62 u)).data 0).coins
      ((withCoins50 s0 (jointCoins62 u)).data 0).available = .ok sec := entropy_u_added
  have hv : getSecrets ((withCoins50 s0 (jointCoins62 v)).data 0).coins
      ((withCoins50 s0 (jointCoins62 v)).data 0).available = .ok sec' := entropy_v_added
  unfold classMap62 guardedPattern21
  simp only [evaluatedPattern_reservation64 _ _ 7 0 store sec hu reserved_u_added,
    evaluatedPattern_reservation64 _ _ 7 0 store sec' hv reserved_v_added]
  rfl

#print axioms hitCode_reservation64
#print axioms classMap_reservation_congr64
end PTOP.AspisPrivacyCertificate62
