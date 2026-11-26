import AspisPrivacyCertificate63_69ch
import AspisPrivacyCertificate63_69t

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP PTOP.ComposeWidths35P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PVSim PVSim.Causal PVSim.Prelude AspisRR.Repaired AspisRR.Fixed
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
attribute [local irreducible] sim62 guarded33

/-- A reached precommit can appear in the native replay only at the
published attempt on the distinct-key set. The original entropy, actual
publication, replay membership, address and distinctness facts are ADDED
local antecedents; record alignment is supplied internally. -/
theorem native_precommit_replay_index69 {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k l : Fin 8) (sec : Secrets) (p : Publication)
    (guard_added : sourcePublicCheck s0.publicInput = true)
    (distinct_added : NonceDistinct65 (jointCoins62 u))
    (entropy_added : getSecrets ((withCoins50 s0 (jointCoins62 u)).data k.val).coins
      ((withCoins50 s0 (jointCoins62 u)).data k.val).available = .ok sec)
    (published_added : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published l.val p)
    (e : Bytes × State)
    (member_added : e ∈ replayLogX s0.publicInput p s0.variant
      (nativeHash68 s0 store x u s0.publicInput.pubBytes)
      (((withCoins50 s0 (jointCoins62 u)).data l.val).coins.1)
      (nativeReader62 (nativeHistory68 s0 store x u) l.val)
      (nativeReader62 (nativeHistory68 s0 store x u) l.val))
    (address_added : e.1 = (ExtraFrame.precommit s0.publicInput.pubBytes s0.variant
      (answer (nativeHash68 s0 store x u) (.statement s0.publicInput.pubBytes)) sec.nonce).address) :
    k = l := by
  have nonce_added := precommit_replay_nonce69 s0.publicInput guard_added s0.variant s0.variant _ _ _ _ p _ _
    (native_records_aligned69 (nativeHash68 s0 store x u) (withCoins50 s0 (jointCoins62 u))
      store l.val p published_added) e member_added address_added
  have own_added := get_secrets_nonce36s _ _ _ entropy_added
  apply Fin.ext
  exact distinct_input_nonce68 s0 u distinct_added k.val l.val k.isLt l.isLt
    (own_added.symm.trans nonce_added)

#print axioms native_precommit_replay_index69
end PTOP.AspisPrivacyCertificate62
