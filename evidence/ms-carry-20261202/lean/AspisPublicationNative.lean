import AspisPublicationReplay
import AspisPrivacyCertificate63_69t

noncomputable section
open Classical
namespace ManySpend2.AspisPublication
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open PVSim PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeReplayX
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate57fP
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Replace the old nonce-erasing projection. The attempt ordinal is used
privately to select the PUBLIC used key; neither the ordinal nor replay is
an additional wire field. Nothing is emitted on bottom/terminal/failure. -/
def reply {C D : Type} (s : CallInputs21 C D) (serialize : Serializer8) :
    Option (Observation31 (PVSim.Causal.Publication × List (Bytes × State))) → Option Publication
  | some (.inr (some (k,z))) => some (wire serialize s.publicInput z.1 (s.data k.val).coins.1)
  | _ => none

/-- On every publishing native execution the oracle-relative decoder recovers
all original pairs. Native containment supplies faithfulness internally.
Only parser round trip and the actual publication branch are retained. -/
theorem native_recovery {C D : Type} (s : CallInputs21 C D) (store : Store)
    (H : Hash) (k : Nat) (pub : PVSim.Causal.Publication)
    (published : (eval (nativeLabelHash36s H) (guarded33 s store)).2.outcome = .published k pub)
    (decode : Decoder) (serialize : Serializer8)
    (parser : ParserRoundTrip decode serialize s.variant) :
    replay decode H (wire serialize s.publicInput pub (s.data k).coins.1) =
      replayLogX s.publicInput pub s.variant (H s.publicInput.pubBytes) (s.data k).coins.1
        (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k)
        (nativeReader62 (eval (nativeLabelHash36s H) (guarded33 s store)).1 k) := by
  apply replay_recovers_X decode H _ ⟨pub,s.variant⟩
    (wire_decodes decode serialize s.variant parser s.publicInput pub (s.data k).coins.1)
  intro e he
  exact (native_replay63 s store H k pub published e he).1

/-- The exact public record returned from an actual successful sim62 branch.
The selected key is the existing joint tape's nonce coordinate. -/
theorem sim_reply_published {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8)
    (pub : PVSim.Causal.Publication) (serialize : Serializer8)
    (published : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    reply (withCoins50 s0 (jointCoins62 u)) serialize
      (sim62 s0 store id (sharedHash62 s0 store x) u).2 =
      some (wire serialize s0.publicInput pub (u (.inr (k,.nonce)))) := by
  rw [sim_published_replay69 s0 store id x u k pub published]
  simp only [reply,id_eq,withCoins_coins50]
  rfl

/-- Simulated publication recovery with no extra transcript/readback/Good or
collision-exclusion hypothesis. This is the model's extended replay; the
Rust-verifier read-program and byte-parser refinements remain separate. -/
theorem sim_recovery {C D : Type} (s0 : CallInputs21 C D) (store : Store)
    (x : ↥(AD57 s0 store) → State) (u : J57 → State) (k : Fin 8)
    (pub : PVSim.Causal.Publication) (decode : Decoder) (serialize : Serializer8)
    (parser : ParserRoundTrip decode serialize s0.variant)
    (published : (eval (nativeLabelHash36s (nativeHash68 s0 store x u))
      (guarded33 (withCoins50 s0 (jointCoins62 u)) store)).2.outcome = .published k.val pub) :
    replay decode (nativeHash68 s0 store x u)
      (wire serialize s0.publicInput pub (u (.inr (k,.nonce)))) =
      replayLogX s0.publicInput pub s0.variant (nativeHash68 s0 store x u s0.publicInput.pubBytes)
        (u (.inr (k,.nonce))) (nativeReader62 (nativeHistory68 s0 store x u) k.val)
        (nativeReader62 (nativeHistory68 s0 store x u) k.val) := by
  have h := native_recovery (withCoins50 s0 (jointCoins62 u)) store
    (nativeHash68 s0 store x u) k.val pub published decode serialize parser
  simpa only [withCoins_coins50,coinsOf50,jointCoins62,
    (withCoins_public50 s0 (jointCoins62 u)).1,
    (withCoins_public50 s0 (jointCoins62 u)).2] using h

#print axioms native_recovery
#print axioms sim_reply_published
#print axioms sim_recovery
end ManySpend2.AspisPublication
