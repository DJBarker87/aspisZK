import AspisPublicationRecord
import HonestCallInterface
import ComposeWidths35P

noncomputable section
open Classical
namespace ManySpend.PublicSampler
open PTOP.ComposeReplayX PTOP.ComposeWidths35P PTOP.ComposeChallenge40P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Fixed PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
attribute [local instance] Classical.propDecidable Classical.decEq

/-- The already-selected binding frame injectively carries its nonce. No
literal domain/offset is introduced; only named byte constructors are used. -/
theorem binding_nonce (b d n b' d' n' : State)
    (eq : (ExtraFrame.attemptBinding b d n).address =
      (ExtraFrame.attemptBinding b' d' n').address) : n = n' := by
  simp only [ExtraFrame.address,List.append_assoc,List.append_cancel_left_eq] at eq
  have tail := ((state_split35 b b' _ _).mp eq).2
  simp only [contextBytes,List.append_assoc,List.append_cancel_left_eq] at tail
  have nonce := ((state_split35 d d' _ _).mp tail).2
  exact ((state_split35 n n' _ _).mp nonce).1

/-- Total mathematical decoder. The proof below supplies its image condition
on every actual binding frame, including arbitrary other frame operands. -/
def bindingNonce (q : Bytes) : State :=
  if h : ∃ z : State × State × State,
      (ExtraFrame.attemptBinding z.1 z.2.1 z.2.2).address = q then
    (Classical.choose h).2.2
  else zero

theorem bindingNonce_address (b d n : State) :
    bindingNonce (ExtraFrame.attemptBinding b d n).address = n := by
  have h : ∃ z : State × State × State,
      (ExtraFrame.attemptBinding z.1 z.2.1 z.2.2).address =
        (ExtraFrame.attemptBinding b d n).address := ⟨(b,d,n),rfl⟩
  rw [bindingNonce,dif_pos h]
  exact binding_nonce _ _ _ b d n (Classical.choose_spec h)

end ManySpend.PublicSampler
end
#print axioms ManySpend.PublicSampler.binding_nonce
#print axioms ManySpend.PublicSampler.bindingNonce_address
