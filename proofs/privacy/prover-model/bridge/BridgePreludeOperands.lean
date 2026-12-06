import BridgeFrames

set_option autoImplicit false
noncomputable section
namespace PVSim.ConsumerBridge
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
open PVSim.Prelude
attribute [local instance] Classical.propDecidable

theorem next_operands (x : Public) (H : Hash) (source : Bool) (seed : State) (s : Cursor) :
    ∀ f ∈ (next H source seed s).2.2, PublicOperands x f := by
  unfold next
  split <;> simp [PublicOperands]

theorem sample_operands (x : Public) (H : Hash) (source : Bool) (seed : State) (k : Nat) (s : Cursor) :
    ∀ f ∈ (sample H source seed k s).trace, PublicOperands x f := by
  induction k generalizing s with
  | zero => simp [sample]
  | succ k ih =>
    simp only [sample]
    split
    · exact next_operands x H source seed s
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact next_operands x H source seed s f h
      · exact ih _ f h

theorem stream_operands (x : Public) (H : Hash) (source : Bool) (seed : State) (n : Nat) (s : Cursor) :
    ∀ f ∈ (stream H source seed n s).trace, PublicOperands x f := by
  induction n generalizing s with
  | zero => simp [stream]
  | succ n ih =>
    simp only [stream]
    split
    · exact sample_operands x H source seed 16 s
    · intro f hf
      rcases List.mem_append.mp hf with h | h
      · exact sample_operands x H source seed 16 s f h
      · exact ih _ f h

theorem salt_operands (x : Public) (H : Hash) (c : Context) (s : State) (tag : Fin 256) :
    ∀ f ∈ saltTrace H c s tag, PublicOperands x f := by
  intro f hf
  simp only [saltTrace,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hf
  obtain ⟨i,_,rfl | rfl⟩ := hf <;> trivial

theorem material_operands (x : Public) (H : Hash) (enc : Encoder) (w : Witness) (c : Context)
    (s : Secrets) (store : Store) :
    ∀ f ∈ (material H enc w c s store).trace, PublicOperands x f := by
  rw [material_events]
  intro f hf
  simp only [List.mem_cons,List.mem_append] at hf
  rcases hf with (rfl | hf) | hf
  · trivial
  · exact stream_operands x H false _ _ initial f hf
  · split at hf
    · cases hf
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with ((rfl | rfl | rfl) | hf) | hf
      · trivial
      · trivial
      · trivial
      · exact stream_operands x H true _ _ initial f hf
      · split at hf
        · cases hf
        · rcases List.mem_append.mp hf with hf | hf
          · exact salt_operands x H c s.saltSeed 0x71 f hf
          · exact salt_operands x H c s.saltSeed 0xf1 f hf

/-- Discharges the public-operand restriction for the actual prelude, including
entropy, reservation and sample failures; no conclusion is supplied as input. -/
theorem prelude_operands (st : Statement) (w : Witness) (coins : Coins) (H : Hash)
    (enc : Encoder) (available : Fin 16 → Bool) (store : Store) :
    PreludeOperands st.pub (prelude st w coins H enc available store) := by
  unfold PreludeOperands
  rw [prelude_events]
  cases hs : getSecrets coins available with
  | error why => simp
  | ok s =>
    simp only
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl <;> simp [PublicOperands]
    · cases hr : reserve (answer H (.statement st.pub.pubBytes)) s.nonce store with
      | none => simp [hr] at hf
      | some ns => exact material_operands st.pub H enc w _ s ns f (by simpa [hr] using hf)

#print axioms next_operands
#print axioms sample_operands
#print axioms stream_operands
#print axioms salt_operands
#print axioms material_operands
#print axioms prelude_operands
end PVSim.ConsumerBridge
end
