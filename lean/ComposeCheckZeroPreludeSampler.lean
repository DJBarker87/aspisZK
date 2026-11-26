import ComposeCheckZeroCore

noncomputable section
open Classical
namespace PTOP.ComposeCheckZero
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PTOP.ComposeArithmetic15P
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Symbolic zero-block sampler lemma: no concrete long stream is reduced. -/
theorem zero_next (H : Hash) (source : Bool) (seed : State) (c : Cursor)
    (blocks : ∀ k, H (ExtraFrame.expand source seed k).address = zero)
    (hc : c.block = zero) (hw : c.word ≤ 8) :
    (next H source seed c).1 = 0 ∧
    (next H source seed c).2.1.block = zero ∧
    (next H source seed c).2.1.word ≤ 8 := by
  by_cases he : c.word = 8
  · simp only [next,he,ite_true,answer,blocks]
    constructor
    · simp [candidate,littleWord,byteAt,zero]
    · simp
  · simp only [next,he,ite_false]
    constructor
    · simp [candidate,littleWord,byteAt,hc,zero]
    · exact ⟨hc,by omega⟩

theorem zero_sample (H : Hash) (source : Bool) (seed : State) (c : Cursor)
    (blocks : ∀ k, H (ExtraFrame.expand source seed k).address = zero)
    (hc : c.block = zero) (hw : c.word ≤ 8) :
    (sample H source seed 16 c).value = some 0 ∧
    (sample H source seed 16 c).cursor.block = zero ∧
    (sample H source seed 16 c).cursor.word ≤ 8 := by
  obtain ⟨hv,hb,hn⟩ := zero_next H source seed c blocks hc hw
  have ha : (next H source seed c).1 < modulus := by rw [hv]; decide
  rw [first_accept15 H source seed c 15 ha]
  exact ⟨congrArg some hv,hb,hn⟩

theorem zero_stream (H : Hash) (source : Bool) (seed : State)
    (blocks : ∀ k, H (ExtraFrame.expand source seed k).address = zero) :
    ∀ (n : Nat) (c : Cursor), c.block = zero → c.word ≤ 8 →
      (stream H source seed n c).value = some (List.replicate n 0) := by
  intro n
  induction n with
  | zero => intro c hc hw; rfl
  | succ n ih =>
    intro c hc hw
    obtain ⟨hv,hb,hn⟩ := zero_sample H source seed c blocks hc hw
    simp only [stream,hv,ih _ hb hn,Option.map_some,List.replicate_succ]

theorem initial_zero_stream (H : Hash) (source : Bool) (seed : State)
    (blocks : ∀ k, H (ExtraFrame.expand source seed k).address = zero) (n : Nat) :
    (stream H source seed n initial).value = some (List.replicate n 0) :=
  zero_stream H source seed blocks n initial rfl (by decide)

/-- Any successful entropy input and fresh reservation reach a Ready under
zero expansion blocks; all seeds, salts, encoders and other answers are arbitrary. -/
theorem prelude_accepts_zero_streams (H : Hash) (st : Statement) (w : Witness)
    (coins : Coins) (enc : Encoder) (available : Fin 16 → Bool) (store : Store)
    (sec : Secrets) (hsec : getSecrets coins available = .ok sec)
    (fresh_added : ∀ old ∈ store, old.2 ≠ sec.nonce)
    (blocks : ∀ source seed k, H (ExtraFrame.expand source seed k).address = zero) :
    ∃ ready, (prelude st w coins H enc available store).outcome = .Accepted ready := by
  have hr : ∃ ns, reserve (H (ExtraFrame.statement st.pub.pubBytes).address) sec.nonce store = some ns := by
    refine ⟨store ++ [(H (ExtraFrame.statement st.pub.pubBytes).address,sec.nonce)],?_⟩
    unfold reserve
    rw [if_neg]
    rintro ⟨old,hold,he⟩
    exact fresh_added old hold he
  obtain ⟨ns,hns⟩ := hr
  unfold prelude
  simp only [hsec,answer,hns]
  unfold material
  simp only [initial_zero_stream H false _ (blocks false _) 21375,
    initial_zero_stream H true _ (blocks true _) 4096]
  exact ⟨_,rfl⟩

#print axioms zero_next
#print axioms zero_sample
#print axioms zero_stream
#print axioms initial_zero_stream
#print axioms prelude_accepts_zero_streams
end PTOP.ComposeCheckZero
end
