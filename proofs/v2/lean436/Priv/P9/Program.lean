import Priv.P9.Transcript

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false
variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)

def input (x : AllWords) : Input → Option Bytes
  | .inl i => (circuit p d b).input i (x ∘ prior)
  | .inr (.inl i) => some (seedKey p d x i)
  | .inr (.inr (.inl i)) => some (blockKey x i)
  | .inr (.inr (.inr (.inl i))) => message p f x i
  | .inr (.inr (.inr (.inr _))) => none

theorem causal (i : Input) (x y : AllWords) (h : ∀ j, j < address i → x j = y j) :
    input p d b f x i = input p d b f y i := by
  rcases i with i|i|i|i|i
  · exact (circuit p d b).causal _ _ _ (fun j lt => h _ lt)
  · rw [input,input,causalSeed p d x y i h]
  · rw [input,input,blockKey,blockKey,h _ (sourceFirst i)]
  · simp only [input,message,h _ (before (f i.1).stops i)]
  · rfl

def program : Program Bytes radix internal where
  input i x := input p d b f x (address.symm i)
  causal i x y h := causal p d b f _ x y (by rw [Equiv.apply_symm_apply]; exact h)

def fieldAt (k : Bytes) : Input → Digest
  | .inl i => project k (clock.symm i)
  | .inr (.inl i) => digest k (seedDomain i.2).length
  | .inr (.inr (.inl i)) => digest k (blockPrefix i.2).length
  | .inr (.inr (.inr (.inl i))) => digest k (offset (operation (f i.1).stops i.2.val))
  | .inr (.inr (.inr (.inr _))) => 0

def sourceAt : Input → Fin internal
  | .inl i => prior (guardAt (clock.symm i))
  | .inr (.inl i) => seedSource i
  | .inr (.inr (.inl i)) => blockSource i
  | .inr (.inr (.inr (.inl i))) => fromSlot (f i.1).stops i
  | .inr (.inr (.inr (.inr _))) => prior (old 0)

theorem pinAt (x : AllWords) (i : Fin internal) (k : Bytes)
    (h : (program p d b f).input i x = some k) :
    fieldAt f k (address.symm i) = x (sourceAt f (address.symm i)) := by
  change input _ _ _ _ _ (address.symm i) = _ at h
  cases e : address.symm i with
  | inl j =>
    rw [e] at h
    exact (recovered p d b (x ∘ prior) (clock.symm j) k h).symm
  | inr j =>
    rw [e] at h
    rcases j with j|j|j|j
    · obtain rfl := Option.some.inj h
      exact seedPin p d x j
    · obtain rfl := Option.some.inj h
      exact blockPin x j
    · exact recoverOp p (f j.1) (x (fromSlot (f j.1).stops j))
        (operation (f j.1).stops j.2.val) k h
    · contradiction

#print axioms causal
#print axioms program
#print axioms pinAt
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
