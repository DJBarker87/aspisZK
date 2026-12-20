import Priv.P10.Groups
import Priv.P9.Joint

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest Sound.IOP Sound.RO Sound.RO.Exchange
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
variable {Z : Type}

namespace Observer
variable (e : Fin orderF ≃ F) (node : Sound.Line₁ → M)
  (air : Relation M F) (c : Computation (Trial.model e node) air) (v : ValidTrace air)
  (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
  (error : List Reason → Bool → Z) (failure : List Reason → Z)
local notation "obs" => observe e node air c v encode error failure

def sanitise {n : ℕ} (t : Fin n → Sample) : Fin n → Sample :=
  fun i => (fun _ => 1,(t i).2)

attribute [local irreducible] Trial.model Honest.guard Forest.tapes
theorem unchanged (n : ℕ) (t : Fin n → Sample) (rs : List Reason)
    (h : ∀ i j, (t i).1 j ≠ 0) :
    obs n t rs = obs n (sanitise t) rs := by
  induction n generalizing rs with
  | zero => rfl
  | succ n ih =>
    have one : (1 : Digest) ≠ 0 := by decide
    rw [observe,observe]
    simp only [sanitise,h,one,if_false]
    have tail (s : List Reason) :
        obs n (Fin.tail t) s = obs n (Fin.tail (sanitise t)) s :=
      ih _ _ (fun i j => h i.succ j)
    simp only [tail]

#print axioms unchanged
end Observer

namespace Forest.Derivation.Extended.Schedule
open Observer
variable (w y : AllWords)

theorem exposedOnly (h : ∀ i, exposed i → w i = y i) :
    sanitise (alloc w).1.1 = sanitise (alloc y).1.1 ∧ w ∘ treeSlot = y ∘ treeSlot := by
  have t : w ∘ treeSlot = y ∘ treeSlot := funext fun j => h _ (.inl ⟨j,rfl⟩)
  refine ⟨?_,t⟩
  funext i
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · exact funext fun j => h (blockAt (i,j)) (.inr (.inl ⟨_,rfl⟩))
  · let u := fun (x : AllWords) (a : Challenge) => x (hashAt (i,number a))
    have eq : u w = u y := funext fun a => h _ (.inr (.inr ⟨_,rfl⟩))
    exact congrArg (fun z => (parts z).1) eq

variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)
  (obs : Bundle → Z) (view : ForestTape → Z → Z)

def batch (gate : ∀ t : Bundle, (∀ i j, (t i).1 j ≠ 0) → obs t = obs (sanitise t)) :
    Secret.Batch Bytes Z radix internal Group where
  toProgram := privatePart p d b f
  pin := position
  field g k := readField k g
  covers := protectedKey p d b f
  separate := separated p d b f
  emit x := view (x ∘ treeSlot) (obs (alloc x).1.1)
  blind x := view (x ∘ treeSlot) (obs (sanitise (alloc x).1.1))
  hidden g x y h := by
    have vis (i : Fin internal) (hi : exposed i) : x i = y i := by
      apply h i
      rintro rfl
      have hn := concealed g
      simp only [hide,decide_eq_true_eq] at hn
      exact hn hi
    obtain ⟨a,c⟩ := exposedOnly x y vis
    rw [a,c]
  check := checkWord
  same x hx := by
    rw [gate _ (fun i j => hx (.inl (order (i,j))))]

#print axioms exposedOnly
#print axioms batch
end Forest.Derivation.Extended.Schedule
end V2.ZK.Hybrid.Lazy
