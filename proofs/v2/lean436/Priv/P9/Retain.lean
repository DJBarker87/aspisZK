import Priv.P9.Visible

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false
variable (p : Public) (d : Digest) (b : Payload) (f : Fin 8 → Frames)
local notation "pg" => program p d b f

def treeSlotLabel := prior ∘ wire
theorem atTree (x : AllWords) (j : Site) :
    (pg).input (prior (wire (output j))) x = some (key (x ∘ treeSlotLabel) b j) := by
  simp only [program,prior,Equiv.symm_apply_apply,input]
  exact nodeKey p d b (x ∘ prior) j

theorem atHash (x : AllWords) (j : CallsAt) :
    (pg).input (hashAt j) x = message p f x j := by
  simp only [program,hashAt,Equiv.symm_apply_apply,input]

theorem retain (x : AllWords) (i : Fin internal) (hi : savedSlot i) :
    (pg).input i (rebuild (projectVisible x)) = (pg).input i x ∧
    rebuild (projectVisible x) i = x i := by
  rcases hi with ⟨t,j,rfl⟩|⟨j,rfl⟩
  · refine ⟨?_,treeKeep x _⟩
    obtain ⟨k,rfl⟩ := vertex.surjective j
    have eq (v : Leaf ⊕ Vertex) :
        (rebuild (projectVisible x) ∘ treeSlotLabel) (t,.inr v) =
          (x ∘ treeSlotLabel) (t,.inr v) := treeKeep x (t,v)
    have ew : treeSlot (t,.inr (vertex k)) = prior (wire (output (t,.inr k))) := by cases k <;> rfl
    rw [ew,atTree,atTree]
    cases k <;> simp only [key,pin,eq]
  · refine ⟨?_,keep x _ (.inr (.inr ⟨_,rfl⟩))⟩
    rw [atHash,atHash,message,message]
    simp only [hashKeep]

def saved (z : Visible internal radix) (k : Bytes) : Option Digest :=
  if h : ∃ i, savedSlot i ∧ (pg).input i (rebuild z) = some k
    then some (rebuild z h.choose) else none

theorem publicEntry (x : AllWords) (k : Bytes) (y : Digest)
    (h : saved p d b f (projectVisible x) k = some y) :
    ∃ i, (pg).input i x = some k ∧ x i = y := by
  unfold saved at h
  split at h
  · rename_i hi
    obtain ⟨a,e⟩ := retain p d b f x _ hi.choose_spec.1
    exact ⟨hi.choose,a.symm.trans hi.choose_spec.2,e.symm.trans (Option.some.inj h)⟩
  contradiction

theorem hidden (x : AllWords) (i : Fin internal) (k : Bytes) (h : (pg).input i x = some k)
    (g : saved p d b f (projectVisible x) k = none) : hide (sourceAt f (address.symm i)) := by
  rcases cover f (address.symm i) with e|e
  · exact e
  rw [Equiv.apply_symm_apply] at e
  have a := (retain p d b f x i e).1.trans h
  rw [saved,dif_pos (show ∃ i, savedSlot i ∧ (pg).input i (rebuild (projectVisible x)) = some k
    from ⟨i,e,a⟩)] at g
  contradiction

#print axioms retain
#print axioms publicEntry
#print axioms hidden
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
