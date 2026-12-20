import Priv.P9.Cache

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open Sound.RO Sound.RO.Exchange
open scoped Classical
set_option autoImplicit false

/-- For the fixed-input oracle comparison we can retain every transcript,
leaf and parent. The private derivations of their salts remain hidden. -/
def exposed (i : Fin internal) : Prop :=
  (∃ j, treeSlot j = i) ∨ (∃ j, blockAt j = i) ∨ (∃ j, hashAt j = i)
def hide (i : Fin internal) := decide (¬exposed i)
def savedSlot (i : Fin internal) : Prop :=
  (∃ t j, treeSlot (t,.inr j) = i) ∨ (∃ j, hashAt j = i)

theorem oldHidden (i : Fin 80) : hide (prior (old i)) := by
  simp only [hide,decide_eq_true_eq,exposed,treeSlot,prior,out,blockAt,hashAt,old,
    Equiv.apply_eq_iff_eq,Sum.inl.injEq,reduceCtorEq]
  simp

theorem tagHidden (i : Extra) : hide (tagAt i) := by
  simp only [hide,decide_eq_true_eq,exposed,treeSlot,prior,out,blockAt,hashAt,tagAt,
    Equiv.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  simp

theorem seedHidden (i : Seeds) : hide (seedAt i) := by
  simp only [hide,decide_eq_true_eq,exposed,treeSlot,prior,out,blockAt,hashAt,seedAt,
    Equiv.apply_eq_iff_eq,Sum.inr.injEq,reduceCtorEq]
  simp

variable (f : Fin 8 → Frames)
theorem cover (i : Input) : hide (sourceAt f i) ∨ savedSlot (address i) := by
  rcases i with i|i|i|i|i
  · obtain ⟨c,rfl⟩ := clock.surjective i
    rw [sourceAt,Equiv.symm_apply_apply]
    rcases c with c|c|⟨t,j|j|j⟩
    · exact .inl (oldHidden _)
    · exact .inl (oldHidden _)
    · exact .inl (oldHidden _)
    · exact .inr (.inl ⟨t,base j,rfl⟩)
    · exact .inr (.inl ⟨t,⟨j.val,by unfold Sound.N at *; omega⟩,rfl⟩)
  · left; rw [sourceAt,seedSource]; split
    · exact oldHidden _
    · exact tagHidden _
  · left; obtain ⟨t,j|j|j⟩ := i
    · exact seedHidden _
    · exact tagHidden _
    · exact seedHidden _
  · exact .inr (.inr ⟨i,rfl⟩)
  · exact .inl (oldHidden _)

def projectVisible (x : AllWords) : Visible internal radix := fun i =>
  if hide i then none else some (x i)
def rebuild (z : Visible internal radix) : AllWords := fun i => (z i).getD 0

variable (x : AllWords)
theorem keep (i : Fin internal) (hi : exposed i) : rebuild (projectVisible x) i = x i := by
  simp [rebuild,projectVisible,hide,hi]

theorem hashKeep (i : CallsAt) : rebuild (projectVisible x) (fromSlot (f i.1).stops i) =
    x (fromSlot (f i.1).stops i) := by
  apply keep
  unfold fromSlot
  split
  · exact .inl ⟨_,rfl⟩
  · exact .inr (.inr ⟨_,rfl⟩)

theorem treeKeep (i : Outputs) :
    rebuild (projectVisible x) (treeSlot i) = x (treeSlot i) :=
  keep x _ (.inl ⟨i,rfl⟩)

#print axioms cover
#print axioms hashKeep
#print axioms treeKeep
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
