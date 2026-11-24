import AspisRRKS63Cut

/-! The reverse of a nodeC authentication trace follows child digests. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS65
open FS FS2 FS2.Duplex AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisR1 AspisR1.BinMerkle32Path
open AspisRR.RoundKS63

theorem linked_append_child (H : Bytes → State) (xs : List Bytes) (parent child : Bytes)
    (h : linked H (xs ++ [parent]))
    (step : ∃ (l r : State) (j : Fin 2), parent = AspisRR.RoundKS9.nodeC 255 l r ∧
      H child = if j = 0 then l else r) :
    linked H (xs ++ [parent, child]) := by
  induction xs with
  | nil => simpa [linked] using step
  | cons a xs ih =>
    cases xs with
    | nil => simpa [linked] using And.intro h step
    | cons b rest =>
      simp only [List.cons_append, linked] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem reverse_path_linked (H : Bytes → State) :
    ∀ {slots : List (Fin 2)} (path : Path slots) (leaf : Bytes),
      linked H ((leaf :: AspisRR.RoundKS23.trace path (H leaf) H).reverse) := by
  intro slots path
  induction path with
  | nil => intro leaf; simp [AspisRR.RoundKS23.trace, linked]
  | @cons slot slots sibling path ih =>
    intro leaf
    let parent := AspisRR.RoundKS23.node (fillChild slot sibling (H leaf))
    have hl := ih parent
    have hs : ∃ (l r : State) (j : Fin 2), parent = AspisRR.RoundKS9.nodeC 255 l r ∧
        H leaf = if j = 0 then l else r := by
      refine ⟨(fillChild slot sibling (H leaf)) 0, (fillChild slot sibling (H leaf)) 1, slot, rfl, ?_⟩
      fin_cases slot <;> simp [fillChild]
    have hp := linked_append_child H ((AspisRR.RoundKS23.trace path (H parent) H).reverse) parent leaf (by simpa using hl) hs
    simpa [AspisRR.RoundKS23.trace, parent, List.reverse_cons, List.append_assoc] using hp

#print axioms linked_append_child
#print axioms reverse_path_linked
end AspisRR.RoundKS65
end
