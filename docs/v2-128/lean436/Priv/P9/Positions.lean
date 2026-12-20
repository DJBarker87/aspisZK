import Priv.P9.Tagged

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open Sound Sound.RO Sound.RO.Exchange
open scoped Classical

def vertex : (Leaf ⊕ Parent) ≃ Vertex :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

def target : Site ≃ Outputs :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) vertex)

def addressOrder : (Leaf ⊕ Vertex) ≃ Fin (N + (2*N-1)) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

def m := 80 + (16 + 24*(N+(2*N-1)))
abbrev Words := Labels m radix
abbrev Call := Fin 80 ⊕ Extra ⊕ Site
def index : (Fin 80 ⊕ Extra ⊕ Outputs) ≃ Fin m :=
  (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sumCongr finProdFinEquiv
      ((Equiv.prodCongr finProdFinEquiv addressOrder).trans finProdFinEquiv)).trans
        finSumFinEquiv)).trans finSumFinEquiv

def clock : Call ≃ Fin m :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) target)).trans index

def old (j : Fin 80) := index (.inl j)
def out (i : Outputs) := index (.inr (.inr i))
def wire (i : Label) : Fin m :=
  match i.2 with
  | .inl _ => old (treeIndex i.1)
  | .inr j => out (i.1,j)

theorem marking : Function.Injective wire := by
  rintro ⟨t,⟨⟩|u⟩ ⟨s,⟨⟩|v⟩ eq
  all_goals
    simp only [wire,old,out,Equiv.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq,
      Prod.mk.injEq,reduceCtorEq] at eq
  · rw [treeIndexInj eq]
  · rw [eq.1,eq.2]

theorem oldFirst (j : Fin 80) (u : Extra ⊕ Site) : old j < clock (.inr u) := by
  change j.val < 80 + _
  omega

theorem earlier (i : Site) : wire (pin i) < clock (.inr (.inr i)) := by
  obtain ⟨t,j|j|j⟩ := i
  · exact oldFirst _ _
  · change 80 + (16 + (j.val + (N+(2*N-1)) * (finProdFinEquiv t).val)) < 80 + (16 + (N + _ + (N+(2*N-1)) * (finProdFinEquiv t).val))
    omega
  · change 80 + (16 + (N + ((2*N-1)-((2*j.val+1)+1)) + (N+(2*N-1)) * (finProdFinEquiv t).val)) <
      80 + (16 + (N + ((2*N-1)-(j.val+1)) + (N+(2*N-1)) * (finProdFinEquiv t).val))
    unfold N at *
    omega

theorem sibling (t : Tree) (j : Parent) :
    wire (t,.inr (.inr (right j))) < clock (.inr (.inr (t,.inr (.inr j)))) := by
  change 80 + (16 + (N + ((2*N-1)-((2*j.val+2)+1)) + (N+(2*N-1)) * (finProdFinEquiv t).val)) <
    80 + (16 + (N + ((2*N-1)-(j.val+1)) + (N+(2*N-1)) * (finProdFinEquiv t).val))
  unfold N at *
  omega

theorem written (i : Site) : wire (output i) = clock (.inr (.inr i)) := by
  obtain ⟨t,j|j|j⟩ := i <;> rfl

#print axioms marking
#print axioms earlier
#print axioms sibling
#print axioms written
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
