import Priv.P6.Forest

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest
open Sound Sound.RO Sound.RO.Exchange
open scoped Classical

theorem separate (x : Label → Digest) (p : Payload) (hx : Function.Injective x) :
    Function.Injective (key x p) := by
  intro i j eq
  have pins := hx ((protects x p i).symm.trans ((congrArg field eq).trans (protects x p j)))
  obtain ⟨t,i⟩ := i
  obtain ⟨u,j⟩ := j
  have e : t = u := congrArg Prod.fst pins
  subst u
  rcases i with i|i|i <;> rcases j with j|j|j <;> simp only [pin,Prod.mk.injEq,
    Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,true_and] at pins ⊢
  · simp only [key,pin,List.append_cancel_left_eq] at eq
    exact address eq
  · exact pins
  · apply Fin.ext
    have h : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val pins
    omega

theorem sizesFor (n : ℕ) :
    Fintype.card (Tree × (Fin n ⊕ Fin n ⊕ Fin (n-1))) = 24 * (n + (n + (n-1))) ∧
    Fintype.card (Tree × (Unit ⊕ Fin n ⊕ Fin (2*n-1))) = 24 * (1 + (n + (2*n-1))) := by
  simp [Tree]

theorem sizes : Fintype.card Site = 150994920 ∧ Fintype.card Label = 150994944 :=
  sizesFor N

/-- Publish a parent hash input exactly when a requested path passes
through that vertex. Publish both child digests at this point. -/
def publish (opened : Tree → Leaf → Prop) (through : Tree → Parent → Prop) (i : Site) :=
  match i.2 with
  | .inl _ => False
  | .inr (.inl j) => opened i.1 j
  | .inr (.inr j) => through i.1 j

def visible (opened : Tree → Leaf → Prop) (through : Tree → Parent → Prop) (d : Label) :=
  match d.2 with
  | .inl _ => False
  | .inr (.inl j) => opened d.1 j
  | .inr (.inr v) => v.val = 0 ∨
      ∃ j, through d.1 j ∧ (v = left j ∨ v = right j)

theorem hidden (opened : Tree → Leaf → Prop) (through : Tree → Parent → Prop)
    (i : Site) (h : ¬publish opened through i) : ¬visible opened through (pin i) := by
  obtain ⟨t,i|i|i⟩ := i
  · exact h
  · exact h
  · change ¬through t i at h
    change ¬((left i).val = 0 ∨ ∃ j, through t j ∧ (left i = left j ∨ left i = right j))
    rintro (e|⟨j,g,e|e⟩)
    · simp [left] at e
    · have a : 2*i.val+1 = 2*j.val+1 := congrArg Fin.val e
      exact h ((Fin.ext (by omega : j.val = i.val)) ▸ g)
    · have a : 2*i.val+1 = 2*j.val+2 := congrArg Fin.val e
      omega

#print axioms separate
#print axioms sizesFor
#print axioms sizes
#print axioms hidden
end V2.ZK.Hybrid.Lazy.Forest
