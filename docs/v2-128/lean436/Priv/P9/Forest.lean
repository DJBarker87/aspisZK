import Priv.P9.Positions

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

variable (p : Public) (d : Digest) (b : Payload)
def read (x : Words) : Call → Option Bytes
  | .inl i => request p d (x ∘ old) (order.symm i)
  | .inr (.inl j) => some (extra p d (x ∘ old) j)
  | .inr (.inr j) => some (key (x ∘ wire) b j)

theorem causalRead (i : Call) (x y : Words) (h : ∀ j, j < clock i → x j = y j) :
    read p d b x i = read p d b y i := by
  rcases i with i|i|i
  · apply causal
    intro j hj
    rw [Equiv.apply_symm_apply] at hj
    exact h _ hj
  · have e : x ∘ old = y ∘ old := funext fun j => h _ (oldFirst j _)
    rw [read,read,e]
  · have a := h _ (earlier i)
    obtain ⟨t,j|j|j⟩ := i
    · simp only [read,key,Function.comp_apply,a]
    · simp only [read,key,Function.comp_apply,a]
    · simp only [read,key,Function.comp_apply,a,h _ (sibling t j)]

def circuit : Program Bytes radix m where
  input i x := read p d b x (clock.symm i)
  causal i x y h := causalRead p d b _ x y (by rw [Equiv.apply_symm_apply]; exact h)

theorem saltKey (x : Words) (t : Tree) (j : Leaf) :
    (circuit p d b).input (wire (t,.inr (.inl j))) x =
      some (octets (x (old (treeIndex t))) ++ le32 j) := by
  change (circuit p d b).input (wire (output (t,.inl j))) x = _
  rw [written]
  simp only [circuit,Equiv.symm_apply_apply]
  rfl

theorem nodeKey (x : Words) (i : Site) :
    (circuit p d b).input (wire (output i)) x = some (key (x ∘ wire) b i) := by
  rw [written]
  simp only [circuit,Equiv.symm_apply_apply,read]

theorem embed (x : Words) : label (x ∘ old) (x ∘ out) = x ∘ wire := by
  funext i
  obtain ⟨t,j|j⟩ := i <;> rfl

theorem distinct (x : Words) (hx : Function.Injective x) :
    Function.Injective (read p d b x) := by
  have inj : Function.Injective (x ∘ old) := hx.comp
    (fun _ _ e => Sum.inl.inj (index.injective e))
  have labels : Function.Injective (label (x ∘ old) (x ∘ out)) := by
    rw [embed]; exact hx.comp marking
  have joint := jointSeparation p d (x ∘ old) (x ∘ out) b inj labels
  have cross (i : Fin 80) (j : Site) := differentDomain p d (x ∘ old) (order.symm i)
    (key (x ∘ wire) b j)
  have other (i : Extra) (j : Site) : extra p d (x ∘ old) i ≠ key (x ∘ wire) b j := by
    intro eq
    have len := forestLength (x ∘ wire) b j
    rw [← eq,extraLength] at len
    contradiction
  rintro (i|i|i) (j|j|j) eq <;> simp only [read,Option.some.injEq] at eq
  · exact congrArg Sum.inl (order.symm.injective (Sum.inl.inj
      (joint (a₁ := .inl (order.symm i)) (a₂ := .inl (order.symm j)) eq)))
  · exact False.elim (apart _ _ _ _ _ eq)
  · exact False.elim (cross i j eq _ _ j rfl)
  · exact False.elim (apart _ _ _ _ _ eq.symm)
  · rw [extraDistinct p d _ inj eq]
  · exact False.elim (other _ _ eq)
  · exact False.elim (cross j i eq.symm _ _ i rfl)
  · exact False.elim (other _ _ eq.symm)
  · rw [separate _ b (hx.comp marking) eq]

#print axioms causalRead
#print axioms saltKey
#print axioms nodeKey
#print axioms distinct
end V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
