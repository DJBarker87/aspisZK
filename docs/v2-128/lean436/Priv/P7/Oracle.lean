import Priv.P6.TreeSites

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K]

def rest (f : I → K) := {k : K // k ∉ Set.range f}

instance (f : I → K) : Fintype (rest f) := by unfold rest; infer_instance

def partition (f : I → K) (hf : Function.Injective f) :
    (K → Digest) ≃ (I → Digest) × (rest f → Digest) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ Set.range f) (fun _ => Digest)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective f hf).symm (Equiv.refl _))
      (Equiv.refl _))

theorem coordinates (f : I → K) (hf : Function.Injective f) (k : (I → Digest) → PMF X) :
    (uniformOfFintype (K → Digest)).bind (fun h => k (h ∘ f)) =
    (uniformOfFintype (I → Digest)).bind k := by
  let e := partition f hf
  rw [split e]
  apply congrArg (PMF.bind _)
  funext x
  have eq (r : rest f → Digest) : e.symm (x,r) ∘ f = x :=
    congrArg Prod.fst (e.apply_symm_apply (x,r))
  simp only [eq,PMF.bind_const]

/-- The second set of inputs depends on all answers from the first set.
Both sets are read from a single random function. -/
theorem adaptive (f : I → K) (g : (I → Digest) → J → K)
    (hf : Function.Injective f) (hg : ∀ x, Function.Injective (g x))
    (fresh : ∀ x j, g x j ∉ Set.range f) (k : (I → Digest) → (J → Digest) → PMF X) :
    (uniformOfFintype (K → Digest)).bind (fun h => k (h ∘ f) (h ∘ g (h ∘ f))) =
    (uniformOfFintype (I → Digest)).bind (fun x =>
      (uniformOfFintype (J → Digest)).bind (k x)) := by
  let e := partition f hf
  rw [split e]
  apply congrArg (PMF.bind _)
  funext x
  let a := fun j => (⟨g x j,fresh x j⟩ : rest f)
  have inj : Function.Injective a := fun _ _ eq => hg x (congrArg Subtype.val eq)
  rw [← coordinates a inj]
  apply congrArg (PMF.bind _)
  funext r
  have h := e.apply_symm_apply (x,r)
  have eq : e.symm (x,r) ∘ f = x := congrArg Prod.fst h
  rw [eq]
  apply congrArg (k x)
  exact funext fun j => congrFun (congrArg Prod.snd h) (a j)

#print axioms coordinates
#print axioms adaptive
end V2.ZK.Hybrid.Lazy.Forest
