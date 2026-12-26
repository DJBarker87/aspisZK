import Priv.P7.Seeds
import Priv.P6.Words

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest
open PMF Sound.RO PrivateDraws
open scoped Classical

abbrev Blocks (n : ℕ) := Fin n × Fin 2
abbrev Expanders := Blocks 21345 ⊕ Blocks 8250 ⊕ Blocks 3072
abbrev Derivations := Fin 3 ⊕ Fin 61
abbrev NonTree := Fin 8 × (Expanders ⊕ Fin 245 ⊕ Derivations)
abbrev All := Site ⊕ NonTree

def seedSite (i : Tree) : NonTree := (i.1,.inr (.inr (.inl i.2)))

theorem seedSiteInj : Function.Injective seedSite := by
  intro i j h
  simp only [seedSite,Prod.mk.injEq,Sum.inr.injEq,Sum.inl.injEq] at h
  exact Prod.ext h.1 h.2

theorem countOther :
    Fintype.card NonTree = 525144 ∧ Fintype.card All = 151520064 ∧
    Fintype.card All < 2^28 := by
  have eq : Fintype.card NonTree = 525144 := by
    simp only [NonTree,Expanders,Blocks,Derivations,Fintype.card_prod,Fintype.card_sum,
      Fintype.card_fin]
  rw [show Fintype.card All = Fintype.card Site + Fintype.card NonTree from Fintype.card_sum,
    sizes.1,eq]
  decide

def reshape (n : ℕ) : (Blocks n → Digest) ≃ (Fin n → Pair) := Equiv.curry _ _ _

def tapes : (Expanders → Digest) ≃
    (Fin 21345 → Pair) × (Fin 8250 → Pair) × (Fin 3072 → Pair) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (Equiv.prodCongr (reshape _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (reshape _) (reshape _))))

/-- Independence of all three expander tapes in a fresh attempt,
before any branches on exhaustion of a draw. -/
theorem tapesLaw {W : Type}
    (k : (Fin 21345 → Pair) → (Fin 8250 → Pair) → (Fin 3072 → Pair) → PMF W) :
    (uniformOfFintype (Expanders → Digest)).bind (fun h =>
      k (tapes h).1 (tapes h).2.1 (tapes h).2.2) =
    (uniformOfFintype (Fin 21345 → Pair)).bind fun x =>
    (uniformOfFintype (Fin 8250 → Pair)).bind fun y =>
    (uniformOfFintype (Fin 3072 → Pair)).bind fun z => k x y z := by
  rw [split tapes]
  apply congrArg (PMF.bind _)
  funext x
  rw [split (Equiv.refl ((Fin 8250 → Pair) × (Fin 3072 → Pair)))]
  simp only [Equiv.refl_symm,Equiv.refl_apply,Equiv.apply_symm_apply]

#print axioms seedSiteInj
#print axioms countOther
#print axioms tapesLaw
end V2.ZK.Hybrid.Lazy.Forest
