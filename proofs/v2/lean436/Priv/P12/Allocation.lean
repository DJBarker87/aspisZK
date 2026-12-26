import Priv.P12.Replay

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online
open PMF Sound.RO Hybrid Hybrid.Lazy Forest Deferred
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096

variable {V : Type} (e : Fin orderF ≃ Sound.F)

abbrev Slots := Fin (8*widthAttempt)
def reserve (j : Slots) := slot (order.symm j)
theorem injective : Function.Injective reserve := distinct.comp order.symm.injective

def coinsAt (x : AllWords) := privateCoins (x ∘ treeSlot) (material e (alloc x).1.1)

theorem apart (x y : AllWords) (same : ∀ j, j ∉ Set.range reserve → x j = y j) :
    coinsAt e x = coinsAt e y := by
  have eq (i) (hi : ¬ savedSlot i) : x i = y i := by
    apply same
    rintro ⟨j,rfl⟩
    exact hi ((exactSlots _).mpr ⟨_,rfl⟩)
  have row (i : Fin 8) : ((alloc x).1.1 i).1 = ((alloc y).1.1 i).1 := by
    funext j
    rw [Forest.Derivation.Extended.Schedule.rows,Forest.Derivation.Extended.Schedule.rows]
    apply eq
    simp only [savedSlot,treeSlot,Forest.Derivation.Extended.old,Forest.Derivation.Extended.out,
      prior,hashAt,Equiv.apply_eq_iff_eq,reduceCtorEq,Sum.inl.injEq]
    simp
  have block (i : Fin 8) : ((alloc x).1.1 i).2.1 = ((alloc y).1.1 i).2.1 := by
    funext j
    rw [Forest.Derivation.Extended.Schedule.blocks,Forest.Derivation.Extended.Schedule.blocks]
    apply eq
    simp [savedSlot,treeSlot,prior,blockAt,hashAt]
  have salt (u : Tree) (j : Leaf) : x (treeSlot (u,.inl j)) = y (treeSlot (u,.inl j)) := by
    apply eq
    simp [savedSlot,treeSlot,prior,Forest.Derivation.Extended.out,hashAt]
  simp only [coinsAt,privateCoins,Function.comp_apply,material,supply,row,block,salt]

theorem separate {I K Z : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (s : I → K) (inj : Function.Injective s) (g₀ : (K → Digest) → Z)
    (hk : ∀ x y, (∀ j, j ∉ Set.range s → x j = y j) → g₀ x = g₀ y)
    (f : Z → (I → Digest) → PMF V) :
    ((uniformOfFintype (K → Digest)).bind fun x =>
      (uniformOfFintype (I → Digest)).bind (f (g₀ x))) =
      (uniformOfFintype (K → Digest)).bind fun x => f (g₀ x) (x ∘ s) := by
  let E := partition s inj
  let g := fun t => g₀ (E.symm (0,t))
  have eq (u t) : g₀ (E.symm (u,t)) = g t := by
    apply hk
    intro j hj
    have a := congrArg Prod.snd (E.apply_symm_apply (u,t))
    have b := congrArg Prod.snd (E.apply_symm_apply (0,t))
    have z : (E.symm (u,t)) _ = (E.symm (0,t)) _ := congrFun (a.trans b.symm) (⟨j,hj⟩ : rest s)
    exact z
  have key (u t) : E.symm (u,t) ∘ s = u := congrArg Prod.fst (E.apply_symm_apply (u,t))
  rw [split E,split E (fun x => f (g₀ x) (x ∘ s))]
  simp only [eq,key,bind_const]
  rw [bind_comm]

theorem allocate (p : Forest.Derivation.Public) (d : Digest)
    (f : Coins → (Slots → Digest) → PMF V) :
    ((uniformOfFintype AllWords).bind fun x =>
      (uniformOfFintype (Slots → Digest)).bind (f ((draw e p d).emit x))) =
      (uniformOfFintype AllWords).bind fun x => f (coinsAt e x) (x ∘ reserve) := by
  change ((uniformOfFintype AllWords).bind fun x =>
    (uniformOfFintype (Slots → Digest)).bind (f (coinsAt e x))) = _
  exact separate reserve injective (coinsAt e) (apart e) f

#print axioms injective
#print axioms apart
#print axioms allocate
end V2.ZK.Campaign.Seeded.Online
