import P4.Draw

open Finset
open scoped Classical
noncomputable section
namespace V2.Sound.RO

variable {I : Type}

/-- Stop adding indices at 21. Processing the rest of the reserved tape
does not expose any additional leaves. -/
def collect : (n : ℕ) → (Fin n → I) → Finset I → Finset I
  | 0, _, s => s
  | n+1, x, s => if s.card = 21 then s else collect n (Fin.tail x) (insert (x 0) s)

theorem equivariant (e : Equiv.Perm I) (n : ℕ) (x : Fin n → I) (s : Finset I) :
    collect n (e ∘ x) (s.map e.toEmbedding) = (collect n x s).map e.toEmbedding := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [collect,collect,card_map]
    split
    · rfl
    · rw [← ih, map_insert]
      rfl

variable [Fintype I]

theorem move (s t : Finset I) (h : s.card = t.card) :
    ∃ e : Equiv.Perm I, s.map e.toEmbedding = t := by
  let e : {x // x ∈ s} ≃ {x // x ∈ t} := Fintype.equivOfCardEq (by simpa using h)
  let f : {x // x ∉ s} ≃ {x // x ∉ t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_coe,
      Fintype.card_coe,h])
  refine ⟨Equiv.subtypeCongr e f, eq_of_subset_of_card_le ?_ (by rw [card_map,h])⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have he : Equiv.subtypeCongr e f x = (e ⟨x,hx⟩).val := by
    simp [Equiv.subtypeCongr,hx]
  exact he.symm ▸ (e ⟨x,hx⟩).property

abbrev Picked (J : Type) [Fintype J] := ↥((univ : Finset J).powersetCard 21)

def asSet (s : Finset I) (h : s.card = 21) : (Picked I) :=
  ⟨s,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩

def chooseSet (x : Fin 64 → I) : Option (Picked I) :=
  let s := collect 64 x ∅
  if h : s.card = 21 then some (asSet s h) else none

attribute [local irreducible] collect

theorem scan_event (x : Fin 64 → I) (s : (Picked I)) :
    chooseSet x = some s ↔ collect 64 x ∅ = s.val := by
  unfold chooseSet
  dsimp only
  split
  · rw [Option.some.injEq,Subtype.ext_iff]; rfl
  · rename_i h
    exact iff_of_false (by simp) (fun he => h (by rw [he]; exact (mem_powersetCard.mp s.property).2))

attribute [-instance] Fintype.decidablePiFintype in
theorem scan_density [Nonempty I] [Nonempty (Picked I)] : Density (chooseSet (I := I)) 1 := by
  intro s
  let set := fun t : (Picked I) => event fun x => collect 64 x ∅ = t.val
  have equal (t : (Picked I)) : (set s).card = (set t).card := by
    obtain ⟨e,he⟩ := move s.val t.val ((mem_powersetCard.mp s.property).2.trans
      (mem_powersetCard.mp t.property).2.symm)
    let b := Equiv.arrowCongr (Equiv.refl (Fin 64)) e
    apply card_equiv b
    intro x
    simp only [set,occurs]
    change collect 64 x ∅ = s.val ↔ collect 64 (e ∘ x) ∅ = t.val
    have f := equivariant e 64 x ∅
    rw [map_empty] at f
    rw [f,← he]
    exact (map_injective e.toEmbedding).eq_iff.symm
  have count : Fintype.card (Picked I) * (set s).card ≤ Fintype.card (Fin 64 → I) := by
    have dis : (↑(univ : Finset (Picked I)) : Set (Picked I)).PairwiseDisjoint set := by
      intro u _ v _ ne
      exact disjoint_left.mpr fun x h g => ne (Subtype.ext
        (by simp only [set,occurs] at h g; exact h.symm.trans g))
    have le := card_le_univ (univ.biUnion set)
    rw [card_biUnion dis] at le
    simpa only [← equal,sum_const,card_univ,smul_eq_mul] using le
  have eq : (event fun x => chooseSet x = some s) = set s := by
    ext x
    simp only [set,occurs,scan_event]
  rw [eq,prob,div_le_div_iff₀ (by positivity) (by positivity), one_mul,mul_comm]
  exact_mod_cast count

#print axioms equivariant
#print axioms move
#print axioms scan_event
#print axioms scan_density
end V2.Sound.RO
