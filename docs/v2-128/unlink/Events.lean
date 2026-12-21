import fgred.Game

noncomputable section
namespace V2Model.FG.Unlink
open Capacity Finset
open scoped Classical
set_option autoImplicit false
variable {A I K D V B P : Type}
variable (G : Game A I K D V B P)
variable [Fintype A] [Fintype I] [Fintype K] [Fintype D] [Fintype V] [Fintype B]

/-- Restrict the FGRED completion count to any event of the adaptive dialogue. -/
def selected (E : V → P → Prop) :=
  (transcripts G).filter fun t => E t.1 t.2

def idealSet (E : V → P → Prop) :=
  univ.filter fun z : V × Equiv.Perm A => E z.1 (G.play z.1 z.2)

def observed (E : V → P → Prop) :=
  univ.filter fun z : Equiv.Perm A × B =>
    ∃ v h, G.keys h = z.2 ∧ real G z.1 v h ∧ E v (G.play v z.1)

variable (E : V → P → Prop)
omit [Fintype I] [Fintype K] [Fintype D] [Fintype B] in
theorem partitionEvent :
    ∑ t ∈ selected G E, (fibre (G.log t.2)).card = (idealSet G E).card := by
  let f (z : V × Equiv.Perm A) := (z.1,G.play z.1 z.2)
  symm
  rw [← card_sigma]
  apply card_bij (fun z _ => ⟨f z,z.2⟩)
  · intro z hz
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_image.mpr ⟨z,mem_univ _,rfl⟩,
      (mem_filter.mp hz).2⟩,mem_filter.mpr ⟨mem_univ _,G.recorded _ _⟩⟩
  · intro a _ b _ eq
    exact Prod.ext (congrArg (fun z => z.1.1) eq) (congrArg (fun z => z.2) eq)
  · rintro ⟨⟨v,p⟩,π⟩ hm
    obtain ⟨ht,hp⟩ := mem_sigma.mp hm
    have e : G.play v π = p := replay G (mem_filter.mp ht).1 hp
    subst p
    exact ⟨(v,π),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,rfl⟩

def extensions := (selected G E).sigma fun t =>
  (candidates G t).sigma (extend G t)

theorem injectEvent : (extensions G E).card ≤ (observed G E).card := by
  have read {t : V × P} {h : K → D} {π : Equiv.Perm A} (m : ⟨t,⟨h,π⟩⟩ ∈ extensions G E) :
      G.play t.1 π = t.2 ∧ real G π t.1 h ∧ E t.1 t.2 := by
    obtain ⟨ht,m'⟩ := mem_sigma.mp m
    obtain ⟨_,he⟩ := mem_sigma.mp m'
    obtain ⟨hp,hx⟩ := mem_filter.mp he
    have r := replay G (mem_filter.mp ht).1 hp
    exact ⟨r,by unfold real; rw [r]; exact hx,(mem_filter.mp ht).2⟩
  apply card_le_card_of_injOn (fun z => (z.2.2,G.keys z.2.1))
  · rintro ⟨t,h,π⟩ hm
    obtain ⟨r,a,b⟩ := read hm
    exact mem_filter.mpr ⟨mem_univ _,t.1,h,rfl,a,by dsimp; rw [r]; exact b⟩
  · rintro ⟨⟨v,p⟩,h,π⟩ hm ⟨⟨w,q⟩,g,ρ⟩ hn eq
    obtain ⟨rfl,hk⟩ := Prod.mk.inj eq
    obtain ⟨r,a,_⟩ := read hm
    obtain ⟨s,b,_⟩ := read hn
    obtain ⟨rfl,rfl⟩ := deterministic G a b hk
    have pq : p = q := r.symm.trans s
    subst q
    rfl

theorem minorise (R : ℕ)
    (regular : ∀ t ∈ transcripts G, Regular (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2))
    (cap : ∀ t ∈ transcripts G, exclusions (Fintype.card I) (G.log t.2).length ≤ R) :
    (Fintype.card D - R) * Fintype.card (K → D) *
      (idealSet G E).card ≤
      Fintype.card D * Fintype.card (I → A) * (observed G E).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (injectEvent G E))
  rw [← partitionEvent G E,extensions,card_sigma,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro t hsel
  have ht := (mem_filter.mp hsel).1
  have h := hidden (G.log t.2) _ _ _ (regular t ht)
  have size : (Fintype.card D - R) * Fintype.card (K → D) ≤
      Fintype.card D * (candidates G t).card := by
    have b := h.trans (Nat.mul_le_mul_right _ (cap t ht))
    rw [Nat.sub_mul,mul_comm _ (Fintype.card D),mul_comm _ (Fintype.card D)] at b
    rw [Nat.sub_mul,candidates]
    omega
  refine (Nat.mul_le_mul_right _ size).trans ?_
  rw [mul_assoc, mul_assoc, card_sigma]
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro h hh
  exact completions _ _ _ (mem_filter.mp hh).2.1

omit [Fintype I] in
theorem witness {z : Equiv.Perm A × B} (hz : z ∈ observed G E) :
    ∃ v h, G.keys h = z.2 ∧ real G z.1 v h ∧ E v (G.play v z.1) := (mem_filter.mp hz).2

omit [Fintype I] in
theorem opposite : (observed G (fun v p => ¬ E v p)) ⊆ (observed G E)ᶜ := by
  intro z hz
  apply mem_compl.mpr
  intro hm
  obtain ⟨v,h,k,r,a⟩ := witness G _ hz
  obtain ⟨w,g,l,s,b⟩ := witness G _ hm
  obtain ⟨rfl,rfl⟩ := deterministic G r s (k.trans l.symm)
  exact a b

#print axioms partitionEvent
#print axioms injectEvent
#print axioms minorise
#print axioms opposite
end V2Model.FG.Unlink
