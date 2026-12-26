import fgred.Counting

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Capacity
open Finset
variable {A I K D V B P : Type}

/-- V is the vector of visible parts of fresh replies, B the secret
wallet coins, P the transcript (including public calls and the final guess).
K indexes the hidden coordinates of wallet coins and private replies. -/
structure Game (A I K D V B P : Type) where
  play : V → Equiv.Perm A → P
  log : P → List (Row A)
  keys : (K → D) → B
  x : V → P → (K → D) → I → A
  y : V → (K → D) → I → A
  win : V → P → (K → D) → Prop
  rank : I → ℕ
  recorded : ∀ v π e, e ∈ log (play v π) → agrees π e
  stable : ∀ v π ρ, (∀ e ∈ log (play v π), agrees ρ e) → play v ρ = play v π
  causal : ∀ π v w h g i, keys h = keys g →
    (∀ j, rank j < rank i → y v h j = y w g j) →
    x v (play v π) h i = x w (play w π) g i
  decode : ∀ v w h g, keys h = keys g → y v h = y w g → v = w ∧ h = g

variable (G : Game A I K D V B P)

/-- Consistency with one shared permutation, including the private calls. -/
def real (π : Equiv.Perm A) (v : V) (h : K → D) :=
  ∀ i, π (G.x v (G.play v π) h i) = G.y v h i

theorem deterministic {π : Equiv.Perm A} {v w : V} {h g : K → D}
    (a : real G π v h) (b : real G π w g) (keys : G.keys h = G.keys g) :
    v = w ∧ h = g := by
  apply G.decode _ _ _ _ keys
  have step (n : ℕ) : ∀ i, G.rank i < n → G.y v h i = G.y w g i := by
    induction n with
    | zero => exact fun _ l => (Nat.not_lt_zero _ l).elim
    | succ n ih =>
      intro i hi
      rw [← a i, ← b i, G.causal π v w h g i keys (fun j hj => ih j (by omega))]
  exact funext fun i => step (G.rank i + 1) i (Nat.lt_succ_self _)

variable [Fintype A] [Fintype I] [Fintype K] [Fintype D] [Fintype V] [Fintype B]

def misses : Finset (Equiv.Perm A × B) :=
  univ.filter fun z => ∃ v h, G.keys h = z.2 ∧ real G z.1 v h ∧ ¬ G.win v (G.play v z.1) h

def transcripts : Finset (V × P) :=
  univ.image fun z : V × Equiv.Perm A => (z.1,G.play z.1 z.2)

def candidates (t : V × P) :=
  safe (G.log t.2) (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2)

def extend (t : V × P) (h : K → D) :=
  full (G.log t.2) (G.x t.1 t.2 h) (G.y t.1 h)

omit [Fintype I] [Fintype K] [Fintype D] [Fintype B] in
theorem replay {t : V × P} (ht : t ∈ transcripts G) {π : Equiv.Perm A}
    (hp : π ∈ fibre (G.log t.2)) : G.play t.1 π = t.2 := by
  obtain ⟨⟨v,ρ⟩,_,rfl⟩ := mem_image.mp ht
  exact G.stable v ρ π (mem_filter.mp hp).2

omit [Fintype I] [Fintype K] [Fintype D] [Fintype B] in
theorem partition :
    ∑ t ∈ transcripts G, (fibre (G.log t.2)).card =
      Fintype.card V * Fintype.card (Equiv.Perm A) := by
  let f (z : V × Equiv.Perm A) := (z.1,G.play z.1 z.2)
  rw [← Fintype.card_prod, ← card_univ]
  symm
  rw [← card_sigma]
  apply card_bij (fun z _ => ⟨f z,z.2⟩)
  · intro z _
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨z,mem_univ _,rfl⟩,
      mem_filter.mpr ⟨mem_univ _,G.recorded _ _⟩⟩
  · intro a _ b _ eq
    exact Prod.ext (congrArg (fun z => z.1.1) eq) (congrArg (fun z => z.2) eq)
  · rintro ⟨⟨v,p⟩,π⟩ hm
    obtain ⟨ht,hp⟩ := mem_sigma.mp hm
    have e : G.play v π = p := replay G ht hp
    subst p
    exact ⟨(v,π),mem_univ _,rfl⟩

def blocks := (transcripts G).sigma fun t =>
  (candidates G t).sigma (extend G t)

theorem inject : (blocks G).card ≤ (misses G).card := by
  have read {t : V × P} {h : K → D} {π : Equiv.Perm A} (m : ⟨t,⟨h,π⟩⟩ ∈ blocks G) :
      G.play t.1 π = t.2 ∧ real G π t.1 h ∧ ¬G.win t.1 t.2 h := by
    obtain ⟨ht,m'⟩ := mem_sigma.mp m
    obtain ⟨hc,he⟩ := mem_sigma.mp m'
    obtain ⟨hp,hx⟩ := mem_filter.mp he
    have r := replay G ht hp
    exact ⟨r,by unfold real; rw [r]; exact hx,(mem_filter.mp hc).2.2⟩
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

/-- Each visible transcript admits many completions on which the guess
fails. Count in integers so a zero work budget still incurs the guess term. -/
theorem lower (R : ℕ)
    (regular : ∀ t ∈ transcripts G, Regular (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2))
    (cap : ∀ t ∈ transcripts G, exclusions (Fintype.card I) (G.log t.2).length ≤ R) :
    (Fintype.card D - R) * Fintype.card (K → D) *
      (Fintype.card V * Fintype.card (Equiv.Perm A)) ≤
      Fintype.card D * Fintype.card (I → A) * (misses G).card := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (inject G))
  rw [← partition G,blocks,card_sigma,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro t ht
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

/-- Count every sample without a consistent run as a loss for privacy. -/
theorem probability [Nonempty A] (R : ℕ)
    (split : Fintype.card (K → D) * Fintype.card V =
      Fintype.card B * Fintype.card (I → A))
    (regular : ∀ t ∈ transcripts G, Regular (G.x t.1 t.2) (G.y t.1) (G.win t.1 t.2))
    (cap : ∀ t ∈ transcripts G, exclusions (Fintype.card I) (G.log t.2).length ≤ R) :
    ((misses G)ᶜ).card * Fintype.card D ≤ R * Fintype.card (Equiv.Perm A × B) := by
  have h := lower G R regular cap
  have ht : (Fintype.card D - R) * Fintype.card (Equiv.Perm A × B) ≤
      Fintype.card D * (misses G).card := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := I → A))
    rw [Fintype.card_prod]
    refine le_trans ?_ (h.trans_eq (by ring))
    rw [← mul_assoc, mul_assoc (Fintype.card D - R) (Fintype.card (K → D)),← mul_assoc (Fintype.card (K → D)),split]
    exact le_of_eq (by ring)
  rw [card_compl, Nat.sub_mul, mul_comm _ (Fintype.card D), mul_comm _ (Fintype.card D)]
  rw [Nat.sub_mul] at ht
  omega

#print axioms deterministic
#print axioms partition
#print axioms inject
#print axioms lower
#print axioms probability
end Capacity
end V2Model.FG
