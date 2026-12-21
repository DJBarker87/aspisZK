import extract6.Views

noncomputable section
namespace V2Model.Extract7
open V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3 V2Model.B3 V2Model.B3.Hist
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2Model.B3Replay.Joint3Wired
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {h n r k m t L : ℕ} {O : Type}

abbrev Accounts (h : ℕ) := Fin h → Tail
abbrev ListOf (k : ℕ) := Fin k → Option Tail
def keys (h : ℕ) := uniformOfFintype (Keys h)
def projKeys : Keys h →ₗ[V2.Sound.M] Accounts h where
  toFun x := D1.part ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prefixes : (keys h).map projKeys = uniformOfFintype (Accounts h) := by
  apply V2.ZK.linear_uniform
  intro y
  refine ⟨fun i j => if e : j.val < 6 then y i ⟨j.val,e⟩ else 0,?_⟩
  funext i j
  change (if e : j.val < 6 then y i ⟨j.val,e⟩ else 0) = y i j
  simp

theorem marginal (E : Accounts h → Prop) :
    mass (keys h) (fun x => E (projKeys x)) =
    ((V2.Sound.event E).card : ℝ) / Fintype.card (Accounts h) := by
  have e := (yes_map_bool_eq_chance E).trans (prob_eq_chance E).symm
  rw [← prefixes,PMF.map_comp,V2.Sound.prob,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at e
  exact e

theorem listCharge (b : ListOf k) :
    mass (keys h) (fun x => Ideal.matchKey (projKeys x) b) ≤
      (k*h : ℕ) / (Fintype.card Tail : ℝ) := by
  rw [marginal (fun y : Accounts h => Ideal.matchKey y b)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have c : (V2.Sound.event (fun y : Accounts h => Ideal.matchKey y b)).card *
      Fintype.card Tail ≤ k*h*Fintype.card (Accounts h) := by
    have g := Ideal.guesses b (id : Fin h → Fin h)
    convert g using 2
    · apply congrArg (fun a : Finset (Accounts h) => a.card)
      ext x
      simp [Ideal.matchKey]
    · exact congrArg (@Fintype.card (Accounts h)) (Subsingleton.elim _ _)
  exact_mod_cast c

variable {c : Reader m h O} (P : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)

/-- Retain the ideal reader on the same account prefixes. -/
def certain (y : Accounts h) := ∀ π : Oracle, Ideal.matchKey y (draw P guess (π,y)).2

private theorem productBound {U D : Type} [Fintype U] [Fintype D] [Nonempty U] [Nonempty D]
    (f : U × D → Prop) :
    ((V2.Sound.event (fun d => ∀ u, f (u,d))).card : ℝ) / Fintype.card D ≤
    ((V2.Sound.event f).card : ℝ) / Nat.card (U × D) := by
  let A := V2.Sound.event (fun d => ∀ u, f (u,d))
  have sub : (Finset.univ : Finset U) ×ˢ A ⊆ V2.Sound.event f := by
    rintro ⟨u,d⟩ hz
    simp only [Finset.mem_product,A,V2.Sound.event,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
    exact hz u
  have cb := Finset.card_le_card sub
  rw [Finset.card_product,Finset.card_univ] at cb
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Nat.cast_mul]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← mul_assoc,mul_comm _ (Fintype.card U : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cb) (by positivity)

theorem baseline :
    mass (keys h) (fun x => certain P guess (projKeys x)) ≤ projected P guess Ideal.matchKey := by
  rw [marginal]
  exact productBound (fun z => Ideal.matchKey (draw P guess z).1 (draw P guess z).2)

def gap (h k L : ℕ) : ℝ :=
  h / (V2.Sound.p : ℝ)^10 + (L*k*h : ℕ) / (Fintype.card Tail : ℝ)

def candidates (out : Answers k) : ListOf k :=
  fun i => (out i).map (D1.part ∘ keyPart)

variable (out : Sample h n r → Answers k)

/-- For each fixed tape, list extra batches without reading the sampled account.
The public reader may predict a candidate in a different slot. -/
def Covers (L : ℕ) : Prop :=
  ∀ w : Live.Tape n r, ∃ extra : Fin L → ListOf k,
    ∀ x : Keys h, GoodKey x → ∀ i d, candidates (out (x,w)) i = some d →
      (∀ π : Oracle, ∃ j, (draw P guess (π,projKeys x)).2 j = some d) ∨
      ∃ l j, extra l j = some d

theorem fixedTape (cover : Covers P guess out L) (w : Live.Tape n r) :
    mass (keys h) (fun x => Ideal.matchKey (projKeys x) (candidates (out (x,w)))) ≤
    projected P guess Ideal.matchKey + gap h k L := by
  obtain ⟨extra,hx⟩ := cover w
  let b : ListOf (L*k) := fun i =>
    let p := (finProdFinEquiv (m := L) (n := k)).symm i
    extra p.1 p.2
  let bad := fun x : Keys h => ¬ GoodKey x
  let hit := fun x : Keys h => Ideal.matchKey (projKeys x) b
  refine (splitMass _ _ (fun x => certain P guess (projKeys x)) (fun x => bad x ∨ hit x) ?_).trans
    (add_le_add (baseline P guess) ((splitMass _ _ bad hit (fun _ e => e)).trans
      (add_le_add (delta_uniform h) (listCharge b))))
  rintro x ⟨i,j,e⟩
  by_cases ok : GoodKey x
  · rcases hx x ok i _ e with ideal | ⟨l,u,hu⟩
    · left
      intro π
      obtain ⟨u,hu⟩ := ideal π
      exact ⟨u,j,hu⟩
    · exact .inr (.inr ⟨finProdFinEquiv (l,u),j,by simpa only [b,Equiv.symm_apply_apply]⟩)
  · exact .inr (.inl ok)

theorem comparison (cover : Covers P guess out L) :
    mass (Live.simTapeJoint (keys h) n r) (fun z =>
      Ideal.matchKey (projKeys z.1) (candidates (out z))) ≤
      projected P guess Ideal.matchKey + gap h k L := by
  unfold Live.simTapeJoint V2.Campaign.mass
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  change V2.ZK.yes ((keys h).bind fun x => (simWorldLaw v2EquivF_comp n r).bind fun w =>
    PMF.pure (decide (Ideal.matchKey (projKeys x) (candidates (out (x,w)))))) ≤ _
  rw [PMF.bind_comm]
  apply yes_bind_le
  · unfold projected Unlink.chance gap
    positivity
  · exact fun w _ => fixedTape P guess out cover w

def route (meter : Budget c t k) (cover : Covers P guess out L) :
    Route (Live.simTapeJoint (keys h) n r) out Unit O m t (gap h k L) where
  coins := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
  reader _ := c
  path _ := P
  meter _ := meter
  guess _ := guess
  compare := by
    simp only [Finset.univ_unique,Finset.sum_singleton,one_mul]
    exact comparison P guess out cover

#print axioms prefixes
#print axioms comparison
#print axioms route
end V2Model.Extract7
