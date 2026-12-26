import RealWalletCoupling10
import keysproof.KeyTreeModel
import Mathlib.Data.Finset.Sort

noncomputable section
namespace V2.KeysProof.R13.Identity
open PMF V2.ZK3 V2.ZK3.Honest
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical
set_option maxHeartbeats 600000

/-- A hidden coordinate has one possible value for each fixed assignment
of the other coordinates. The comparison may depend on all those coordinates. -/
theorem one {X A : Type} [Fintype X] [Nonempty X] [Fintype A] [Nonempty A]
    (get : X → A) (put : X → A → X) (target : X → A)
    (read : ∀ x a, get (put x a) = a)
    (last : ∀ x a b, put (put x a) b = put x b)
    (same : ∀ x, put x (get x) = x)
    (stable : ∀ x a, target (put x a) = target x) :
    chance (uniformOfFintype X) (fun x => get x = target x) = 1 / (Fintype.card A : ℝ) := by
  have e : Fintype.card ({x : X // get x = target x} × A) = Fintype.card X := by
    apply Fintype.card_congr
    refine { toFun := fun z => put z.1.val z.2
             invFun := fun x => (⟨put x (target x), by rw [read, stable]⟩, get x)
             left_inv := ?_
             right_inv := ?_ }
    · rintro ⟨⟨x,h⟩,a⟩
      apply Prod.ext
      · apply Subtype.ext
        dsimp only
        rw [stable, last, ← h, same]
      exact read x a
    · intro x
      dsimp only
      rw [last, same]
  rw [Fintype.card_prod, Fintype.card_subtype] at e
  rw [chance_uniform_eq, div_eq_div_iff (by positivity) (by positivity), one_mul]
  exact_mod_cast e

/-- Ten consecutive blocks of eight masked words per fresh seed. The test may use the
ideal key vector, the oracle transcript and every rejection flag in its guesses. -/
abbrev Limb (p : ℕ) := Fin p
abbrev Vector (p n : ℕ) := Fin n × Fin 10 → Limb p
abbrev Row (p : ℕ) := Fin 8 → Option (Limb p)
abbrev Seeds (n : ℕ) := Fin n → B32
abbrev Flags (p n : ℕ) := Fin n × Fin 10 → Row p
abbrev Tape (p n : ℕ) := Seeds n × Flags p n
variable {p : ℕ}
def reject : Row p := fun _ => none

variable {n q : ℕ}
def failure (guess : Flags p n → Fin q → B32) (t : Tape p n) :=
  (∃ i : Fin n × Fin q, t.1 i.1 = guess t.2 i.2) ∨
  (∃ i : Fin n × Fin n, i.1 ≠ i.2 ∧ t.1 i.1 = t.1 i.2) ∨
  (∃ i : Fin n × Fin 10, t.2 i = reject)

def loss (p n q : ℕ) : ℝ :=
  (n : ℝ) * q / 2^256 + ((n : ℝ) * n / 2^256 + (n : ℝ) * 10 / ((p : ℝ) + 1)^8)

private theorem seed (i : Fin n) (f : Tape p n → B32)
    (stable : ∀ t a, f (Function.update t.1 i a,t.2) = f t) :
    chance (uniformOfFintype (Tape p n)) (fun t => t.1 i = f t) = 1 / 2^256 := by
  have h := one (fun t : Tape p n => t.1 i) (fun t a => (Function.update t.1 i a,t.2))
    f (by simp) (by simp) (by simp) stable
  rw [h]
  have card : Fintype.card B32 = 2^256 := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num
  rw [card, Nat.cast_pow, Nat.cast_ofNat]

private theorem row (i : Fin n × Fin 10) :
    chance (uniformOfFintype (Tape p n)) (fun t => t.2 i = reject) = 1 / ((p : ℝ) + 1)^8 := by
  have h := one (fun t : Tape p n => t.2 i) (fun t a => (t.1,Function.update t.2 i a))
    (fun _ => reject) (by simp) (by simp) (by simp) (by simp)
  rw [h]
  have card : Fintype.card (Row p) = (p+1)^8 := by rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin]
  rw [card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]

theorem budget (guess : Flags p n → Fin q → B32) :
    chance (uniformOfFintype (Tape p n)) (failure guess) ≤ loss p n q := by
  unfold failure loss
  refine (chance_union_uniform _ _).trans (add_le_add ?_ ((chance_union_uniform _ _).trans (add_le_add ?_ ?_)))
  · refine (chance_exists_fintype _).trans ?_
    apply le_trans (b := ∑ _ : Fin n × Fin q, (1 : ℝ) / 2^256)
    · apply Finset.sum_le_sum
      intro i _
      exact (seed i.1 (fun t => guess t.2 i.2) (by intros; rfl)).le
    simp [Fintype.card_prod, div_eq_mul_inv]
  · refine (chance_exists_fintype _).trans ?_
    apply le_trans (b := ∑ _ : Fin n × Fin n, (1 : ℝ) / 2^256)
    · apply Finset.sum_le_sum
      intro i _
      by_cases h : i.1 = i.2
      · simp [h, chance_uniform_eq]
      · simp only [h, ne_eq, not_false_eq_true, true_and]
        exact (seed i.1 (fun t => t.1 i.2) (fun t a => Function.update_of_ne (Ne.symm h) _ _)).le
    simp [Fintype.card_prod, div_eq_mul_inv]
  · refine (chance_exists_fintype _).trans ?_
    simp_rw [row]
    simp [Fintype.card_prod, div_eq_mul_inv]

theorem operating : loss 2147483647 (2^21) (2^96) < 1 / 2^138 := by
  unfold loss
  norm_num

/-- Ten consecutive digest blocks. Index 8b+j is word j of block b.
A missing limb denotes the unique refusal code. -/
abbrev Stream (p : Nat) := Fin 10 → Row p
abbrev Pos := Fin (10 * 8)
abbrev Values (p : Nat) := Fin 10 → Limb p

def word (s : Stream p) (i : Pos) :=
  let ij := (finProdFinEquiv (m := 10) (n := 8)).symm i
  s ij.1 ij.2

def accepted (s : Stream p) := Finset.univ.filter fun i => (word s i).isSome

theorem enough (s : Stream p) (ok : ∀ i, s i ≠ reject) : 10 ≤ (accepted s).card := by
  have hit : ∀ i, ∃ j, (s i j).isSome = true := by
    intro i
    by_contra h
    apply ok i
    funext j
    cases e : s i j with
    | none => rfl
    | some x => exact False.elim (h ⟨j,by rw [e]; rfl⟩)
  choose j hj using hit
  let f : Fin 10 → Pos := fun i => finProdFinEquiv (i,j i)
  have inj : Function.Injective f :=
    fun _ _ e => congrArg Prod.fst (finProdFinEquiv.injective e)
  have subset : Finset.univ.image f ⊆ accepted s := by
    intro i hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simp [word,f,hj]⟩
  simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card subset

/-- Read the first ten accepted positions in increasing order. -/
def takeTen (s : Stream p) (h : 10 ≤ (accepted s).card) : Values p :=
  fun j => (word s ((accepted s).orderEmbOfCardLe h j)).get
    (Finset.mem_filter.mp ((accepted s).orderEmbOfCardLe_mem h j)).2

def insert (a : Finset Pos) (h : 10 ≤ a.card) (s : Stream p) (x : Values p) (i : Pos) :=
  if e : ∃ j, a.orderEmbOfCardLe h j = i then some (x (Classical.choose e)) else word s i

def update (a : Finset Pos) (h : 10 ≤ a.card) (s : Stream p) (x : Values p) : Stream p :=
  fun i j => insert a h s x (finProdFinEquiv (i,j))

theorem readBack (a : Finset Pos) (h : 10 ≤ a.card) (s : Stream p) (x : Values p) (i : Pos) :
    word (update a h s x) i = insert a h s x i := by
  simp [word, update]

theorem selected (a : Finset Pos) (h : 10 ≤ a.card) (s : Stream p) (x : Values p) (j : Fin 10) :
    word (update a h s x) (a.orderEmbOfCardLe h j) = some (x j) := by
  have ex : ∃ k, a.orderEmbOfCardLe h k = a.orderEmbOfCardLe h j := ⟨j,rfl⟩
  rw [readBack, insert, dite_eq_left ex, (a.orderEmbOfCardLe h).injective (Classical.choose_spec ex)]

theorem unchanged (s : Stream p) (h : 10 ≤ (accepted s).card) (x : Values p) :
    accepted (update (accepted s) h s x) = accepted s := by
  ext i
  by_cases e : ∃ j, (accepted s).orderEmbOfCardLe h j = i
  · obtain ⟨j,rfl⟩ := e
    exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [selected]; rfl⟩)
      ((accepted s).orderEmbOfCardLe_mem h j)
  · have eq := (readBack (accepted s) h s x i).trans (dite_eq_right e)
    exact (Finset.mem_filter).trans ((by rw [eq] : _ ↔ _).trans Finset.mem_filter.symm)

def swapTen (x : Values p) (s : Stream p) : Values p × Stream p :=
  if h : 10 ≤ (accepted s).card then (takeTen s h, update (accepted s) h s x) else (x,s)

theorem swapTwice (x : Values p) (s : Stream p) :
    swapTen (swapTen x s).1 (swapTen x s).2 = (x,s) := by
  by_cases h : 10 ≤ (accepted s).card
  · let u := update (accepted s) h s x
    have same : accepted u = accepted s := unchanged s h x
    have hu : 10 ≤ (accepted u).card := by rw [same]; exact h
    rw [show swapTen x s = (takeTen s h,u) from dite_eq_left h]
    change swapTen (takeTen s h) u = _
    rw [swapTen, dite_eq_left hu]
    apply Prod.ext
    · change takeTen u hu = x
      funext j
      have a : word u ((accepted u).orderEmbOfCardLe hu j) = some (x j) := by
        simp only [same]
        exact selected _ _ _ _ _
      exact Option.some.inj ((Option.some_get _).trans a)
    · change update (accepted u) hu u (takeTen s h) = s
      have move : ∀ (a : Finset Pos) (ha : 10 ≤ a.card), a = accepted s →
          update a ha u (takeTen s h) = update (accepted s) h u (takeTen s h) := by
        intro a ha e
        subst a
        rfl
      rw [move _ hu same]
      funext i j
      let pos : Pos := finProdFinEquiv (i,j)
      have back : word s pos = s i j := by simp [pos,word]
      rw [← back]
      change insert (accepted s) h u (takeTen s h) pos = word s pos
      by_cases e : ∃ k, (accepted s).orderEmbOfCardLe h k = pos
      · rw [insert, dite_eq_left e]
        exact (Option.some_get _).trans (congrArg (word s) (Classical.choose_spec e))
      · rw [insert, dite_eq_right e, show u = update (accepted s) h s x from rfl, readBack, insert, dite_eq_right e]
  · simp [swapTen,h]

def exchange (z : Vector p n × Tape p n) : Vector p n × Tape p n :=
  let r := fun i => swapTen (fun j => z.1 (i,j)) (fun j => z.2.2 (i,j))
  (fun i => (r i.1).1 i.2, z.2.1, fun i => (r i.1).2 i.2)

theorem involution : Function.Involutive (exchange (p := p) (n := n)) := by
  intro z
  simp only [exchange,swapTwice]

theorem sequential (z : Vector p n × Tape p n) (i : Fin n)
    (ok : ∀ j, z.2.2 (i,j) ≠ reject) :
    (fun j => (exchange z).1 (i,j)) = takeTen (fun j => z.2.2 (i,j)) (enough _ ok) := by
  simp only [exchange,swapTen,dite_eq_left (enough _ ok)]

variable [NeZero p]
theorem uniformDraw :
    (uniformOfFintype (Vector p n × Tape p n)).map exchange =
      uniformOfFintype (Vector p n × Tape p n) := by
  let e := (involution (p := p) (n := n)).toPerm
  change (ZK3.uniformOfFintype (Vector p n × Tape p n)).bind (fun a => PMF.pure (e a)) = _
  rw [V2.SimSound3.bind_uniform_equiv e PMF.pure, PMF.bind_pure]

/- Couple the private random oracle with the public answers up to a hit,
a repeated seed or a block of eight refusals. The continuation at
the first exception is unrestricted. -/
variable {V : Type}
def game (guess : Vector p n → Flags p n → Fin q → B32) (test : Vector p n → PMF V)
    (exceptional : Vector p n → Tape p n → PMF V) (z : Vector p n × Tape p n) : PMF V :=
  let y := exchange z
  if failure (guess y.1) y.2 then exceptional y.1 y.2 else test y.1

theorem identityAdvantage (guess : Vector p n → Flags p n → Fin q → B32)
    (test : Vector p n → PMF V) (exceptional : Vector p n → Tape p n → PMF V) :
    Close ((uniformOfFintype (Vector p n × Tape p n)).bind (game guess test exceptional))
      ((uniformOfFintype (Vector p n)).bind test) (loss p n q) := by
  let f := fun z : Vector p n × Tape p n =>
    if failure (guess z.1) z.2 then exceptional z.1 z.2 else test z.1
  have eq : game guess test exceptional = f ∘ exchange := rfl
  rw [eq, ← PMF.bind_map]
  rw [uniformDraw, ← V2.SimSound3.uniform_prod_bind f]
  apply V2.SimSound3.Close.bind_right _ _ _ _ (by unfold loss; positivity)
  intro x _
  have ok : ∀ t, ¬failure (guess x) t → Close (f (x,t)) (test x) 0 := by
    intro t ht
    simp only [f, ite_eq_right ht]
    exact Close.same _
  have h := V2.SimSound3.Close.mixture_bad_le _ (fun _ => test x) _ 0 _ le_rfl ok (budget (guess x))
  rwa [PMF.bind_const, add_zero] at h

def Sufficient (t : Tape p n) :=
  ∀ i, 10 ≤ (accepted (fun j => t.2 (i,j))).card

def material (t : Tape p n) (h : Sufficient t) : Vector p n :=
  fun i => takeTen (fun j => t.2 (i.1,j)) (h i.1) i.2

omit [NeZero p] in
theorem original (z : Vector p n × Tape p n) (good : Sufficient (exchange z).2) :
    ∃ h : Sufficient z.2, material z.2 h = (exchange z).1 := by
  have same : ∀ (x : Values p) (s : Stream p), accepted (swapTen x s).2 = accepted s := by
    intro x s
    unfold swapTen
    split
    · exact unchanged _ _ _
    rfl
  have h : Sufficient z.2 := by
    intro i
    rw [← same (fun j => z.1 (i,j))]
    exact good i
  refine ⟨h,?_⟩
  funext i
  simp only [material,exchange,swapTen,dite_eq_left (h i.1)]

/-- Execute on the seed and block tape alone. The public experiment may differ
arbitrarily when seeds coincide, the private stream runs short or a query
names a seed. Agreement elsewhere is a functional condition on the evaluator. -/
theorem generator (guess : Vector p n → Fin q → B32)
    (test : Vector p n → PMF V) (exec : Tape p n → PMF V)
    (agree : ∀ t (h : Sufficient t),
      (∀ i j, t.1 i ≠ guess (material t h) j) → Function.Injective t.1 →
      exec t = test (material t h)) :
    Close ((uniformOfFintype (Tape p n)).bind exec)
      ((uniformOfFintype (Vector p n)).bind test) (loss p n q) := by
  let g := fun v (_ : Flags p n) => guess v
  let exception := fun v t => exec (exchange (v,t)).2
  have eq : game g test exception = fun z => exec z.2 := by
    funext z
    simp only [game,exception,involution z]
    split
    · rfl
    rename_i ok
    have ready : Sufficient (exchange z).2 := by
      intro i
      apply enough
      exact fun j e => ok (.inr (.inr ⟨(i,j),e⟩))
    obtain ⟨h,e⟩ := original z ready
    rw [agree z.2 h, e]
    · intro i j hit
      rw [e] at hit
      exact ok (.inl ⟨(i,j),hit⟩)
    · intro i j hit
      by_contra ne
      exact ok (.inr (.inl ⟨(i,j),ne,hit⟩))
  have b := identityAdvantage g test exception
  rw [eq, ← V2.SimSound3.uniform_prod_bind] at b
  simp only [PMF.bind_const] at b
  exact b

#print axioms generator
#print axioms enough
#print axioms sequential
#print axioms identityAdvantage
#print axioms uniformDraw
#print axioms budget
#print axioms operating
end V2.KeysProof.R13.Identity
