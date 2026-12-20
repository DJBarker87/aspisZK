import P4.Honest
import Sound.Record

noncomputable section
namespace V2.ZK.Example
open Honest PMF LinearMap Module V2.Sound.IOP
open scoped Classical

private theorem finite_F : Finite V2.Sound.F :=
  Nat.finite_of_card_ne_zero (by rw [V2.Sound.card_f]; exact pow_ne_zero _ V2.Sound.prime_p.ne_zero)

local instance : Fintype V2.Sound.F := @Fintype.ofFinite _ finite_F

private abbrev M := V2.Sound.M
private abbrev F := V2.Sound.F
private def U256 : ℕ := 2^256
private def f5 : ℕ := V2.Sound.p ^ 5

private instance : NeZero U256 := ⟨by unfold U256; positivity⟩
private instance : NeZero f5 := ⟨pow_ne_zero _ V2.Sound.prime_p.ne_zero⟩

private theorem card_F_eq : Fintype.card F = f5 := by
  rw [← Nat.card_eq_fintype_card, V2.Sound.card_f, f5]

private def decodeF : Fin f5 ≃ F :=
  (Fintype.equivFinOfCardEq card_F_eq).symm

private theorem hu256 : (U256 : ℝ) = 2^256 := by
  rw [U256, Nat.cast_pow, Nat.cast_ofNat]

private theorem hf5 : (f5 : ℝ) = ((2 : ℝ)^31 - 1)^5 := by
  have h1 : (1 : ℕ) ≤ 2^31 := one_le_pow₀ (by decide)
  rw [f5, V2.Sound.p, Nat.cast_pow, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

-- The joint map and section below adapt the selected-coordinate example
-- in Referee/ZKProbe. The base map here has a nonzero image.
private def toyBlocks : Blocks F where
  spare := 0
  selected :=
    { toFun := fun v i => if i = 0 then v 0 else 0
      map_add' := fun x y => by ext i; by_cases h : i = 0 <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : i = 0 <;> simp [h] }
  active := 0

theorem toyBlocks_pass : toyBlocks.Pass := by
  have hspare : range toyBlocks.spare = ⊥ := range_zero
  have hr_eq : range toyBlocks.random = Submodule.span F {Pi.single (0 : Fin 600) (1 : F)} := by
    apply le_antisymm
    · rintro y ⟨⟨s, d⟩, rfl⟩
      rw [Blocks.random, coprod_apply]
      change (0 : V F 600) + (fun i : Fin 600 => if i = 0 then d 0 else 0) ∈ _
      rw [zero_add]
      have heq : (fun i : Fin 600 => if i = 0 then d 0 else 0) =
          d 0 • Pi.single (0 : Fin 600) (1 : F) := by
        ext i
        by_cases h : i = 0
        · subst h; simp
        · simp [h]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨(0, fun _ => 1), ?_⟩
      ext i
      by_cases h : i = 0
      · subst h; simp [Blocks.random, toyBlocks]
      · simp [Blocks.random, toyBlocks, h]
  have hne : (Pi.single (0 : Fin 600) (1 : F) : V F 600) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hrand : finrank F (range toyBlocks.random) = 1 := by
    rw [hr_eq, finrank_span_singleton hne]
  have hwhole : range toyBlocks.whole = range toyBlocks.random := by
    rw [Blocks.whole, range_coprod, show toyBlocks.active = 0 from rfl, range_zero, sup_bot_eq]
  exact ⟨by rw [hrand, hspare, finrank_bot], by rw [hwhole]⟩


def full : Witness M →ₗ[M] Base M where
  toFun w := fun _ _ => w 0 default
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def free : V M 8250 →ₗ[M] Witness M where
  toFun x := fun _ _ => x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def air : Relation M F where
  lanes w _ _ := algebraMap M F (w 1 default)
  copies _ _ := 0

def witness (u : M) : ValidTrace air :=
  ⟨fun i _ => if i = 0 then u else 0, by simp [Valid, air]⟩

theorem separates :
    full (witness 0).val ≠ full (witness 1).val ∧ ¬Valid air (fun _ _ => 1) := by
  constructor
  · intro h
    have he := congrFun (congrFun h 0) 0
    exact zero_ne_one (show (0 : M) = 1 from he)
  · intro h
    simpa [air] using h.1 default 0

abbrev Outside := V2.Sound.Outside V2.Sound.Record.excluded

private def triple : Fin 3 ↪ Outside := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  unfold Outside V2.Sound.Outside
  rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe,
    V2.Sound.Record.excluded_size, ← Nat.card_eq_fintype_card, V2.Sound.card_f]
  have h : 3 ≤ V2.Sound.p := by unfold V2.Sound.p; omega
  have h' := pow_le_pow_right₀ V2.Sound.prime_p.one_lt.le (by decide : 2 ≤ 5)
  apply Nat.le_sub_of_add_le; nlinarith

abbrev Attempt := Bool × F

def draw (a : Attempt) : Tape M F V2.Sound.Record.excluded where
  circle := if a.1 then some triple else none
  scan := some (Classical.arbitrary _)
  full := full
  free := free
  joint := toyBlocks
  balance := 0

theorem passes (z : F) :
    (draw (true,z)).ready ∧ guard draw (false,z) = .inl .circle := by
  have eq : range (full.comp free) = range full := by
    apply le_antisymm
    · exact fun _ ⟨x,h⟩ => ⟨free x,h⟩
    · exact fun _ ⟨w,h⟩ => ⟨fun _ => w 0 default,h⟩
  refine ⟨⟨by simp [draw], by simp [draw], ?_, toyBlocks_pass⟩, by simp [Honest.guard, draw]⟩
  exact congrArg (fun S : Submodule M (Base M) => finrank M S) eq

private def toyPublic := (draw (true,0)).pub

/-- 270 independent directions in `balanced 0` that vanish under `openings 0`:
    indices `1..270` of the 280 selected coordinates. -/
private def toyDirections : V F 270 →ₗ[F] toyPublic.O.balanced toyPublic.B where
  toFun u := ⟨(0, fun j => if h : 1 ≤ j.val ∧ j.val ≤ 270 then u ⟨j.val - 1, by omega⟩ else 0),
    by simp [Blocks.balanced, toyPublic, Tape.pub, draw]⟩
  map_add' x y := by
    apply Subtype.ext; apply Prod.ext
    · simp
    · ext j; change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (x + y) ⟨j.val - 1, by omega⟩ else 0) =
        (if h : 1 ≤ j.val ∧ j.val ≤ 270 then x ⟨j.val - 1, by omega⟩ else 0) +
        (if h : 1 ≤ j.val ∧ j.val ≤ 270 then y ⟨j.val - 1, by omega⟩ else 0)
      by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext; apply Prod.ext
    · simp
    · ext j; change (if h : 1 ≤ j.val ∧ j.val ≤ 270 then (c • x) ⟨j.val - 1, by omega⟩ else 0) =
        c * (if h : 1 ≤ j.val ∧ j.val ≤ 270 then x ⟨j.val - 1, by omega⟩ else 0)
      by_cases h : 1 ≤ j.val ∧ j.val ≤ 270 <;> simp [h]

private def toyLinear : toyPublic.O.balanced toyPublic.B →ₗ[F] V F 270 where
  toFun y := fun i => y.val.2 ⟨i.val + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl


def compute : Computation draw air where
  batch _ _ _ := 0
  linear _ _ _ := toyLinear
  constant _ _ _ := 0

theorem directions (v : ValidTrace air) (x : V M 8250) (a : Attempt) :
    Directions draw air compute v a x a.2 0 := by
  refine ⟨Submodule.zero_mem _, map_zero _, toyDirections, ?_, ?_⟩
  · intro u
    ext i
    change (0 : V F 600) i + (if i = 0 then (if h : 1 ≤ (0 : Fin 280).val ∧ (0 : Fin 280).val ≤ 270
      then u ⟨(0 : Fin 280).val - 1, by omega⟩ else 0) else 0) = 0
    simp
  · have hcomp : (toyLinear).comp toyDirections = LinearMap.id := by
      apply LinearMap.ext
      intro u
      ext i
      change (if h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 then u ⟨i.val + 1 - 1, by omega⟩ else 0) = u i
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 := ⟨by omega, by omega⟩
      simp [hi]
    rw [smul_zero, zero_add]
    exact hcomp

abbrev View := List Reason × Option (Base M × V F 600 × V F 270)
def encode : List Reason → Attempt → Decode M F View :=
  fun rs _ x y => PMF.pure (rs, some (x,y))
def error : List Reason → Bool → PMF View := fun rs _ => PMF.pure (rs, none)
def p := uniformOfFintype Attempt
def ideal (v : ValidTrace air) := retry p (guard draw)
  (actual (publicData draw) (data draw air compute v) encode error) 8 []
def sim := retry p (guard draw) (simulated (publicData draw) encode error) 8 []

theorem instance_bound (v : ValidTrace air) :
    (∃ a ∈ p.support, guard draw a = .inr (some a)) ∧
    ∀ k : View → PMF Bool,
      |yes ((ideal v).bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  have constRows (q : PMF (Option F)) (u : PMF View) (n : ℕ) (xs : List (Option F)) :
      rows q (fun _ => u) n xs = u := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => rw [rows]; simp only [ih, bind_const]
  refine privacy draw air compute p Prod.fst Prod.snd (fun _ => False) encode error
    (U := U256) (f := f5) (Q := 2^96) hu256 hf5 le_rfl decodeF ?_ ?_ ?_
    (fun _ _ _ => 0) (fun w x a _ _ => directions w x a) ideal sim 0 0
    (by simp only [Nat.cast_zero,add_zero]; unfold cap; positivity)
    (fun w _ => ideal w) ?_ ?_ ((Close.same _).mono (by positivity)) v
  · exact ⟨(true,0), by simp [p], (passes 0).1⟩
  · simp [avg]; unfold atom; positivity
  · intro g
    unfold avg p
    rw [Fintype.sum_prod_type]
    simp only [uniformOfFintype_apply, ENNReal.toReal_inv,
      Fintype.card_prod, card_F_eq, Nat.cast_mul, ← Finset.mul_sum]
    have hfpos : (0 : ℝ) < f5 := by exact_mod_cast NeZero.pos f5
    have hupos : (0 : ℝ) < U256 := by exact_mod_cast NeZero.pos U256
    apply le_trans (b := 1 / (f5 : ℝ))
    · simp
    · unfold atom
      rw [div_le_div_iff₀ hfpos hupos, one_mul]
      exact (div_le_iff₀ hfpos).mp (Nat.le_ceil _)
  · intro u
    rw [constRows]
    exact (Close.same _).mono (by unfold tail; positivity)
  · intro u
    exact constRows _ _ _ _

#print axioms finite_F
#print axioms card_F_eq
#print axioms hu256
#print axioms hf5
#print axioms toyBlocks_pass
#print axioms separates
#print axioms passes
#print axioms directions
#print axioms instance_bound
end V2.ZK.Example
