import ZK.Model
import ZK.Exceptional
import Sound.Quintic

/-!
Independent referee probe for `docs/v2-128/lean/ZK`.

This file tests two properties of the headline ZK theorem `V2.ZK.transcript`
(in `docs/v2-128/lean/ZK/Model.lean`):

1. **Joint satisfiability over the concrete V2 fields `(M, F)`** with `U = 2^256`,
   `f = (2^31 - 1)^5`, and `Q = 2^96`: we instantiate `Public M F`, `Private P`,
   `Blocks F` with nontrivial `O.Pass`, `Good`, `Exceptional.publication_bound`,
   and `V2.ZK.transcript` together, confirming the hypotheses are not
   contradictory.

2. **Degenerate / wrapper instantiation**: we also instantiate `V2.ZK.transcript`
   at `Q = 2^96` with zero matrices (`trace = 0`, `O = 0`, which fails `O.Pass`),
   an always-rejecting `guard` (so `checks` and `exceptional` hold vacuously),
   and trivial `real = sim = PMF.pure ()` with no random oracle or adversary at
   all. This shows that `V2.ZK.transcript` does not model the oracle, adversary,
   or concrete V2 matrices; it assumes the oracle-programming bounds (`before`,
   `after`, `count`) and the uniform-coin reduction (`uniform`) directly.
-/

noncomputable section
namespace V2.Referee.ZK

open PMF LinearMap Module V2.ZK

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

/-! ### Probe 1: Non-degenerate joint satisfiability over `(M, F)` at `Q = 2^96` -/

/-- A concrete `Blocks F` with `rank(spare) = 0`, `rank(random) = 1`, `rank(whole) = 1`,
    leaving 270 opening-preserving directions in `balanced 0`. -/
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

private def toyPublic : Public M F where
  trace := 0
  O := toyBlocks
  B := 0

/-- 270 independent directions in `balanced 0` that vanish under `openings 0`:
    indices `1..270` of the 280 selected coordinates. -/
private def toyDirections : V F 270 →ₗ[F] toyPublic.O.balanced toyPublic.B where
  toFun u := ⟨(0, fun j => if h : 1 ≤ j.val ∧ j.val ≤ 270 then u ⟨j.val - 1, by omega⟩ else 0),
    by simp [Blocks.balanced, toyPublic]⟩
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

private def toyPrivate : Private toyPublic where
  offset := 0
  batch := fun _ => 0
  linear := fun _ => toyLinear
  constant := fun _ => 0

theorem toyGood (x : V M 8250) : Good toyPublic toyPrivate x := by
  refine ⟨Submodule.zero_mem _, map_zero _, toyDirections, ?_, ?_⟩
  · intro u
    ext i
    change (0 : V F 600) i + (if i = 0 then (if h : 1 ≤ (0 : Fin 280).val ∧ (0 : Fin 280).val ≤ 270
      then u ⟨(0 : Fin 280).val - 1, by omega⟩ else 0) else 0) = 0
    simp
  · have hcomp : (toyPrivate.linear x).comp toyDirections = LinearMap.id := by
      apply LinearMap.ext
      intro u
      ext i
      change (if h : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 then u ⟨i.val + 1 - 1, by omega⟩ else 0) = u i
      have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ 270 := ⟨by omega, by omega⟩
      simp [hi]
    rw [hcomp, range_id]
    simp [V]

theorem toy_satisfiable_with_publication_bound :
    let p : PMF F := uniformOfFintype F
    let guard : F → Unit ⊕ Option Unit := fun _ => .inr (some ())
    let pub : Unit → Public M F := fun _ => toyPublic
    let encode : List Unit → Unit → Decode M F Unit := fun _ _ _ _ => PMF.pure ()
    let error : List Unit → Bool → PMF Unit := fun _ _ => PMF.pure ()
    let finish : List (Option F) → PMF Unit := fun _ => PMF.pure ()
    let real : PMF Unit := rows (twice decodeF U256) finish (8 * 3072) []
    let sim : PMF Unit := retry p guard (simulated pub encode error) 8 []
    ∀ k : Unit → PMF Bool,
      |yes (real.bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  intro p guard pub encode error finish real sim k
  let priv : ∀ t, Private (pub t) := fun _ => toyPrivate
  have hpub : avg p (publicationLoss pub priv guard) ≤ 272 * atom U256 f5 := by
    apply publication_bound (A := F) (E := Unit) p (fun _ => ()) (fun w => w) (fun _ => False)
      (a := atom U256 f5) (D := fun _ _ => (1 : Polynomial F))
    · have ha : 0 ≤ atom U256 f5 := by unfold atom; positivity
      simp [avg]; linarith
    · intro g
      unfold avg p
      simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, card_F_eq]
      have hsum : (∑ w : F, (f5 : ℝ)⁻¹ * (if g () = w then (1 : ℝ) else 0)) = (f5 : ℝ)⁻¹ := by
        rw [← Finset.mul_sum]
        have : (∑ w : F, if g () = w then (1 : ℝ) else 0) = 1 := by simp
        rw [this, mul_one]
      rw [hsum]
      unfold atom
      have hfpos : (0 : ℝ) < f5 := by exact_mod_cast NeZero.pos f5
      have hupos : (0 : ℝ) < U256 := by exact_mod_cast NeZero.pos U256
      rw [inv_eq_one_div, div_le_div_iff₀ hfpos hupos, one_mul]
      have hceil : (U256 : ℝ) / f5 ≤ (⌈(U256 : ℝ) / f5⌉₊ : ℝ) := Nat.le_ceil _
      exact (div_le_iff₀ hfpos).mp hceil
    · intro _ _; simp
    · intro x _ _ _ _ hbad
      exact False.elim (hbad (toyGood x))
  have hret : ∀ n l, retry p guard (actual pub priv encode error) n l = PMF.pure () := by
    intro n
    induction n with
    | zero => intro l; rfl
    | succ n _ =>
      intro l
      simp [retry, guard, actual, terminal, realTape, encode, bind_const]
  have hrows : ∀ n xs, rows ((uniformOfFintype F).map some) finish n xs = PMF.pure () := by
    intro n
    induction n with
    | zero => intro xs; rfl
    | succ n ih =>
      intro xs
      simp [rows, ih, bind_const]
  exact transcript pub priv encode error (U := U256) (f := f5) (Q := 2^96)
    hu256 hf5 le_rfl decodeF p guard
    (fun _ _ _ => ⟨Submodule.zero_mem _, toyBlocks_pass⟩)
    hpub real sim 0 0 (by rw [Nat.cast_zero, add_zero]; unfold cap; positivity)
    (8 * 3072) (by norm_num) finish
    ((Close.same _).mono (by unfold tail; positivity))
    (by rw [hrows, hret])
    ((Close.same _).mono (by positivity))
    k

/-! ### Probe 2: Degenerate / vacuous instantiation of `V2.ZK.transcript`

With an always-rejecting `guard`, `O = 0` (which does NOT satisfy `O.Pass`),
arbitrary `priv` (with `offset` NOT in `range trace`), and `real = sim = PMF.pure ()`,
`V2.ZK.transcript` still succeeds at `Q = 2^96`.
-/

private def zeroBlocks : Blocks F := ⟨0, 0, 0⟩
private def zeroPublic : Public M F := ⟨0, zeroBlocks, 0⟩
private def badPrivate : Private zeroPublic where
  offset := fun _ _ => 1
  batch := fun _ => fun _ => 1
  linear := fun _ => 0
  constant := fun _ => fun _ => 1

theorem zeroBlocks_not_pass : ¬ zeroBlocks.Pass := by
  intro ⟨h1, _⟩
  have hsp : range zeroBlocks.spare = ⊥ := range_zero
  have hr : range zeroBlocks.random = ⊥ := by
    rw [Blocks.random, range_coprod, show zeroBlocks.spare = 0 from rfl,
      show zeroBlocks.selected = 0 from rfl, range_zero, range_zero, sup_bot_eq]
  rw [hsp, hr, finrank_bot] at h1
  omega

theorem degenerate_guard_satisfies_transcript :
    ∀ k : Unit → PMF Bool,
      |yes ((PMF.pure ()).bind k) - yes ((PMF.pure ()).bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  intro k
  let p : PMF Unit := PMF.pure ()
  let guard : Unit → Unit ⊕ Option Unit := fun _ => .inl ()
  let pub : Unit → Public M F := fun _ => zeroPublic
  let priv : ∀ t, Private (pub t) := fun _ => badPrivate
  let encode : List Unit → Unit → Decode M F Unit := fun _ _ _ _ => PMF.pure ()
  let error : List Unit → Bool → PMF Unit := fun _ _ => PMF.pure ()
  let finish : List (Option F) → PMF Unit := fun _ => PMF.pure ()
  have hrows : ∀ (q : PMF (Option F)) n xs, rows q finish n xs = PMF.pure () := by
    intro q n
    induction n with
    | zero => intro xs; rfl
    | succ n ih => intro xs; simp [rows, ih, bind_const]
  have hret : ∀ (f : List Unit → Option (Option Unit) → PMF Unit) n l,
      (∀ rs, f rs none = PMF.pure ()) → retry p guard f n l = PMF.pure () := by
    intro f n
    induction n with
    | zero => intro l hf; exact hf l
    | succ n ih => intro l hf; simp [retry, p, guard, ih _ hf]
  exact transcript pub priv encode error (U := U256) (f := f5) (Q := 2^96)
    hu256 hf5 le_rfl decodeF p guard
    (fun _ _ h => by simp [guard] at h)
    (by
      have ha : 0 ≤ atom U256 f5 := by unfold atom; positivity
      simp [avg, publicationLoss, guard]
      linarith)
    (PMF.pure ()) (PMF.pure ()) 0 0 (by rw [Nat.cast_zero, add_zero]; unfold cap; positivity)
    (8 * 3072) (by norm_num) finish
    (by rw [hrows]; exact (Close.same _).mono (by unfold tail; positivity))
    (by rw [hrows, hret _ 8 [] (fun _ => rfl)])
    (by rw [hret _ 8 [] (fun _ => rfl)]; exact (Close.same _).mono (by positivity))
    k

#print axioms toyBlocks_pass
#print axioms toyGood
#print axioms toy_satisfiable_with_publication_bound
#print axioms zeroBlocks_not_pass
#print axioms degenerate_guard_satisfies_transcript
end V2.Referee.ZK
