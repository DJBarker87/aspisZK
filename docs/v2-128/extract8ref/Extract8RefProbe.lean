import extract8.Excess
import extract8.Family
import extract8.Joint
import extract8.Figures

/-!
# Independent adversarial referee probe for `EXTRACT8.md`

Checks:
1. `Separates` is refuted by any two distinct `GoodKey` vectors in the same
   6-limb prefix fiber that yield unlisted exact-match prefixes in the same slot.
2. On `Selection.output id` (with empty ideal guesser, `h = k = 1`), `Local` fails
   and `excess = (p^10 - p^4 - 1) / p^10 = 1 - Extract8.loss 1 1` exactly.
3. On `Selection.output (Selection.select S d)` (`d ∈ S`, `0 ∉ S`, `S.card ≥ 1`),
   `excess = (S.card - 1) / p^6` exactly, and `Local` fails whenever `S.card ≥ 2`.
4. Even strictly non-matching candidates (`a ≠ x_j[0..5]`, `b ≠ y_j[0..5]`) refute
   `Separates` whenever their shifted differences collide.
5. `Selection.game` / `Selection.reader` act purely on the abstract `Batch`
   interface: empty oracle log, empty disclosures, direct witness encoding in
   `initialView`, and non-cryptographic `accept` / `extract` ignoring `tr`.
6. `V2Model.B3.Joint3.operational` (used by `Extract8.joint`) still equals
   `Pin3.runBatch`'s `OpCost.total`, excluding `memWrite` and `publicBytes` serialisation.
-/

noncomputable section
namespace Extract8RefProbe
open V2Model V2Model.FG V2Model.FG.Routed V2Model.FG.Chain V2Model.Redirect3
open V2Model.B3 V2Model.B3.Hist V2Model.B3.Joint3 V2Model.Extract7 V2Model.Extract8
open V2.Redirect V2.Redirect2 V2.Campaign V2.SimSound3 V2.ZK3 V2.Cost2 V2.Sound.RO
open V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- Characterisation of `x - pad j (projKeys x j) = y - pad j (projKeys y j)`:
all other accounts agree, and the last four limbs of account `j` agree. -/
theorem suffix_eq_iff {h : ℕ} (j : Fin h) (x y : Keys h) :
    x - pad j (projKeys x j) = y - pad j (projKeys y j) ↔
      (∀ j', j' ≠ j → x j' = y j') ∧ (∀ l : Fin 10, 6 ≤ l.val → x j l = y j l) := by
  constructor
  · intro eq
    constructor
    · intro j' hj'
      funext l
      have h1 := congrFun (congrFun eq j') l
      simpa [pad, hj'] using h1
    · intro l hl
      have h1 := congrFun (congrFun eq j) l
      have hlt : ¬ l.val < 6 := by omega
      simpa [pad, hlt] using h1
  · rintro ⟨hother, htail⟩
    funext j' l
    rw [Pi.sub_apply, Pi.sub_apply]
    by_cases hj : j' = j
    · subst j'
      by_cases hl : l.val < 6
      · simp [pad, hl]
        change x j l - x j ⟨l.val, by omega⟩ = y j l - y j ⟨l.val, by omega⟩
        simp
      · have h6 : 6 ≤ l.val := by omega
        simp [pad, hl, htail l h6]
    · simp [pad, hj, hother j' hj]

/-- 1. Any two distinct `GoodKey` vectors in the same 6-limb prefix fiber yielding
unlisted exact-match candidates in the same slot refute `Separates`. -/
theorem probe_separates_refuted_by_exact_match
    {O : Type} {h n r k m : ℕ} {c : Reader m h O}
    (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (out : Sample h n r → Answers k)
    (w : Live.Tape n r) (i : Fin k) (j : Fin h) (x y : Keys h)
    (hxy : x ≠ y) (hx_good : GoodKey x) (hy_good : GoodKey y)
    (hx_cand : candidates (out (x, w)) i = some (projKeys x j))
    (hy_cand : candidates (out (y, w)) i = some (projKeys y j))
    (hx_miss : ¬ ∀ π : Oracle, ∃ l, (draw path guess (π, projKeys x)).2 l = some (projKeys x j))
    (hy_miss : ¬ ∀ π : Oracle, ∃ l, (draw path guess (π, projKeys y)).2 l = some (projKeys y j))
    (hother : ∀ j', j' ≠ j → x j' = y j')
    (htail : ∀ l : Fin 10, 6 ≤ l.val → x j l = y j l) :
    ¬ Separates (unlisted path guess out w) := by
  intro sep
  exact hxy (sep i j x y (projKeys x j) (projKeys y j)
    ⟨hx_good, hx_cand, hx_miss⟩ ⟨hy_good, hy_cand, hy_miss⟩
    ((suffix_eq_iff j x y).mpr ⟨hother, htail⟩))

/-- Extract the 4-limb suffix (limbs 6..9) of account 0 in `Keys 1`. -/
private def tail4 (x : Keys 1) : Fin 4 → V2.Sound.M :=
  fun i => x 0 ⟨i.val + 6, by omega⟩

private theorem tail4_eq_iff_suffix_eq (x y : Keys 1) :
    tail4 x = tail4 y ↔ x - pad 0 (projKeys x 0) = y - pad 0 (projKeys y 0) := by
  rw [suffix_eq_iff]
  constructor
  · intro ht
    refine ⟨fun j' hj' => (hj' (Subsingleton.elim j' 0)).elim, fun l hl => ?_⟩
    have := congrFun ht ⟨l.val - 6, by omega⟩
    have heq : (⟨l.val - 6 + 6, by omega⟩ : Fin 10) = l := by
      apply Fin.ext; dsimp only; omega
    simpa [tail4, heq] using this
  · rintro ⟨_, hl⟩
    funext i
    exact hl ⟨i.val + 6, by omega⟩ (by show 6 ≤ i.val + 6; omega)

/-- Count non-minimum elements in a family of disjoint nonempty fibres indexed by `B`:
for any `S : Finset A` and `f : A → B`, the number of `x ∈ S` that have an earlier
element `y ∈ S` (under an equivalence `e : A ≃ Fin N`) with `f y = f x` equals
`S.card - (S.image f).card`. -/
private theorem card_dup_in_fibres {A B : Type} [Fintype A] [DecidableEq B] {N : ℕ}
    (S : Finset A) (f : A → B) (e : A ≃ Fin N) :
    (S.filter fun x => ∃ y ∈ S, f y = f x ∧ e y < e x).card =
      S.card - (S.image f).card := by
  let minOf (b : B) (hb : b ∈ S.image f) : A :=
    Classical.choose (Finset.exists_min_image (S.filter fun x => f x = b) e (by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩))
  have minOf_mem (b : B) (hb : b ∈ S.image f) :
      minOf b hb ∈ S ∧ f (minOf b hb) = b ∧
      ∀ y ∈ S, f y = b → e (minOf b hb) ≤ e y := by
    have spec := Classical.choose_spec (Finset.exists_min_image (S.filter fun x => f x = b) e (by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩))
    have hm := Finset.mem_filter.mp spec.1
    exact ⟨hm.1, hm.2, fun y hy hf => spec.2 y (Finset.mem_filter.mpr ⟨hy, hf⟩)⟩
  let kept : Finset A := S.filter fun x => ¬ ∃ y ∈ S, f y = f x ∧ e y < e x
  have kept_card : kept.card = (S.image f).card := by
    apply Finset.card_bij (fun x _ => f x)
    · intro x hx
      exact Finset.mem_image_of_mem f (Finset.mem_filter.mp hx).1
    · intro x₁ hx₁ x₂ hx₂ hf
      have m1 := Finset.mem_filter.mp hx₁
      have m2 := Finset.mem_filter.mp hx₂
      rcases lt_trichotomy (e x₁) (e x₂) with lt | eq | gt
      · exact (m2.2 ⟨x₁, m1.1, hf, lt⟩).elim
      · exact e.injective eq
      · exact (m1.2 ⟨x₂, m2.1, hf.symm, gt⟩).elim
    · intro b hb
      refine ⟨minOf b hb, ?_, (minOf_mem b hb).2.1⟩
      obtain ⟨hmS, hmf, hmle⟩ := minOf_mem b hb
      refine Finset.mem_filter.mpr ⟨hmS, ?_⟩
      rintro ⟨y, hyS, hyf, hylt⟩
      exact hylt.not_ge (hmle y hyS (hyf.trans hmf))
  have part := Finset.card_filter_add_card_filter_not (s := S)
    (p := fun x => ∃ y ∈ S, f y = f x ∧ e y < e x)
  change (S.filter _).card + kept.card = S.card at part
  omega

private theorem card_keys1 : Fintype.card (Keys 1) = V2.Sound.p ^ 10 := by
  change Fintype.card (Fin 1 → Fin 10 → V2.Sound.M) = V2.Sound.p ^ 10
  simp [V2.Sound.p]

private theorem card_tail4 : Fintype.card (Fin 4 → V2.Sound.M) = V2.Sound.p ^ 4 := by
  simp [V2.Sound.p]

private theorem empty_guess_unlisted {O : Type} {m : ℕ} {c : Reader m 1 O}
    (path : Plan c) (f : V2.Redirect2.Key → V2.Redirect2.Key)
    (w : Live.Tape 0 0) (x : Keys 1) (i : Fin 1) (a : Tail) :
    unlisted path (fun _ _ _ => none) (Selection.output f) w x i a ↔
      GoodKey x ∧ a = D1.part (f (x 0)) := by
  have he := congrArg (Option.map D1.part) (Selection.correct f (x, w) i).2.2.2
  rw [Option.map_map] at he
  have hcand : candidates (Selection.output f (x, w)) i = some (D1.part (f (x 0))) := he
  constructor
  · rintro ⟨hg, hc, _⟩
    exact ⟨hg, Option.some.inj (hc.symm.trans hcand)⟩
  · rintro ⟨hg, rfl⟩
    refine ⟨hg, hcand, ?_⟩
    intro hall
    obtain ⟨l, hl⟩ := hall (Equiv.refl _)
    simp [V2Model.FG.Routed.draw] at hl

private def goodKeys1 : Finset (Keys 1) := Finset.univ.filter GoodKey
private theorem mem_goodKeys1 (x : Keys 1) : x ∈ goodKeys1 ↔ GoodKey x := by
  unfold goodKeys1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def inSSet (S : Finset Tail) : Finset (Keys 1) :=
  Finset.univ.filter fun x => projKeys x 0 ∈ S
private theorem mem_inSSet (S : Finset Tail) (x : Keys 1) :
    x ∈ inSSet S ↔ projKeys x 0 ∈ S := by
  unfold inSSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_goodKeys1 : goodKeys1.card = V2.Sound.p ^ 10 - 1 := by
  let z0 : Keys 1 := fun _ => zeroDigest24
  have hzero : (Finset.univ.filter fun x : Keys 1 => ¬ GoodKey x) = {z0} := by
    ext x
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro h
      unfold GoodKey at h
      push Not at h
      obtain ⟨j, hj⟩ := h
      funext j'
      rw [Subsingleton.elim j' j, hj]
    · intro hx hg
      rw [hx] at hg
      exact hg 0 rfl
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Keys 1)))
    (p := (GoodKey : Keys 1 → Prop))
  rw [hzero, Finset.card_singleton, Finset.card_univ, card_keys1] at hpart
  unfold goodKeys1
  omega

attribute [local irreducible] goodKeys1 inSSet

/-- 2. On `Selection.output id` (with empty ideal guesser, `h = k = 1`),
`Local` fails and `excess = (p^10 - p^4 - 1) / p^10 = 1 - Extract8.loss 1 1` exactly. -/
theorem probe_exact_match_excess_equals_one_minus_loss
    {O : Type} {m : ℕ} {c : Reader m 1 O} (path : Plan c) :
    let guess : Ideal.Guess (PubView m 1) O Tail 1 := fun _ _ _ => none
    let out := Selection.output id
    ¬ Local path guess out ∧
    excess path guess out =
      ((V2.Sound.p : ℝ)^10 - (V2.Sound.p : ℝ)^4 - 1) / (V2.Sound.p : ℝ)^10 ∧
    Extract8.loss 1 1 + excess path guess out = 1 := by
  intro guess out
  let e := Fintype.equivFin (Keys 1)
  have memS := mem_goodKeys1
  let S := goodKeys1
  have hdup (z : Sample 1 0 0) :
      duplicate path guess out z ↔
        z.1 ∈ S ∧ ∃ y ∈ S, tail4 y = tail4 z.1 ∧ e y < e z.1 := by
    constructor
    · rintro ⟨i, j, a, y, b, hx, hy, eq, lt⟩
      rw [Subsingleton.elim j 0] at eq
      obtain ⟨hxg, ha⟩ := (empty_guess_unlisted path id z.2 z.1 i a).mp hx
      obtain ⟨hyg, hb⟩ := (empty_guess_unlisted path id z.2 y i b).mp hy
      rw [ha, hb] at eq
      have ht := (tail4_eq_iff_suffix_eq z.1 y).mpr eq
      exact ⟨(memS z.1).mpr hxg, y, (memS y).mpr hyg, ht.symm, lt⟩
    · rintro ⟨hxz, y, hyz, ht, lt⟩
      have hxg := (memS z.1).mp hxz
      have hyg := (memS y).mp hyz
      exact ⟨0, 0, projKeys z.1 0, y, projKeys y 0,
        (empty_guess_unlisted path id z.2 z.1 0 _).mpr ⟨hxg, rfl⟩,
        (empty_guess_unlisted path id z.2 y 0 _).mpr ⟨hyg, rfl⟩,
        (tail4_eq_iff_suffix_eq z.1 y).mp ht.symm, lt⟩
  have hS_card : S.card = V2.Sound.p ^ 10 - 1 := card_goodKeys1
  have himg : S.image tail4 = Finset.univ := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    let x : Keys 1 := fun _ l =>
      if h : l.val < 6 then (if l.val = 0 then 1 else 0) else t ⟨l.val - 6, by omega⟩
    refine ⟨x, (memS x).mpr ?_, ?_⟩
    · intro j hj
      have h0 := congrFun hj ⟨0, by decide⟩
      simp [x, zeroDigest24] at h0
      exact (by decide : (1 : V2.Sound.M) ≠ 0) h0
    · funext i
      have hi : ¬ i.val + 6 < 6 := by omega
      change x 0 ⟨i.val + 6, by omega⟩ = t i
      dsimp only [x]
      rw [dite_eq_right hi]
      exact congrArg t (Fin.ext (by dsimp only; omega))
  have hcard_dup : (S.filter fun x => ∃ y ∈ S, tail4 y = tail4 x ∧ e y < e x).card =
      V2.Sound.p ^ 10 - V2.Sound.p ^ 4 - 1 := by
    rw [card_dup_in_fibres S tail4 e, hS_card, himg, Finset.card_univ, card_tail4]
    omega
  have hexcess : excess path guess out =
      ((V2.Sound.p : ℝ)^10 - (V2.Sound.p : ℝ)^4 - 1) / (V2.Sound.p : ℝ)^10 := by
    let D : Keys 1 → Prop := fun x => x ∈ S ∧ ∃ y ∈ S, tail4 y = tail4 x ∧ e y < e x
    have heq_ev : duplicate path guess out = fun z : Sample 1 0 0 => D z.1 := by
      funext z; exact propext (hdup z)
    unfold excess
    rw [heq_ev]
    unfold Live.simTapeJoint
    rw [Selection.forget]
    have law := (yes_map_bool_eq_chance D).trans (prob_eq_chance D).symm
    rw [V2.Sound.prob, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at law
    have hev : V2.Sound.event D = S.filter fun x => ∃ y ∈ S, tail4 y = tail4 x ∧ e y < e x := by
      ext x; simp [V2.Sound.event, D]
    have law' : mass (Extract7.keys 1) D =
        ((S.filter fun x => ∃ y ∈ S, tail4 y = tail4 x ∧ e y < e x).card : ℝ) /
        (Fintype.card (Keys 1) : ℝ) := by
      unfold V2.Campaign.mass Extract7.keys
      rw [hev] at law
      exact law
    rw [law', hcard_dup, card_keys1]
    have hp10 : V2.Sound.p ^ 4 + 1 ≤ V2.Sound.p ^ 10 := by norm_num [V2.Sound.p]
    have hcast : ((V2.Sound.p ^ 10 - V2.Sound.p ^ 4 - 1 : ℕ) : ℝ) =
        (V2.Sound.p : ℝ)^10 - (V2.Sound.p : ℝ)^4 - 1 := by
      have : V2.Sound.p ^ 10 - V2.Sound.p ^ 4 - 1 = V2.Sound.p ^ 10 - (V2.Sound.p ^ 4 + 1) := by omega
      rw [this, Nat.cast_sub hp10, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      ring
    rw [hcast, Nat.cast_pow]
  have hnot_local : ¬ Local path guess out := by
    intro hloc
    obtain ⟨w, hw⟩ := PMF.support_nonempty (simWorldLaw v2EquivF_comp 0 0)
    let x : Keys 1 := fun _ l => if l.val = 0 then 1 else 0
    let y : Keys 1 := fun _ l => if l.val = 0 then 2 else 0
    have hne : x ≠ y := by
      intro h
      have := congrFun (congrFun h 0) ⟨0, by decide⟩
      simp [x, y] at this
      exact (by decide : (1 : V2.Sound.M) ≠ 2) this
    have hx_g : GoodKey x := fun j hj => by
      have := congrFun hj ⟨0, by decide⟩; simp [x, zeroDigest24] at this
      exact (by decide : (1 : V2.Sound.M) ≠ 0) this
    have hy_g : GoodKey y := fun j hj => by
      have := congrFun hj ⟨0, by decide⟩; simp [y, zeroDigest24] at this
      exact (by decide : (2 : V2.Sound.M) ≠ 0) this
    have sep := hloc w hw 0 0 x y (projKeys x 0) (projKeys y 0)
      ((empty_guess_unlisted path id w x 0 _).mpr ⟨hx_g, rfl⟩)
      ((empty_guess_unlisted path id w y 0 _).mpr ⟨hy_g, rfl⟩)
      ((suffix_eq_iff 0 x y).mpr
        ⟨fun j' hj' => (hj' (Subsingleton.elim j' 0)).elim,
         fun l hl => by
           have h0 : l.val ≠ 0 := by omega
           dsimp only [x, y]
           rw [ite_eq_right h0, ite_eq_right h0]⟩)
    exact hne sep
  refine ⟨hnot_local, hexcess, ?_⟩
  rw [hexcess]
  unfold Extract8.loss
  have hp : (V2.Sound.p : ℝ) ≠ 0 := by norm_num [V2.Sound.p]
  field_simp [hp]
  push_cast
  ring

/-- 3. On `Selection.output (Selection.select S d)` (`d ∈ S`, `0 ∉ S`, `S.card ≥ 1`),
`excess = (S.card - 1) / p^6` exactly, and `Local` fails whenever `S.card ≥ 2`. -/
theorem probe_select_excess_exact
    {O : Type} {m : ℕ} {c : Reader m 1 O} (path : Plan c)
    (S : Finset Tail) (d : Tail) (hd : d ∈ S) (h0 : (0 : Tail) ∉ S) :
    let guess : Ideal.Guess (PubView m 1) O Tail 1 := fun _ _ _ => none
    let out := Selection.output (Selection.select S d)
    excess path guess out = ((S.card - 1 : ℕ) : ℝ) / (V2.Sound.p : ℝ)^6 ∧
    (2 ≤ S.card → ¬ Local path guess out) := by
  intro guess out
  have p_pad (u : Tail) : D1.part (pad (h := 1) 0 u 0) = u := part_pad (h := 1) 0 u
  have hsel_part (x : Keys 1) :
      D1.part (Selection.select S d (x 0)) = if projKeys x 0 ∈ S then projKeys x 0 else d := by
    change D1.part (pad (h := 1) 0 (if D1.part (x 0) ∈ S then D1.part (x 0) else d) 0) = _
    rw [p_pad]
    rfl
  have good_of_mem (x : Keys 1) (hx : projKeys x 0 ∈ S) : GoodKey x := by
    intro j hj
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have : projKeys x 0 = 0 := by
      funext l
      change x 0 ⟨l.val, by omega⟩ = 0
      rw [hj]; rfl
    exact h0 (this ▸ hx)
  let e := Fintype.equivFin (Keys 1)
  let inS : Finset (Keys 1) := inSSet S
  have memInS := mem_inSSet S
  have hdup (z : Sample 1 0 0) :
      duplicate path guess out z ↔
        z.1 ∈ inS ∧ ∃ y ∈ inS, tail4 y = tail4 z.1 ∧ e y < e z.1 := by
    constructor
    · rintro ⟨i, j, a, y, b, hx, hy, eq, lt⟩
      rw [Subsingleton.elim j 0] at eq
      obtain ⟨_, ha⟩ := (empty_guess_unlisted path (Selection.select S d) z.2 z.1 i a).mp hx
      obtain ⟨_, hb⟩ := (empty_guess_unlisted path (Selection.select S d) z.2 y i b).mp hy
      rw [ha, hb, hsel_part, hsel_part] at eq
      by_cases hxz : projKeys z.1 0 ∈ S
      · by_cases hyz : projKeys y 0 ∈ S
        · rw [ite_eq_left hxz, ite_eq_left hyz] at eq
          exact ⟨(memInS z.1).mpr hxz, y, (memInS y).mpr hyz,
            ((tail4_eq_iff_suffix_eq z.1 y).mpr eq).symm, lt⟩
        · rw [ite_eq_left hxz, ite_eq_right hyz] at eq
          have h0eq := congrFun (congrArg (fun u => projKeys u) eq) 0
          simp only [map_sub, Pi.sub_apply, part_pad, sub_self] at h0eq
          exact (hyz ((sub_eq_zero.mp h0eq.symm) ▸ hd)).elim
      · by_cases hyz : projKeys y 0 ∈ S
        · rw [ite_eq_right hxz, ite_eq_left hyz] at eq
          have h0eq := congrFun (congrArg (fun u => projKeys u) eq) 0
          simp only [map_sub, Pi.sub_apply, part_pad, sub_self] at h0eq
          exact (hxz ((sub_eq_zero.mp h0eq) ▸ hd)).elim
        · rw [ite_eq_right hxz, ite_eq_right hyz] at eq
          exact (lt.ne (congrArg e (sub_left_injective eq)).symm).elim
    · rintro ⟨hxz, y, hyz, ht, lt⟩
      have hxS : projKeys z.1 0 ∈ S := (memInS z.1).mp hxz
      have hyS : projKeys y 0 ∈ S := (memInS y).mp hyz
      refine ⟨0, 0, projKeys z.1 0, y, projKeys y 0, ?_, ?_,
        (tail4_eq_iff_suffix_eq z.1 y).mp ht.symm, lt⟩
      · exact (empty_guess_unlisted path (Selection.select S d) z.2 z.1 0 _).mpr
          ⟨good_of_mem z.1 hxS, by rw [hsel_part, ite_eq_left hxS]⟩
      · exact (empty_guess_unlisted path (Selection.select S d) z.2 y 0 _).mpr
          ⟨good_of_mem y hyS, by rw [hsel_part, ite_eq_left hyS]⟩
  have hinS_card : inS.card = S.card * V2.Sound.p ^ 4 := by
    let mk (a : Tail) (t : Fin 4 → V2.Sound.M) : Keys 1 :=
      fun _ l => if h : l.val < 6 then a ⟨l.val, h⟩ else t ⟨l.val - 6, by omega⟩
    let eqv : (S × (Fin 4 → V2.Sound.M)) ≃ inS :=
      { toFun := fun ⟨a, t⟩ =>
          ⟨mk a.val t, by
            refine (memInS _).mpr ?_
            have : projKeys (mk a.val t) 0 = a.val := by
              funext l
              change (if h : l.val < 6 then a.val ⟨l.val, h⟩ else _) = a.val l
              rw [dite_eq_left l.isLt]
            rw [this]; exact a.property⟩
        invFun := fun x =>
          (⟨projKeys x.val 0, (memInS x.val).mp x.property⟩, tail4 x.val)
        left_inv := by
          rintro ⟨⟨a, ha⟩, t⟩
          ext l
          · change (if h : l.val < 6 then a ⟨l.val, h⟩ else _) = a l
            rw [dite_eq_left l.isLt]
          · have hi : ¬ l.val + 6 < 6 := by omega
            change (if h : l.val + 6 < 6 then a ⟨l.val + 6, h⟩ else t ⟨l.val + 6 - 6, by omega⟩) = t l
            rw [dite_eq_right hi]
            exact congrArg t (Fin.ext (by dsimp only; omega))
        right_inv := by
          intro x
          apply Subtype.ext
          funext j l
          rw [Subsingleton.elim j 0]
          by_cases hl : l.val < 6
          · change (if h : l.val < 6 then x.val 0 ⟨l.val, by omega⟩ else _) = x.val 0 l
            rw [dite_eq_left hl]
          · change (if h : l.val < 6 then _ else x.val 0 ⟨l.val - 6 + 6, by omega⟩) = x.val 0 l
            rw [dite_eq_right hl]
            exact congrArg (x.val 0) (Fin.ext (by dsimp only; omega)) }
    have := Fintype.card_congr eqv
    simpa [Fintype.card_prod, card_tail4] using this.symm
  have himg : inS.image tail4 = Finset.univ := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, iff_true]
    let x : Keys 1 := fun _ l => if h : l.val < 6 then d ⟨l.val, h⟩ else t ⟨l.val - 6, by omega⟩
    refine ⟨x, (memInS x).mpr ?_, ?_⟩
    · have : projKeys x 0 = d := by
        funext l
        change (if h : l.val < 6 then d ⟨l.val, h⟩ else _) = d l
        rw [dite_eq_left l.isLt]
      rw [this]; exact hd
    · funext i
      have hi : ¬ i.val + 6 < 6 := by omega
      change x 0 ⟨i.val + 6, by omega⟩ = t i
      dsimp only [x]
      rw [dite_eq_right hi]
      exact congrArg t (Fin.ext (by dsimp only; omega))
  have hdup_card : (inS.filter fun x => ∃ y ∈ inS, tail4 y = tail4 x ∧ e y < e x).card =
      (S.card - 1) * V2.Sound.p ^ 4 := by
    rw [card_dup_in_fibres inS tail4 e, hinS_card, himg, Finset.card_univ, card_tail4]
    rw [Nat.sub_mul, one_mul]
  constructor
  · let D : Keys 1 → Prop := fun x => x ∈ inS ∧ ∃ y ∈ inS, tail4 y = tail4 x ∧ e y < e x
    have heq_ev : duplicate path guess out = fun z : Sample 1 0 0 => D z.1 := by
      funext z; exact propext (hdup z)
    unfold excess
    rw [heq_ev]
    unfold Live.simTapeJoint
    rw [Selection.forget]
    have law := (yes_map_bool_eq_chance D).trans (prob_eq_chance D).symm
    rw [V2.Sound.prob, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at law
    have hev : V2.Sound.event D = inS.filter fun x => ∃ y ∈ inS, tail4 y = tail4 x ∧ e y < e x := by
      ext x; simp [V2.Sound.event, D]
    have law' : mass (Extract7.keys 1) D =
        ((inS.filter fun x => ∃ y ∈ inS, tail4 y = tail4 x ∧ e y < e x).card : ℝ) /
        (Fintype.card (Keys 1) : ℝ) := by
      unfold V2.Campaign.mass Extract7.keys
      rw [hev] at law
      exact law
    rw [law', hdup_card, card_keys1, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    have hp : (V2.Sound.p : ℝ) ≠ 0 := by norm_num [V2.Sound.p]
    field_simp [hp]
  · intro h2 hloc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨w, hw⟩ := PMF.support_nonempty (simWorldLaw v2EquivF_comp 0 0)
    let x : Keys 1 := pad 0 a
    let y : Keys 1 := pad 0 b
    have hpx : projKeys x 0 = a := part_pad 0 a
    have hpy : projKeys y 0 = b := part_pad 0 b
    have hne : x ≠ y := fun h => hab (by rw [← hpx, ← hpy, h])
    have sep := hloc w hw 0 0 x y a b
      ((empty_guess_unlisted path (Selection.select S d) w x 0 a).mpr
        ⟨good_of_mem x (hpx ▸ ha), by rw [hsel_part, hpx, ite_eq_left ha]⟩)
      ((empty_guess_unlisted path (Selection.select S d) w y 0 b).mpr
        ⟨good_of_mem y (hpy ▸ hb), by rw [hsel_part, hpy, ite_eq_left hb]⟩)
      (by
        rw [← hpx, ← hpy]
        apply (tail4_eq_iff_suffix_eq x y).mp
        funext i
        have hi : ¬ i.val + 6 < 6 := by omega
        have hx0 : tail4 x i = 0 := by
          change (if (0 : Fin 1) = 0 then if h : i.val + 6 < 6 then a ⟨i.val + 6, h⟩ else 0 else 0) = 0
          rw [ite_eq_left rfl, dite_eq_right hi]
        have hy0 : tail4 y i = 0 := by
          change (if (0 : Fin 1) = 0 then if h : i.val + 6 < 6 then b ⟨i.val + 6, h⟩ else 0 else 0) = 0
          rw [ite_eq_left rfl, dite_eq_right hi]
        exact hx0.trans hy0.symm)
    exact hne sep

/-- 4. Even strictly non-matching candidates (`a ≠ projKeys x j`, `b ≠ projKeys y j`)
refute `Separates` whenever `x_j[0..5] - a = y_j[0..5] - b` with `x ≠ y`. -/
theorem probe_nonmatch_collision_refutes_separates
    {O : Type} {h n r k m : ℕ} {c : Reader m h O}
    (path : Plan c) (guess : Ideal.Guess (PubView m h) O Tail k)
    (out : Sample h n r → Answers k)
    (w : Live.Tape n r) (i : Fin k) (j : Fin h) (x y : Keys h) (offset : Tail)
    (hxy : x ≠ y) (hx_good : GoodKey x) (hy_good : GoodKey y)
    (hoff : offset ≠ 0)
    (hx_cand : candidates (out (x, w)) i = some (projKeys x j - offset))
    (hy_cand : candidates (out (y, w)) i = some (projKeys y j - offset))
    (hx_miss : ¬ ∀ π : Oracle, ∃ l, (draw path guess (π, projKeys x)).2 l = some (projKeys x j - offset))
    (hy_miss : ¬ ∀ π : Oracle, ∃ l, (draw path guess (π, projKeys y)).2 l = some (projKeys y j - offset))
    (hother : ∀ j', j' ≠ j → x j' = y j')
    (htail : ∀ l : Fin 10, 6 ≤ l.val → x j l = y j l) :
    (projKeys x j - offset ≠ projKeys x j) ∧
    (projKeys y j - offset ≠ projKeys y j) ∧
    ¬ Separates (unlisted path guess out w) := by
  refine ⟨fun e => hoff (sub_eq_self.mp e), fun e => hoff (sub_eq_self.mp e), fun sep => ?_⟩
  have hdiff : x - pad j (projKeys x j - offset) = y - pad j (projKeys y j - offset) := by
    rw [map_sub, map_sub]
    have hs := (suffix_eq_iff j x y).mpr ⟨hother, htail⟩
    calc
      x - (pad j (projKeys x j) - pad j offset) = (x - pad j (projKeys x j)) + pad j offset := by abel
      _ = (y - pad j (projKeys y j)) + pad j offset := by rw [hs]
      _ = y - (pad j (projKeys y j) - pad j offset) := by abel
  exact hxy (sep i j x y _ _ ⟨hx_good, hx_cand, hx_miss⟩ ⟨hy_good, hy_cand, hy_miss⟩ hdiff)

/-- 5. `Selection.game` / `Selection.reader` operate purely on the abstract `Batch`
interface: empty oracle log, empty disclosures, witness label in `initialView`, and
non-cryptographic `accept` / `extract` ignoring the trace. -/
theorem probe_selection_is_abstract_interface
    (f : V2.Redirect2.Key → V2.Redirect2.Key)
    (b : Live.Plan Empty Unit 0 0 1) (w : Live.Tape 0 0)
    (x : Keys 1) (tr : V2.Sound.RO.Exchange.Trace) (a : Offer) (i : Fin 1) :
    (Selection.reader f).observe b w = ([], []) ∧
    ((Selection.game f).accept tr a ↔ ∃ key, a = Selection.named key) ∧
    (Selection.game f).initialView x = Selection.named (f (x 0)) ∧
    (Selection.reader f).extract b w i =
      some (Build.wTraceLog (Selection.decode (b.submit ([], []) i))) :=
  ⟨rfl, Iff.rfl, rfl, rfl⟩

/-- 6. `V2Model.B3.Joint3.operational` (used by `Extract8.joint`) still equals
`Pin3.runBatch`'s `OpCost.total`, excluding `memWrite` and `publicBytes` serialisation. -/
theorem probe_extract8_operational_excludes_ext
    {I V : Type} {h n r k : ℕ}
    (g : Redirect3.Game d1 I V h n r k) (P : ReplayLog I V n r k)
    (z : Sample h n r) :
    operational g P z =
      (V2.Campaign.Pin3.runBatch (P.trace (plan g z.1) z.2)
        ((plan g z.1).submit (P.observe (plan g z.1) z.2))).cost.total :=
  rfl

#print axioms suffix_eq_iff
#print axioms probe_separates_refuted_by_exact_match
#print axioms probe_exact_match_excess_equals_one_minus_loss
#print axioms probe_select_excess_exact
#print axioms probe_nonmatch_collision_refutes_separates
#print axioms probe_selection_is_abstract_interface
#print axioms probe_extract8_operational_excludes_ext
end Extract8RefProbe
