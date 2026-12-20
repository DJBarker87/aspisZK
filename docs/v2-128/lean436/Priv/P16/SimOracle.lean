import Priv.P16.SimCore

noncomputable section
namespace V2.SimSound
open PMF V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK V2.ZK.Honest V2.ZK.Hybrid V2.ZK.Hybrid.Lazy V2.ZK.Hybrid.Lazy.Forest
open V2.ZK.Hybrid.Lazy.Forest.Derivation
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended
open V2.ZK.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.ZK.Campaign.Deferred
open V2.ZK.Campaign.Seeded.Online
open V2.ZK.Campaign.Seeded.Online.Wire
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
local instance : NeZero N := ⟨by decide⟩
local instance : NeZero (2 * N - 1) := ⟨by decide⟩

attribute [local irreducible] Wire.nodes stops replies Wire.contents
  V2.ZK.Campaign.Seeded.Online.root txParentsOf decode

/-! ### Part 1: Trace-store, PMF, and `Close` helper lemmas -/

def traceStore (tr : Exchange.Trace) : Store := fun k => tr.lookup k

theorem traceStore_cons_self (tr : Exchange.Trace) (k : Bytes) (v : Digest) :
    traceStore ((k, v) :: tr) k = some v := by
  simp [traceStore, List.lookup]

theorem traceStore_cons_ne (tr : Exchange.Trace) {k k' : Bytes} (v : Digest) (hne : k' ≠ k) :
    traceStore ((k, v) :: tr) k' = traceStore tr k' := by
  have hb : (k' == k) = false := beq_eq_false_iff_ne.mpr hne
  simp [traceStore, List.lookup, hb]

theorem mem_of_lookup_eq_some {k : Bytes} {v : Digest} {tr : Exchange.Trace}
    (h : tr.lookup k = some v) : (k, v) ∈ tr := by
  induction tr with
  | nil => simp [List.lookup] at h
  | cons p rem ih =>
    rcases p with ⟨a, b⟩
    by_cases hka : k = a
    · subst hka
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hb : (k == a) = false := beq_eq_false_iff_ne.mpr hka
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem sum_uniform_toReal {A : Type} [Fintype A] [Nonempty A] :
    ∑ a : A, (uniformOfFintype A a).toReal = 1 := by
  simp only [uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem yes_le_one (p : PMF Bool) : yes p ≤ 1 := by
  unfold yes
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p true)).trans (by simp)

theorem avg_ite_le_chance_add {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (C : ℝ) (hC : 0 ≤ C) :
    avg (uniformOfFintype A) (fun a => if P a then (1 : ℝ) else C) ≤
      chance (uniformOfFintype A) P + C := by
  unfold avg chance
  have hpt : ∀ a : A, (if P a then (1 : ℝ) else C) ≤ (if P a then (1 : ℝ) else 0) + C := by
    intro a; by_cases hp : P a <;> simp [hp, hC]
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal, one_mul]
  exact le_rfl

theorem Close.mixture_bad_le {A V : Type} [Fintype A] [Nonempty A]
    (f g : A → PMF V) (P : A → Prop) (C B : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ a, ¬ P a → Close (f a) (g a) C)
    (hP : chance (uniformOfFintype A) P ≤ B) :
    Close ((uniformOfFintype A).bind f) ((uniformOfFintype A).bind g) (B + C) :=
  (V2.ZK.mixture (uniformOfFintype A) f g (fun a => if P a then (1 : ℝ) else C)
    (fun a => by
      by_cases hp : P a
      · rw [if_pos hp]; exact Close.one _ _
      · rw [if_neg hp]; exact h0 a hp)).mono
    ((avg_ite_le_chance_add P C hC).trans (add_le_add hP le_rfl))

theorem avg_uniform_le_chance_add {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (f : A → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h1 : ∀ a, f a ≤ 1) (h0 : ∀ a, ¬ P a → f a ≤ C) :
    avg (uniformOfFintype A) f ≤ chance (uniformOfFintype A) P + C := by
  unfold avg chance
  have hpt : ∀ a : A, f a ≤ (if P a then (1 : ℝ) else 0) + C := by
    intro a
    by_cases hp : P a
    · rw [if_pos hp]; linarith [h1 a]
    · rw [if_neg hp, zero_add]; exact h0 a hp
  refine (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg).trans ?_
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_uniform_toReal, one_mul]
  apply le_of_eq
  apply congrArg (· + C)
  apply Finset.sum_congr rfl
  intro a _
  by_cases hp : P a <;> simp [hp]

theorem yes_bind_uniform_le_chance_add {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) (f : A → PMF Bool) (C : ℝ) (hC : 0 ≤ C)
    (h0 : ∀ a, ¬ P a → yes (f a) ≤ C) :
    yes ((uniformOfFintype A).bind f) ≤ chance (uniformOfFintype A) P + C := by
  rw [yes_bind]
  exact avg_uniform_le_chance_add P (fun a => yes (f a)) C hC (fun a => yes_le_one (f a)) h0

theorem bind_uniform_equiv {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → PMF V) :
    (uniformOfFintype A).bind (fun a => f (e a)) = (uniformOfFintype B).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem uniform_prod_bind {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (f : A × B → PMF V) :
    (uniformOfFintype A).bind (fun a => (uniformOfFintype B).bind (fun b => f (a, b))) =
      (uniformOfFintype (A × B)).bind f := by
  ext v
  simp only [PMF.bind_apply, tsum_fintype, uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc]

theorem uniform_prod_bind_fst {A B V : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (g : A → PMF V) :
    (uniformOfFintype (A × B)).bind (fun p => g p.1) = (uniformOfFintype A).bind g := by
  rw [← uniform_prod_bind]
  apply congrArg (PMF.bind _)
  funext a
  dsimp only
  exact PMF.bind_const _ _

theorem Close.map {A B : Type} {p q : PMF A} {ε : ℝ} (h : Close p q ε) (f : A → B) :
    Close (p.map f) (q.map f) ε := by
  intro k
  rw [PMF.bind_map, PMF.bind_map]
  exact h (k ∘ f)

theorem Close.bind_right {A B : Type} (μ : PMF A) (f g : A → PMF B) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a ∈ μ.support, Close (f a) (g a) ε) :
    Close (μ.bind f) (μ.bind g) ε := by
  have hone : ∀ (p q : A → PMF B), (∀ a ∈ μ.support, Close (p a) (q a) ε) →
      ∀ k : B → PMF Bool, yes ((μ.bind p).bind k) ≤ yes ((μ.bind q).bind k) + ε := by
    intro p q hpq k
    rw [PMF.bind_bind, PMF.bind_bind]
    have hpt : ∀ a : A, μ a * ((p a).bind k true) ≤
        μ a * ((q a).bind k true) + μ a * ENNReal.ofReal ε := by
      intro a
      by_cases ha : μ a = 0
      · simp [ha]
      · rw [← mul_add]
        apply mul_le_mul_right
        have h1 : yes ((p a).bind k) ≤ yes ((q a).bind k) + ε :=
          sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hpq a ha k)).1
        have hp_nt : (p a).bind k true ≠ ⊤ := ((p a).bind k).apply_ne_top true
        have hq_nt : (q a).bind k true ≠ ⊤ := ((q a).bind k).apply_ne_top true
        rw [← ENNReal.ofReal_toReal hp_nt, ← ENNReal.ofReal_toReal hq_nt,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε]
        exact ENNReal.ofReal_le_ofReal h1
    have htsum : (μ.bind (fun a => (p a).bind k)) true ≤
        (μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε := by
      rw [PMF.bind_apply, PMF.bind_apply]
      calc ∑' a, μ a * ((p a).bind k true)
          ≤ ∑' a, (μ a * ((q a).bind k true) + μ a * ENNReal.ofReal ε) :=
            ENNReal.tsum_le_tsum hpt
        _ = (∑' a, μ a * ((q a).bind k true)) + ∑' a, μ a * ENNReal.ofReal ε :=
            ENNReal.tsum_add
        _ = (∑' a, μ a * ((q a).bind k true)) + (∑' a, μ a) * ENNReal.ofReal ε := by
            rw [ENNReal.tsum_mul_right]
        _ = (∑' a, μ a * ((q a).bind k true)) + ENNReal.ofReal ε := by
            rw [μ.tsum_coe, one_mul]
    unfold yes
    have hnt : ((μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.ofReal_ne_top⟩
    calc ((μ.bind (fun a => (p a).bind k)) true).toReal
        ≤ ((μ.bind (fun a => (q a).bind k)) true + ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono hnt htsum
      _ = ((μ.bind (fun a => (q a).bind k)) true).toReal + (ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
      _ = ((μ.bind (fun a => (q a).bind k)) true).toReal + ε := by
          rw [ENNReal.toReal_ofReal hε]
  intro k
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr (hone f g h k),
    sub_le_iff_le_add'.mpr (hone g f (fun a ha k' => by rw [abs_sub_comm]; exact h a ha k') k)⟩

theorem yes_bind_le {A : Type} (μ : PMF A) (f : A → PMF Bool) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ a ∈ μ.support, yes (f a) ≤ B) :
    yes (μ.bind f) ≤ B := by
  have htsum : (μ.bind f) true ≤ ENNReal.ofReal B := by
    rw [PMF.bind_apply]
    calc ∑' a, μ a * f a true
        ≤ ∑' a, μ a * ENNReal.ofReal B := ENNReal.tsum_le_tsum fun a => by
          by_cases ha : μ a = 0
          · simp [ha]
          · apply mul_le_mul_right
            rw [← ENNReal.ofReal_toReal ((f a).apply_ne_top true)]
            exact ENNReal.ofReal_le_ofReal (h a ha)
      _ = (∑' a, μ a) * ENNReal.ofReal B := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal B := by rw [μ.tsum_coe, one_mul]
  unfold yes
  calc ((μ.bind f) true).toReal
      ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum
    _ = B := ENNReal.toReal_ofReal hB

theorem yes_map_bool_eq_chance {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    yes ((uniformOfFintype A).map (fun a => decide (P a))) = chance (uniformOfFintype A) P := by
  change yes ((uniformOfFintype A).bind (fun a => PMF.pure (decide (P a)))) = _
  rw [yes_bind]
  unfold chance avg
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  by_cases h : P a <;> simp [yes, h]

theorem prob_eq_chance {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    (prob (V2.Sound.event P) : ℝ) = chance (uniformOfFintype A) P := by
  rw [chance_uniform_eq]
  unfold prob V2.Sound.event
  push_cast
  rfl

theorem yes_pure_decide_le {A : Type} (μ : PMF A) (P Q : A → Prop) (h : ∀ a, P a → Q a) :
    yes (μ.map (fun a => decide (P a))) ≤ yes (μ.map (fun a => decide (Q a))) := by
  unfold yes
  apply ENNReal.toReal_mono (PMF.apply_ne_top _ _)
  rw [PMF.map_apply, PMF.map_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases hp : P a
  · simp [hp, h a hp]
  · simp [hp]

theorem yes_map_or_le {A : Type} (μ : PMF A) (P Q : A → Prop) :
    yes (μ.map (fun a => decide (P a ∨ Q a))) ≤
      yes (μ.map (fun a => decide (P a))) + yes (μ.map (fun a => decide (Q a))) := by
  unfold yes
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  apply ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
  rw [PMF.map_apply, PMF.map_apply, PMF.map_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq]

theorem uniform_prod_eq {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] :
    uniformOfFintype (A × B) =
      (uniformOfFintype A).bind fun a => (uniformOfFintype B).map fun b => (a, b) := by
  ext ⟨a, b⟩
  rw [uniformOfFintype_apply, PMF.bind_apply, tsum_fintype]
  simp only [PMF.map_apply, uniformOfFintype_apply]
  rw [Finset.sum_eq_single a]
  · rw [tsum_fintype, Finset.sum_eq_single b]
    · simp only [↓reduceIte, Fintype.card_prod, Nat.cast_mul]
      rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
    · intro b' _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro a' _ hne
    rw [tsum_fintype, Finset.sum_eq_zero]
    · simp
    · intro b' _; simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem uniform_words_succ {k : ℕ} {V : Type} (f : Digest → Words k → PMF V) :
    (uniformOfFintype (Words (k + 1))).bind (fun w => f (w 0) (Fin.tail w)) =
      (uniformOfFintype Digest).bind fun d =>
        (uniformOfFintype (Words k)).bind fun w' => f d w' := by
  let e : Words (k + 1) ≃ Digest × Words k :=
    { toFun := fun w => (w 0, Fin.tail w)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun w => Fin.cons_self_tail w
      right_inv := fun ⟨d, w'⟩ => by
        apply Prod.ext
        · exact @Fin.cons_zero k (fun _ => Digest) d w'
        · exact @Fin.tail_cons k (fun _ => Digest) d w' }
  have h1 : (uniformOfFintype (Words (k + 1))).bind (fun w => f (w 0) (Fin.tail w)) =
      (uniformOfFintype (Digest × Words k)).bind (fun p => f p.1 p.2) :=
    bind_uniform_equiv e (fun p => f p.1 p.2)
  rw [h1, uniform_prod_eq, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext d
  rw [PMF.bind_map]
  rfl

theorem uniform_words_zero {V : Type} (f : Words 0 → PMF V) :
    (uniformOfFintype (Words 0)).bind f = f Fin.elim0 := by
  ext v
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single Fin.elim0]
  · simp [uniformOfFintype_apply]
  · intro w _ hne; exact absurd (Subsingleton.elim w Fin.elim0) hne
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Part 2: `record` wrapper and bottom-up Merkle evaluation -/

def record {I V : Type} : {n r : ℕ} → Client I V n r → Exchange.Trace → List I →
    Client I (Exchange.Trace × List I × V) n r
  | _, _, .done v, tr, qs => .done (v.map fun x => (tr, qs, x))
  | _, _, .ask b k, tr, qs => .ask b fun y => record (k y) ((b, y) :: tr) qs
  | _, _, .pay i k, tr, qs => .pay i fun res => record (k res) tr (i :: qs)

def projectView {I V : Type} (x : Exchange.Trace × List I × V) : Exchange.Trace × List I :=
  (x.1, x.2.1)

/-- Deterministic bottom-up Merkle evaluation given a list of fresh digests `ds`. -/
def evalMerkleDet (val : Fields) (att : Fin 8) :
    List (Fin 3 × Vertex) → AllWords → Exchange.Trace → List Digest →
    AllWords × Exchange.Trace × List Digest
  | [], x, tr, ds => (x, tr, ds)
  | (t, v) :: rem, x, tr, ds =>
    let k := Wire.tree x val (att, t) v
    let d_fresh := ds.headD 0
    let d := (tr.lookup k).getD d_fresh
    let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v))) d
    evalMerkleDet val att rem x' ((k, d) :: tr) ds.tail

/-- Monadic bottom-up Merkle evaluation drawing one fresh uniform digest per vertex. -/
def evalMerklePMF {W : Type} (val : Fields) (att : Fin 8) :
    List (Fin 3 × Vertex) → AllWords → Exchange.Trace →
    (AllWords → Exchange.Trace → PMF W) → PMF W
  | [], x, tr, cont => cont x tr
  | (t, v) :: rem, x, tr, cont =>
    let k := Wire.tree x val (att, t) v
    (uniformOfFintype Digest).bind fun d_fresh =>
      let d := (tr.lookup k).getD d_fresh
      let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v))) d
      evalMerklePMF val att rem x' ((k, d) :: tr) cont

theorem evalMerkleDet_length (val : Fields) (att : Fin 8)
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr : Exchange.Trace) (ds : List Digest) :
    (evalMerkleDet val att vs x tr ds).2.1.length = tr.length + vs.length ∧
    (evalMerkleDet val att vs x tr ds).2.2.length = ds.length - vs.length := by
  induction vs generalizing x tr ds with
  | nil => simp [evalMerkleDet]
  | cons p rem ih =>
    rcases p with ⟨t, v⟩
    simp only [evalMerkleDet, List.length_cons]
    have h := ih (Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v)))
        ((tr.lookup (Wire.tree x val (att, t) v)).getD (ds.headD 0)))
      ((Wire.tree x val (att, t) v, (tr.lookup (Wire.tree x val (att, t) v)).getD (ds.headD 0)) :: tr)
      ds.tail
    simp only [List.length_cons, List.length_tail] at h
    omega

theorem evalMerklePMF_eq_det {W : Type} (val : Fields) (att : Fin 8)
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr : Exchange.Trace)
    (cont : AllWords → Exchange.Trace → PMF W) :
    evalMerklePMF val att vs x tr cont =
      (uniformOfFintype (Words vs.length)).bind fun w =>
        let r := evalMerkleDet val att vs x tr (List.ofFn w)
        cont r.1 r.2.1 := by
  induction vs generalizing x tr with
  | nil =>
    rw [evalMerklePMF]
    change cont x tr = (uniformOfFintype (Words 0)).bind (fun _ => cont x tr)
    exact (uniform_words_zero (fun _ => cont x tr)).symm
  | cons p rem ih =>
    rcases p with ⟨t, v⟩
    rw [evalMerklePMF]
    symm
    let f : Digest → Words rem.length → PMF W := fun d_fresh w' =>
      let k := Wire.tree x val (att, t) v
      let d := (tr.lookup k).getD d_fresh
      let x' := Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v))) d
      let r := evalMerkleDet val att rem x' ((k, d) :: tr) (List.ofFn w')
      cont r.1 r.2.1
    have hfun : (fun w : Words ((t, v) :: rem).length =>
        let r := evalMerkleDet val att ((t, v) :: rem) x tr (List.ofFn w)
        cont r.1 r.2.1) =
        (fun w : Words (rem.length + 1) => f (w 0) (Fin.tail w)) := by
      funext w
      dsimp only [f, evalMerkleDet]
      rw [List.ofFn_succ, List.headD_cons, List.tail_cons]
      rfl
    change (uniformOfFintype (Words (rem.length + 1))).bind _ = _
    rw [hfun, uniform_words_succ f]
    apply congrArg (PMF.bind _)
    funext d_fresh
    exact (ih _ _).symm

/-- Patch `u : Schedule.Rest` at the `L` disclosed Merkle coordinates of `(att, vs)` using `ds`. -/
def disclCoord (att : Fin 8) (p : Fin 3 × Vertex) : Forest.rest selected :=
  ⟨V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, p.1), p.2)), treeSlot_not_selected _⟩

theorem disclCoord_inj (att : Fin 8) : Function.Injective (disclCoord att) := by
  intro a b h
  have h1 : V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, a.1), a.2)) =
      V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, b.1), b.2)) :=
    congrArg Subtype.val h
  have h2 := V2.ZK.Campaign.Seeded.Online.distinct h1
  have h3 := Sum.inl.inj h2
  exact Prod.ext (Prod.mk.inj (Prod.mk.inj h3).1).2 (Prod.mk.inj h3).2

def patchRest (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (u : Schedule.Rest) (ds : Words vs.length) : Schedule.Rest :=
  (u.1, fun c =>
    if h : ∃ idx : Fin vs.length, disclCoord att vs[idx] = c then ds h.choose else u.2 c)

theorem patchRest_at (att : Fin 8) {vs : List (Fin 3 × Vertex)} (hnodup : vs.Nodup)
    (u : Schedule.Rest) (ds : Words vs.length) (idx : Fin vs.length) :
    (patchRest att vs u ds).2 (disclCoord att vs[idx]) = ds idx := by
  dsimp only [patchRest]
  have hex : ∃ idx' : Fin vs.length, disclCoord att vs[idx'] = disclCoord att vs[idx] := ⟨idx, rfl⟩
  rw [dif_pos hex]
  have heq : hex.choose = idx :=
    (List.nodup_iff_injective_getElem.mp hnodup) (disclCoord_inj att hex.choose_spec)
  rw [heq]

theorem patchRest_outside (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (u : Schedule.Rest) (ds : Words vs.length) (c : Forest.rest selected)
    (hnot : ∀ idx : Fin vs.length, disclCoord att vs[idx] ≠ c) :
    (patchRest att vs u ds).2 c = u.2 c := by
  dsimp only [patchRest]
  have hnex : ¬ ∃ idx : Fin vs.length, disclCoord att vs[idx] = c := by
    rintro ⟨idx, hi⟩; exact hnot idx hi
  rw [dif_neg hnex]

def swapRest (att : Fin 8) {vs : List (Fin 3 × Vertex)} (hnodup : vs.Nodup) :
    (Schedule.Rest × Words vs.length) ≃ (Schedule.Rest × Words vs.length) where
  toFun p := (patchRest att vs p.1 p.2, fun idx => p.1.2 (disclCoord att vs[idx]))
  invFun p := (patchRest att vs p.1 p.2, fun idx => p.1.2 (disclCoord att vs[idx]))
  left_inv := fun ⟨u, ds⟩ => by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext c
        by_cases hc : ∃ idx : Fin vs.length, disclCoord att vs[idx] = c
        · obtain ⟨idx, rfl⟩ := hc
          exact patchRest_at att hnodup _ _ idx
        · rw [patchRest_outside att vs _ _ c (fun idx h => hc ⟨idx, h⟩)]
          exact patchRest_outside att vs u ds c (fun idx h => hc ⟨idx, h⟩)
    · funext idx
      exact patchRest_at att hnodup u ds idx
  right_inv := fun ⟨u, ds⟩ => by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · funext c
        by_cases hc : ∃ idx : Fin vs.length, disclCoord att vs[idx] = c
        · obtain ⟨idx, rfl⟩ := hc
          exact patchRest_at att hnodup _ _ idx
        · rw [patchRest_outside att vs _ _ c (fun idx h => hc ⟨idx, h⟩)]
          exact patchRest_outside att vs u ds c (fun idx h => hc ⟨idx, h⟩)
    · funext idx
      exact patchRest_at att hnodup u ds idx

theorem uniform_patchRest {W : Type} (att : Fin 8) {vs : List (Fin 3 × Vertex)}
    (hnodup : vs.Nodup) (g : Schedule.Rest → PMF W) :
    (uniformOfFintype Schedule.Rest).bind (fun u =>
      (uniformOfFintype (Words vs.length)).bind (fun ds => g (patchRest att vs u ds))) =
    (uniformOfFintype Schedule.Rest).bind g := by
  have h1 : (uniformOfFintype Schedule.Rest).bind (fun u =>
      (uniformOfFintype (Words vs.length)).bind (fun ds => g (patchRest att vs u ds))) =
      (uniformOfFintype (Schedule.Rest × Words vs.length)).bind (fun p => g (swapRest att hnodup p).1) :=
    uniform_prod_bind (fun p : Schedule.Rest × Words vs.length => g (swapRest att hnodup p).1)
  rw [h1, bind_uniform_equiv (swapRest att hnodup) (fun p => g p.1), uniform_prod_bind_fst]

theorem tape_patchRest_eq_outside (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (u : Schedule.Rest) (ds : Words vs.length) (z : Trial.Pool)
    {s : Fin internal} (hnot : ∀ p ∈ vs, s ≠ V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, p.1), p.2))) :
    tape (patchRest att vs u ds) z s = tape u z s := by
  by_cases hs : s ∈ Set.range selected
  · obtain ⟨ch, rfl⟩ := hs
    rw [← byQuery_fst_sel (tape (patchRest att vs u ds) z) ch,
      ← byQuery_fst_sel (tape u z) ch, byQuery_tape, byQuery_tape]
    rfl
  · let c : Forest.rest selected := ⟨s, hs⟩
    change tape (patchRest att vs u ds) z c.val = tape u z c.val
    rw [tape_at_spare, tape_at_spare]
    exact patchRest_outside att vs u ds c (fun idx h => hnot vs[idx] (List.getElem_mem idx.isLt)
      (congrArg Subtype.val h).symm)

theorem replies_patchRest (att : Fin 8) (vs : List (Fin 3 × Vertex))
    (u : Schedule.Rest) (ds : Words vs.length) (z : Trial.Pool) :
    replies (Wire.nodes (tape (patchRest att vs u ds) z)) att =
      replies (Wire.nodes (tape u z)) att := by
  rw [replies_nodes_eq, replies_nodes_eq]
  funext j
  apply tape_patchRest_eq_outside
  intro p _ h
  have h1 : V2.ZK.Campaign.Seeded.Online.slot (.inr (att, j)) =
      V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, p.1), p.2)) := h
  cases V2.ZK.Campaign.Seeded.Online.distinct h1

/-- Key bottom-up invariance: `evalMerkleDet` on `vs = disclosedVerts s` does NOT depend on
`x`'s initial values at the disclosed slots `vs` — only on `x` outside `vs` and on `ds`. -/
theorem evalMerkleDet_indep_disclosed (s : Sound.Sample) (val : Fields) (att : Fin 8)
    (x₁ x₂ : AllWords) (tr : Exchange.Trace) (ds : List Digest)
    (hagree : ∀ k : Fin internal,
      (∀ p ∈ disclosedVerts s, k ≠ V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, p.1), p.2))) →
      x₁ k = x₂ k) :
    evalMerkleDet val att (disclosedVerts s) x₁ tr ds =
      evalMerkleDet val att (disclosedVerts s) x₂ tr ds := by
  set vs := disclosedVerts s
  have hgen : ∀ (m : ℕ) (hm : m ≤ vs.length) (y₁ y₂ : AllWords) (tr' : Exchange.Trace)
      (ds' : List Digest),
      (∀ k : Fin internal,
        (∀ idx : Fin vs.length, m ≤ idx.val →
          k ≠ V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[idx]).1), (vs[idx]).2))) →
        y₁ k = y₂ k) →
      evalMerkleDet val att (vs.drop m) y₁ tr' ds' =
        evalMerkleDet val att (vs.drop m) y₂ tr' ds' := by
    intro m hm
    induction hrem : vs.length - m generalizing m with
    | zero =>
      have hmeq : m = vs.length := by omega
      subst hmeq
      intro y₁ y₂ tr' ds' h
      rw [List.drop_length]
      simp only [evalMerkleDet, Prod.mk.injEq, and_true]
      funext k
      exact h k (fun idx hlt => absurd idx.isLt (Nat.not_lt.mpr hlt))
    | succ r ih =>
      intro y₁ y₂ tr' ds' h
      have hmlt : m < vs.length := by omega
      rw [List.drop_eq_getElem_cons hmlt]
      simp only [evalMerkleDet]
      set t := (vs[m]).1
      set v := (vs[m]).2
      have hkey_eq : Wire.tree y₁ val (att, t) v = Wire.tree y₂ val (att, t) v := by
        unfold Wire.tree
        cases hv : vertex.symm v with
        | inl leaf =>
          dsimp only
          congr 1; congr 1
          apply h
          intro idx _ heq
          simp only [V2.ZK.Campaign.Seeded.Online.slot, treeSlot, Schedule.prior, out,
            Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at heq
          exact heq.2
        | inr par =>
          dsimp only
          have hchild : ∀ c : Vertex, (c = left par ∨ c = right par) →
              y₁ (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), c))) =
              y₂ (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), c))) := by
            intro c hc
            apply h
            intro idx hge heq
            have h1 := Sum.inl.inj (V2.ZK.Campaign.Seeded.Online.distinct heq)
            have ht_eq : t = (vs[idx]).1 := (Prod.mk.inj (Prod.mk.inj h1).1).2
            have hc_eq : c = (vs[idx]).2 := (Prod.mk.inj h1).2
            let am : Fin vs.length := ⟨m, hmlt⟩
            have ha : vs[am] = (t, vertex (.inr par)) :=
              Prod.ext rfl ((vertex.apply_symm_apply v).symm.trans (by rw [hv]))
            have hb : vs[idx] = (t, c) := Prod.ext ht_eq.symm hc_eq.symm
            have hlt := disclosedVerts_child_before_parent s am idx t par c ha hb hc
            change idx.val < m at hlt
            omega
          rw [hchild (left par) (Or.inl rfl), hchild (right par) (Or.inr rfl)]
      rw [hkey_eq]
      apply ih (m + 1) (by omega) (by omega)
      intro k hk
      by_cases hcur : k = V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v))
      · subst hcur; simp only [Function.update_self]
      · rw [Function.update_of_ne hcur, Function.update_of_ne hcur]
        apply h
        intro idx hge
        by_cases heqm : idx.val = m
        · have hidx_eq : vs[idx] = vs[m] := by simp only [Fin.getElem_fin]; congr 1
          have h1 : (vs[idx]).1 = t := congrArg Prod.fst hidx_eq
          have h2 : (vs[idx]).2 = v := congrArg Prod.snd hidx_eq
          rw [h1, h2]
          exact hcur
        · exact hk idx (by omega)
  simpa only [List.drop_zero] using hgen 0 (Nat.zero_le _) x₁ x₂ tr ds (fun k hk =>
    hagree k (fun p hp => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hp
      exact hk ⟨idx, hidx⟩ (Nat.zero_le _)))

/-- When `FreshMerkleKeys` holds on `u'`, `evalMerkleDet` with `ds = u'`-disclosed digests
reproduces `x_fin = tape u' z` identically, and every key in `tr_fin` matches `publicLog`. -/
theorem evalMerkleDet_fresh_eq (e : Fin orderF ≃ F) (a : V2.ZK.Campaign.Seeded.Online.Input)
    (rs : List Reason) (z : Trial.Pool) (b : V2.ZK.Base M)
    (y : V2.ZK.V F 600 × V2.ZK.V F 270) (s : Sound.Sample)
    (u' : Schedule.Rest) (tr : Exchange.Trace)
    (hfresh : FreshMerkleKeys e a (tr.map Prod.fst) rs z b y s u') :
    let att := Fin.ofNat 8 rs.length
    let x := tape u' z
    let val := decode e (replies (Wire.nodes x) att) a z b y
    let vs := disclosedVerts s
    let ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
    let res := evalMerkleDet val att vs x tr (List.ofFn ds)
    res.1 = x ∧
    (∀ k, (traceStore tr k).isSome → traceStore res.2.1 k = traceStore tr k) ∧
    (∀ idx : Fin vs.length,
      traceStore res.2.1 (Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) =
        some (x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[idx]).1), (vs[idx]).2))))) ∧
    (∀ k, (traceStore tr k).isNone →
      (∀ idx : Fin vs.length, k ≠ Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) →
      traceStore res.2.1 k = none) := by
  set att := Fin.ofNat 8 rs.length
  set x := tape u' z
  set val := decode e (replies (Wire.nodes x) att) a z b y
  set vs := disclosedVerts s
  set ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
  have hgen : ∀ (m : ℕ) (hm : m ≤ vs.length) (tr_m : Exchange.Trace),
      (∀ idx : Fin vs.length, m ≤ idx.val →
        traceStore tr_m (Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) = none) →
      let ds_m : List Digest := (List.ofFn ds).drop m
      let r := evalMerkleDet val att (vs.drop m) x tr_m ds_m
      r.1 = x ∧
      (∀ k, (traceStore tr_m k).isSome → traceStore r.2.1 k = traceStore tr_m k) ∧
      (∀ idx : Fin vs.length, m ≤ idx.val →
        traceStore r.2.1 (Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) =
          some (x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[idx]).1), (vs[idx]).2))))) ∧
      (∀ k, (traceStore tr_m k).isNone →
        (∀ idx : Fin vs.length, m ≤ idx.val →
          k ≠ Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) →
        traceStore r.2.1 k = none) := by
    intro m hm
    induction hrem : vs.length - m generalizing m with
    | zero =>
      have hmeq : m = vs.length := by omega
      subst hmeq
      intro tr_m _
      rw [List.drop_length]
      exact ⟨rfl, fun _ _ => rfl, fun idx hge => absurd idx.isLt (Nat.not_lt.mpr hge),
        fun _ hnone _ => Option.isNone_iff_eq_none.mp hnone⟩
    | succ rem ih =>
      intro tr_m htr_none
      have hmlt : m < vs.length := by omega
      have hdrop_vs : vs.drop m = vs[m] :: vs.drop (m + 1) := List.drop_eq_getElem_cons hmlt
      have hdrop_ds : (List.ofFn ds).drop m = ds ⟨m, hmlt⟩ :: (List.ofFn ds).drop (m + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hmlt]), List.getElem_ofFn]
      dsimp only
      rw [hdrop_vs, hdrop_ds]
      simp only [evalMerkleDet, List.headD_cons, List.tail_cons]
      set km := Wire.tree x val (att, (vs[m]).1) (vs[m]).2
      set dm := x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[m]).1), (vs[m]).2)))
      have hkm_none : tr_m.lookup km = none := htr_none ⟨m, hmlt⟩ le_rfl
      have hdm_eq : ds ⟨m, hmlt⟩ = dm := (tape_at_spare u' z (disclCoord att vs[m])).symm
      rw [hkm_none, Option.getD_none, hdm_eq]
      have hupd : Function.update x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[m]).1), (vs[m]).2))) dm = x :=
        Function.update_eq_self _ x
      rw [hupd]
      have hnext_none : ∀ idx : Fin vs.length, m + 1 ≤ idx.val →
          traceStore ((km, dm) :: tr_m) (Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) = none := by
        intro idx hge
        have hlt_m : (⟨m, hmlt⟩ : Fin vs.length).val < idx.val := by dsimp; omega
        have hne : Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2 ≠ km :=
          (hfresh idx).2 ⟨m, hmlt⟩ hlt_m
        rw [traceStore_cons_ne tr_m dm hne]
        exact htr_none idx (by omega)
      obtain ⟨hx, hkeep, hhit, hmiss⟩ := ih (m + 1) (by omega) (by omega) ((km, dm) :: tr_m) hnext_none
      refine ⟨hx, ?_, ?_, ?_⟩
      · intro k hk
        have hne : k ≠ km := by
          intro heq; subst heq; change (tr_m.lookup km).isSome = true at hk
          rw [hkm_none] at hk; simp at hk
        have hk' : (traceStore ((km, dm) :: tr_m) k).isSome := by
          rw [traceStore_cons_ne tr_m dm hne]; exact hk
        rw [hkeep k hk', traceStore_cons_ne tr_m dm hne]
      · intro idx hge
        by_cases heq : idx.val = m
        · have hidx_eq : idx = ⟨m, hmlt⟩ := Fin.ext heq
          subst hidx_eq
          have hk' : (traceStore ((km, dm) :: tr_m) km).isSome := by
            rw [traceStore_cons_self]; rfl
          exact (hkeep km hk').trans (traceStore_cons_self tr_m km dm)
        · exact hhit idx (by omega)
      · intro k hk_none hkne
        have hne_m : k ≠ km := hkne ⟨m, hmlt⟩ le_rfl
        have hnone' : (traceStore ((km, dm) :: tr_m) k).isNone := by
          rw [traceStore_cons_ne tr_m dm hne_m]; exact hk_none
        exact hmiss k hnone' (fun idx hge => hkne idx (by omega))
  have hinit : ∀ idx : Fin vs.length, 0 ≤ idx.val →
      traceStore tr (Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2) = none := by
    intro idx _
    by_contra hne
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
    have hmem : Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2 ∈ tr.map Prod.fst :=
      List.mem_map.mpr ⟨(_, v), mem_of_lookup_eq_some hv, rfl⟩
    exact (hfresh idx).1 hmem
  obtain ⟨hx, hkeep, hhit, hmiss⟩ := hgen 0 (Nat.zero_le _) tr hinit
  simpa only [List.drop_zero] using
    ⟨hx, hkeep, fun idx => hhit idx (Nat.zero_le _),
      fun k hn hk => hmiss k hn (fun idx _ => hk idx)⟩

/-- Helper: every `Wire.tree` key is either a Merkle `leaf` or a Merkle `branch`. -/
theorem tree_is_leaf_or_branch (x : AllWords) (val : Fields) (att : Fin 8)
    (t : Fin 3) (v : Vertex) :
    Exchange.leaf (Wire.tree x val (att, t) v) ∨
    ∃ l r, Wire.tree x val (att, t) v = Exchange.branch l r := by
  have hleaf_case : ∀ (j : Leaf),
      Exchange.leaf ([0x10, Forest.tag (att, t)] ++
        List.ofFn (fun k : Fin (Forest.width (att, t)) => octet (val.leaf t j (k.val / 4)) k.val) ++
        octets (x (treeSlot ((att, t), .inl j)))) := by
    intro j
    have hlen : ([0x10, Forest.tag (att, t)] ++
        List.ofFn (fun k : Fin (Forest.width (att, t)) => octet (val.leaf t j (k.val / 4)) k.val) ++
        octets (x (treeSlot ((att, t), .inl j)))).length = 2 + Forest.width (att, t) + 32 := by
      simp only [List.length_append, List.length_ofFn, octets, List.length_cons, List.length_nil]
    have htake : ([0x10, Forest.tag (att, t)] ++
        List.ofFn (fun k : Fin (Forest.width (att, t)) => octet (val.leaf t j (k.val / 4)) k.val) ++
        octets (x (treeSlot ((att, t), .inl j)))).take 2 = [0x10, Forest.tag (att, t)] := by
      rw [List.append_assoc]; rfl
    unfold Exchange.leaf
    rw [hlen, htake]
    fin_cases t
    · exact Or.inl ⟨by simp [Forest.width], by simp [Forest.tag]⟩
    · exact Or.inr ⟨by simp [Forest.width], Or.inl (by simp [Forest.tag])⟩
    · exact Or.inr ⟨by simp [Forest.width], Or.inr (by simp [Forest.tag])⟩
  unfold Wire.tree
  cases vertex.symm v with
  | inl j => exact Or.inl (hleaf_case j)
  | inr j => exact Or.inr ⟨_, _, rfl⟩

/-- Abstract store equality helper: keeps `tape`/`decode`/`evalMerkleDet` out of the
pointwise case-split so kernel checking stays tiny and fast. -/
private theorem combineStore_eq_publish_abstract (s_tr s_fin P_tx : Store) (o : Outcome)
    (hdisj_fin : DisjointDom s_fin P_tx)
    (hkeep : ∀ k, (s_tr k).isSome → s_fin k = s_tr k)
    (hnew : ∀ k, s_tr k = none → P_tx k = none → (s_fin k).isSome →
      ∃ z₀, s_fin k = some z₀ ∧
        (∃ j, released o j = some (k, z₀)) ∧
        (∀ z₁ j, released o j = some (k, z₁) → z₁ = z₀))
    (hmiss : ∀ k, s_tr k = none → P_tx k = none → s_fin k = none →
      ∀ z₀, (∃ j, releasedTx o j = some (k, z₀)) ↔ (∃ j, released o j = some (k, z₀))) :
    combineStore s_fin (publishTx s_fin P_tx o) =
      V2.ZK.Campaign.Seeded.Online.publish (combineStore s_tr P_tx) o := by
  funext k
  by_cases htr : (s_tr k).isSome
  · have hfeq := hkeep k htr
    unfold V2.ZK.Campaign.Seeded.Online.publish combineStore
    simp only [hfeq, htr, ite_true]
  · have htr0 : s_tr k = none := Option.not_isSome_iff_eq_none.mp htr
    by_cases hp : (P_tx k).isSome
    · have hf0 : s_fin k = none := by
        by_contra hne
        have h1 := hdisj_fin k (Option.isSome_iff_ne_none.mpr hne)
        rw [h1] at hp; simp at hp
      have hcomb_tr : combineStore s_tr P_tx k = P_tx k := by
        unfold combineStore; rw [htr0, Option.isSome_none, if_neg Bool.false_ne_true]
      have hcomb_fin : combineStore s_fin (publishTx s_fin P_tx o) k = publishTx s_fin P_tx o k := by
        unfold combineStore; rw [hf0, Option.isSome_none, if_neg Bool.false_ne_true]
      have hptx : publishTx s_fin P_tx o k = P_tx k := by
        unfold publishTx; rw [if_pos hp]
      rw [hcomb_fin, hptx]
      unfold V2.ZK.Campaign.Seeded.Online.publish
      rw [hcomb_tr, if_pos hp]
    · have hp0 : P_tx k = none := Option.not_isSome_iff_eq_none.mp hp
      by_cases hf : (s_fin k).isSome
      · obtain ⟨z₀, hfz, hex0, huniq⟩ := hnew k htr0 hp0 hf
        have hex : ∃ z, ∃ j, released o j = some (k, z) := ⟨z₀, hex0⟩
        have hcomb_fin : combineStore s_fin (publishTx s_fin P_tx o) k = some z₀ := by
          unfold combineStore; rw [hfz, Option.isSome_some, if_pos rfl]
        have hcomb_tr : combineStore s_tr P_tx k = none := by
          unfold combineStore; rw [htr0, Option.isSome_none, if_neg Bool.false_ne_true, hp0]
        rw [hcomb_fin]
        unfold V2.ZK.Campaign.Seeded.Online.publish
        rw [hcomb_tr, Option.isSome_none, if_neg Bool.false_ne_true, dif_pos hex]
        congr 1
        obtain ⟨j, hj⟩ := hex.choose_spec
        exact (huniq _ j hj).symm
      · have hf0 : s_fin k = none := Option.not_isSome_iff_eq_none.mp hf
        have hcomb_fin : combineStore s_fin (publishTx s_fin P_tx o) k = publishTx s_fin P_tx o k := by
          unfold combineStore; rw [hf0, Option.isSome_none, if_neg Bool.false_ne_true]
        have hcomb_tr : combineStore s_tr P_tx k = none := by
          unfold combineStore; rw [htr0, Option.isSome_none, if_neg Bool.false_ne_true, hp0]
        rw [hcomb_fin]
        unfold V2.ZK.Campaign.Seeded.Online.publish publishTx
        rw [hcomb_tr, hp0, hf0, Option.isSome_none, if_neg Bool.false_ne_true,
          if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
        have hiff : (∃ z₀, ∃ j, releasedTx o j = some (k, z₀)) ↔
            (∃ z₀, ∃ j, released o j = some (k, z₀)) :=
          exists_congr (hmiss k htr0 hp0 hf0)
        by_cases hex : ∃ z₀, ∃ j, releasedTx o j = some (k, z₀)
        · have hex' : ∃ z₀, ∃ j, released o j = some (k, z₀) := hiff.mp hex
          rw [dif_pos hex, dif_pos hex']
          have hch : ∀ (P Q : Digest → Prop) (hP : ∃ z, P z) (hQ : ∃ z, Q z),
              P = Q → hP.choose = hQ.choose := by
            intro P Q hP hQ hPQ; subst hPQ; rfl
          exact congrArg some (hch _ _ hex hex' (funext fun z₀ => propext (hmiss k htr0 hp0 hf0 z₀)))
        · rw [dif_neg hex, dif_neg (mt hiff.mpr hex)]

section CombineStorePublish
attribute [local irreducible] evalMerkleDet tape disclosedVerts

/-- On a fresh Merkle draw, `combineStore (traceStore tr_fin) (publishTx (traceStore tr_fin) P_tx o)`
equals `publish (combineStore (traceStore tr) P_tx) o` identically at EVERY byte key `k`. -/
theorem combineStore_publish_eq {I : Type} (family : I → PublicPayment)
    (e : Fin orderF ≃ F) (i : I) (rs : List Reason) (z : Trial.Pool)
    (b : V2.ZK.Base M) (y : V2.ZK.V F 600 × V2.ZK.V F 270) (s : Sound.Sample)
    (u' : Schedule.Rest) (tr : Exchange.Trace) (P_tx : Store)
    (qs : List I) (txParents : List Digest)
    (hdisj : DisjointDom (traceStore tr) P_tx)
    (htx : TxOnly family P_tx qs txParents)
    (hfresh : FreshMerkleKeys e (statement (family i)) (tr.map Prod.fst) rs z b y s u') :
    let att := Fin.ofNat 8 rs.length
    let x := tape u' z
    let val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
    let vs := disclosedVerts s
    let ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
    let tr_fin := (evalMerkleDet val att vs x tr (List.ofFn ds)).2.1
    let o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
    combineStore (traceStore tr_fin) (publishTx (traceStore tr_fin) P_tx o) =
      V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr) P_tx) o ∧
    DisjointDom (traceStore tr_fin) (publishTx (traceStore tr_fin) P_tx o) ∧
    TxOnly family (publishTx (traceStore tr_fin) P_tx o) (i :: qs) (txParentsOf e x att ++ txParents) := by
  set att := Fin.ofNat 8 rs.length
  set x := tape u' z
  set val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
  set vs := disclosedVerts s
  set ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
  set tr_fin := (evalMerkleDet val att vs x tr (List.ofFn ds)).2.1
  set o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
  obtain ⟨_, hkeep, hhit, hmiss⟩ := evalMerkleDet_fresh_eq e (statement (family i)) rs z b y s u' tr hfresh
  have hdisj_fin : DisjointDom (traceStore tr_fin) P_tx := by
    intro k hk
    by_cases htr : (traceStore tr k).isSome
    · exact hdisj k htr
    · have htr_none : (traceStore tr k).isNone := by
        cases h : traceStore tr k with
        | none => rfl
        | some _ => simp [h] at htr
      by_cases hm : ∃ idx : Fin vs.length, k = Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2
      · obtain ⟨idx, rfl⟩ := hm
        by_contra hne
        have hp : (P_tx _).isSome := Option.isSome_iff_ne_none.mpr hne
        obtain ⟨hnl, hnb, _⟩ := htx _ hp
        rcases tree_is_leaf_or_branch x val att (vs[idx]).1 (vs[idx]).2 with hl | ⟨l, r, hb⟩
        · exact hnl hl
        · exact hnb l r hb
      · push Not at hm
        rw [hmiss k htr_none hm] at hk
        simp at hk
  refine ⟨?_, publishTx_disjoint hdisj_fin, ?_⟩
  · refine combineStore_eq_publish_abstract (traceStore tr) (traceStore tr_fin) P_tx o
      hdisj_fin hkeep ?_ ?_
    · intro k htr0 hp0 hfs
      have hm : ∃ idx : Fin vs.length, k = Wire.tree x val (att, (vs[idx]).1) (vs[idx]).2 := by
        by_contra hno
        push Not at hno
        rw [hmiss k (Option.isNone_iff_eq_none.mpr htr0) hno] at hfs
        simp at hfs
      obtain ⟨idx, rfl⟩ := hm
      refine ⟨x (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, (vs[idx]).1), (vs[idx]).2))),
        hhit idx, ?_, ?_⟩
      · have hdis : disclose att s (.inl ((att, (vs[idx]).1), (vs[idx]).2)) :=
          (mem_disclosedVerts_iff att s _ _).mp (List.getElem_mem idx.isLt)
        exact ⟨.inl ((att, (vs[idx]).1), (vs[idx]).2), by
          simp only [released, o, release, hdis, ite_true, publicLog]⟩
      · intro z₁ j hj
        rcases j with ⟨⟨att', t'⟩, v'⟩ | ⟨att', j'⟩
        · simp only [released, o, release] at hj
          split_ifs at hj with hdj
          obtain ⟨rfl, hdj2⟩ := hdj
          have hmem' : (t', v') ∈ vs := (mem_disclosedVerts_iff att s t' v').mpr ⟨rfl, hdj2⟩
          obtain ⟨idx', hidx', heq'⟩ := List.mem_iff_getElem.mp hmem'
          let idxF : Fin vs.length := ⟨idx', hidx'⟩
          have h1 : vs[idxF] = (t', v') := by rw [Fin.getElem_fin]; exact heq'
          simp only [publicLog, Option.some.injEq, Prod.mk.injEq] at hj
          have hidx_eq : idx = idxF := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · refine (hfresh idxF).2 idx hlt ?_
              rw [h1]; exact hj.1
            · refine (hfresh idx).2 idxF hgt ?_
              rw [h1]; exact hj.1.symm
          have htv : (t', v') = vs[idx] := by
            rw [← h1]
            exact congrArg (fun j : Fin vs.length => vs[j]) hidx_eq.symm
          have ht1 : t' = (vs[idx]).1 := congrArg Prod.fst htv
          have hv1 : v' = (vs[idx]).2 := congrArg Prod.snd htv
          rw [← ht1, ← hv1]
          exact hj.2.symm
        · simp only [released, o, release] at hj
          split_ifs at hj with hdj
          subst hdj
          simp only [publicLog, Option.map_eq_some_iff, Prod.mk.injEq] at hj
          obtain ⟨k', hk', hkeq, _⟩ := hj
          obtain ⟨hnl, hnb⟩ := absorb_ne_leaf_and_branch x val e (statement (family i)) att j' k' hk'
          rw [hkeq] at hnl hnb
          rcases tree_is_leaf_or_branch x val att (vs[idx]).1 (vs[idx]).2 with hl | ⟨l, r, hb⟩
          · exact absurd hl hnl
          · exact absurd hb (hnb l r)
    · intro k htr0 hp0 hf0 z₀
      constructor
      · rintro ⟨j, hj⟩
        rcases j with j | j
        · simp [releasedTx] at hj
        · exact ⟨.inr j, hj⟩
      · rintro ⟨j, hj⟩
        rcases j with ⟨⟨att', t'⟩, v'⟩ | j
        · exfalso
          simp only [released, o, release] at hj
          split_ifs at hj with hdj
          obtain ⟨rfl, hdj2⟩ := hdj
          have hmem' : (t', v') ∈ vs := (mem_disclosedVerts_iff att s t' v').mpr ⟨rfl, hdj2⟩
          obtain ⟨idx', hidx', heq'⟩ := List.mem_iff_getElem.mp hmem'
          let idxF : Fin vs.length := ⟨idx', hidx'⟩
          have h1 : vs[idxF] = (t', v') := by rw [Fin.getElem_fin]; exact heq'
          simp only [publicLog, Option.some.injEq, Prod.mk.injEq] at hj
          have hhit' := hhit idxF
          rw [h1, hj.1, hf0] at hhit'
          cases hhit'
        · exact ⟨.inr j, hj⟩
  · intro k hk
    unfold publishTx at hk
    by_cases hp : (P_tx k).isSome
    · obtain ⟨h1, h2, h3, h4, h5⟩ := htx k hp
      refine ⟨h1, h2, h3, ?_, fun d hd hnsq => ?_⟩
      · rcases h4 with ⟨i', hi', hlen, hsl⟩ | ⟨h66, hd⟩ | ⟨hn66, hn21, hd⟩
        · exact Or.inl ⟨i', List.mem_cons_of_mem _ hi', hlen, hsl⟩
        · exact Or.inr (Or.inl ⟨h66, List.mem_append_right _ hd⟩)
        · exact Or.inr (Or.inr ⟨hn66, hn21, List.mem_append_right _ hd⟩)
      · unfold publishTx at hd
        rw [if_pos hp] at hd
        exact List.mem_append_right _ (h5 d hd hnsq)
    · rw [if_neg hp] at hk
      by_cases hf : (traceStore tr_fin k).isSome
      · rw [if_pos hf] at hk; simp at hk
      · rw [if_neg hf] at hk
        by_cases hit : ∃ z₀, ∃ j, releasedTx o j = some (k, z₀)
        · obtain ⟨j, hj⟩ := hit.choose_spec
          rcases j with j | ⟨att', j'⟩
          · simp [releasedTx] at hj
          · simp only [releasedTx, o, release] at hj
            split_ifs at hj with hdj
            subst hdj
            simp only [publicLog, Option.map_eq_some_iff, Prod.mk.injEq] at hj
            obtain ⟨k', hk', rfl, hout⟩ := hj
            obtain ⟨h1, h2, h3, h4⟩ := absorb_satisfies_TxOnly family e x val att j' i qs txParents k' hk'
            refine ⟨h1, h2, h3, h4, fun d hd hnsq => ?_⟩
            unfold publishTx at hd
            rw [if_neg hp, if_neg hf, dif_pos hit] at hd
            have hdeq : d = x (hashAt (att, j')) := (Option.some.inj hd).symm.trans hout.symm
            rw [hdeq]
            exact List.mem_append_left _ (absorb_nonSqueeze_out_mem e x val (statement (family i)) att j' k' hk' hnsq)
        · rw [dif_neg hit] at hk; simp at hk

end CombineStorePublish

/-! ### Part 3: Coupled simulated interaction & coupling bound to `Wire.interact` -/

structure SimState (I : Type) where
  tr_ask : Exchange.Trace
  qs : List I
  tr_pure_mid : Exchange.Trace
  P_tx : Store
  txParents : List Digest

/-- Sample selected by `conclude` on `publicLog (tape u z) val e a` at `att`;
depends ONLY on `(e, z)`, independent of both `u` and `att`. -/
def sampleOfZ (e : Fin orderF ≃ F) (z : Trial.Pool) : Option Sound.Sample :=
  let sc := (stopsOf e z).scan.val
  let zeroLine : Fin 8 → Line₁ := fun r =>
    (Exchange.word.symm ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm 0 r)).1
  chooseSet fun i : Fin 64 =>
    let kr := (finProdFinEquiv (m := 8) (n := 8)).symm i
    if kr.1.val ≤ sc then z.1.2 i else zeroLine kr.2

theorem scanWords_symm_fst (f : Fin 8 → Digest) (i : Fin 64) :
    (scanWords.symm f).1 i =
      let kr := (finProdFinEquiv (m := 8) (n := 8)).symm i
      (Exchange.word.symm ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm (f kr.1) kr.2)).1 := by
  rfl

theorem challenges_fst_snd (f : Prefix) :
    (challenges f).1.2 = (scanWords.symm (fun k : Fin 8 => f (number (.inr (.inl k))))).1 := rfl

theorem absorb_op_isSome (x : AllWords) (val : Fields) (a : V2.ZK.Campaign.Seeded.Online.Input)
    (att : Fin 8) (op : Op) (d₀ : Digest) :
    (match op with
      | .start => some (initialKey a.bytes ++ octets d₀)
      | .reseedAt => some (Exchange.reseed ++ octets d₀)
      | .readAt tail => some (octets d₀ ++ tail)
      | .absorb r => (Exchange.shape r).map fun (tag, n) =>
          octets d₀ ++ [0, (160 + r).toUInt8] ++ tag ++ Exchange.le32 n ++ Wire.contents x val att r n
      | .skip => none).isSome =
    (match op with
      | .skip => false
      | .absorb r => (Exchange.shape r).isSome
      | _ => true) := by
  cases op with
  | skip => rfl
  | start => rfl
  | reseedAt => rfl
  | readAt _ => rfl
  | absorb r =>
    cases h : Exchange.shape r with
    | none => simp [h]
    | some p => rcases p with ⟨tg, n⟩; simp [h]

theorem replies_publicLog_eq (e : Fin orderF ≃ F) (a : V2.ZK.Campaign.Seeded.Online.Input)
    (u : Schedule.Rest) (z : Trial.Pool) (val : Fields) (att : Fin 8) (x : AllWords)
    (hhash : ∀ j : Fin 245, x (hashAt (att, j)) = tape u z (hashAt (att, j))) :
    replies (publicLog x val e a) att = fun j =>
      if (match operation (stopsOf e z) j.val with
          | .skip => false
          | .absorb r => (Exchange.shape r).isSome
          | _ => true)
      then tape u z (hashAt (att, j)) else 0 := by
  have hrep_eq : replies (Wire.nodes x) att = replies (Wire.nodes (tape u z)) att := by
    rw [replies_nodes_eq, replies_nodes_eq]; funext j; exact hhash j
  have hst : stops e (replies (Wire.nodes x) att) = stopsOf e z := by
    rw [hrep_eq]; exact stops_tape_eq e u z att
  funext j
  unfold replies answer publicLog
  dsimp only
  rw [hhash j]
  have his : (Wire.absorb x val e a att j).isSome =
      (match operation (stopsOf e z) j.val with
        | .skip => false
        | .absorb r => (Exchange.shape r).isSome
        | _ => true) := by
    unfold Wire.absorb
    exact (absorb_op_isSome x val a att (operation (stops e (replies (Wire.nodes x) att)) j.val)
      (if h : j.val = 0 then V2.ZK.Campaign.Seeded.Online.root (Wire.nodes x) att 0 else
        replies (Wire.nodes x) att ⟨parentAt (stops e (replies (Wire.nodes x) att)) j.val,
          (backwards _ j.val h).trans j.isLt⟩)).trans (by rw [hst])
  cases hab : Wire.absorb x val e a att j with
  | none =>
    rw [hab] at his
    simp [← his]
  | some k =>
    rw [hab] at his
    simp [← his]

theorem conclude_publicLog_eq (e : Fin orderF ≃ F) (a : V2.ZK.Campaign.Seeded.Online.Input)
    (u : Schedule.Rest) (z : Trial.Pool) (val : Fields) (att : Fin 8) (x : AllWords)
    (hhash : ∀ j : Fin 245, x (hashAt (att, j)) = tape u z (hashAt (att, j))) :
    conclude (publicLog x val e a) att =
      match sampleOfZ e z with
      | none => .failedScan
      | some s => .published att s (release (publicLog x val e a) att s) := by
  unfold conclude sampleOfZ
  have hscan : (challenges (replies (publicLog x val e a) att)).1.2 =
      fun i : Fin 64 =>
        let kr := (finProdFinEquiv (m := 8) (n := 8)).symm i
        if kr.1.val ≤ (stopsOf e z).scan.val then z.1.2 i
        else (Exchange.word.symm ((finFunctionFinEquiv (m := 2 ^ 32) (n := 8)).symm 0 kr.2)).1 := by
    rw [replies_publicLog_eq e a u z val att x hhash, challenges_fst_snd]
    funext i
    rw [scanWords_symm_fst]
    set kr := (finProdFinEquiv (m := 8) (n := 8)).symm i
    have hsq := (Schedule.squeezeSlots (stopsOf e z) 0 0 kr.1).2
    dsimp only
    rw [hsq]
    by_cases hle : kr.1.val ≤ (stopsOf e z).scan.val
    · simp only [hle, ite_true]
      have hch := challenged u z att
      have h1 : (challenges (fun j => tape u z (hashAt (att, j)))).1.2 i = z.1.2 i :=
        congrFun (congrArg (fun p => p.1.2) hch) i
      rw [challenges_fst_snd, scanWords_symm_fst] at h1
      exact h1
    · simp only [hle, ite_false]
      rfl
  dsimp only [sampleOfZ]
  rw [hscan]
  rfl

theorem evalMerkleDet_hashAt (val : Fields) (att : Fin 8)
    (vs : List (Fin 3 × Vertex)) (x : AllWords) (tr : Exchange.Trace) (ds : List Digest)
    (i : Fin 8) (j : Fin 245) :
    (evalMerkleDet val att vs x tr ds).1 (hashAt (i, j)) = x (hashAt (i, j)) := by
  induction vs generalizing x tr ds with
  | nil => rfl
  | cons p rem ih =>
    rcases p with ⟨t, v⟩
    simp only [evalMerkleDet]
    rw [ih]
    have hne : hashAt (i, j) ≠ V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v)) := by
      intro h
      have h1 : V2.ZK.Campaign.Seeded.Online.slot (.inr (i, j)) =
          V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t), v)) := h
      cases V2.ZK.Campaign.Seeded.Online.distinct h1
    exact Function.update_of_ne hne _ x

def coupledInteract {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment) :
    {n r : ℕ} → Client I V n r →
    Exchange.Trace → Store → Exchange.Trace → List I → List Digest → PMF (SimState I)
  | _, _, .done _, tr_pure, P_tx, tr_ask, qs, txParents =>
    PMF.pure ⟨tr_ask, qs, tr_pure, P_tx, txParents⟩
  | _, _, .ask b k, tr_pure, P_tx, tr_ask, qs, txParents =>
    match P_tx b with
    | some d => coupledInteract e family (k d) tr_pure P_tx ((b, d) :: tr_ask) qs txParents
    | none => (uniformOfFintype Digest).bind fun d_fresh =>
        let y := (tr_pure.lookup b).getD d_fresh
        coupledInteract e family (k y) ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents
  | _, _, .pay i k, tr_pure, P_tx, tr_ask, qs, txParents =>
    (simCoreLaw e).bind fun core =>
      (uniformOfFintype Schedule.Rest).bind fun u =>
        match core with
        | .inr isScan =>
          coupledInteract e family (k (serialise (failed [] isScan)))
            tr_pure P_tx tr_ask (i :: qs) txParents
        | .inl (rs, z, b, y) =>
          let att := Fin.ofNat 8 rs.length
          match sampleOfZ e z with
          | none =>
            coupledInteract e family (k .failedScan)
              tr_pure P_tx tr_ask (i :: qs) txParents
          | some s =>
            let x₀ := tape u z
            let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
            evalMerklePMF val att (disclosedVerts s) x₀ tr_pure fun x_fin tr_fin =>
              let o := Outcome.published att s
                (release (publicLog x_fin val e (statement (family i))) att s)
              let P_tx' := publishTx (traceStore tr_fin) P_tx o
              let txParents' := txParentsOf e x_fin att ++ txParents
              coupledInteract e family (k (serialise o))
                tr_fin P_tx' tr_ask (i :: qs) txParents'

/-- Main Merkle-in-RO coupling theorem between `Wire.interact` and `coupledInteract`. -/
theorem Close_interact_coupled {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest)
    (hdisj : DisjointDom (traceStore tr_pure) P_tx)
    (htx : TxOnly family P_tx qs txParents) :
    Close ((Wire.interact e family (record t tr_ask qs)
              (combineStore (traceStore tr_pure) P_tx)).map projectView)
          ((coupledInteract e family t tr_pure P_tx tr_ask qs txParents).map
              (fun st => (st.tr_ask, st.qs)))
          (1124 * (n : ℝ) * ((tr_pure.length : ℝ) + (r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ)) := by
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  induction t generalizing tr_pure P_tx tr_ask qs txParents with
  | done v =>
    simp only [record, Wire.interact, coupledInteract, PMF.map_comp, Nat.cast_zero, mul_zero,
      zero_mul, zero_div]
    have hconst : (v.map (projectView ∘ fun x => (tr_ask, qs, x))) = PMF.pure (tr_ask, qs) :=
      PMF.map_const v (tr_ask, qs)
    have hmp : (PMF.pure (⟨tr_ask, qs, tr_pure, P_tx, txParents⟩ : SimState I)).map
        (fun st => (st.tr_ask, st.qs)) = PMF.pure (tr_ask, qs) := by
      simp [PMF.map, PMF.pure_bind]
    rw [hconst, hmp]
    exact Close.same _
  | ask b k ih =>
    simp only [record, Wire.interact, coupledInteract]
    cases hp : P_tx b with
    | some d =>
      have htr_none : traceStore tr_pure b = none := by
        by_contra hne
        have h1 := hdisj b (Option.isSome_iff_ne_none.mpr hne)
        rw [hp] at h1; cases h1
      have hcomb : combineStore (traceStore tr_pure) P_tx b = some d := by
        unfold combineStore; simp [htr_none, hp]
      have hupd : Function.update (combineStore (traceStore tr_pure) P_tx) b (some d) =
          combineStore (traceStore tr_pure) P_tx := by
        funext k'
        by_cases hk : k' = b
        · subst hk; rw [Function.update_self, hcomb]
        · exact Function.update_of_ne hk _ _
      simp only [hcomb, Option.getD_some, hupd, PMF.bind_const]
      apply (ih d tr_pure P_tx ((b, d) :: tr_ask) qs txParents hdisj htx).mono
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | none =>
      have hcomb : combineStore (traceStore tr_pure) P_tx b = tr_pure.lookup b := by
        unfold combineStore traceStore
        cases h : tr_pure.lookup b with
        | none => simp [hp]
        | some _ => simp
      rw [PMF.map_bind, PMF.map_bind]
      apply Close.bind_right (uniformOfFintype Digest) _ _ _ (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        have hl0 : (0 : ℝ) ≤ tr_pure.length := Nat.cast_nonneg _
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        exact div_nonneg (by positivity) hrad)
      intro d_fresh _
      set y := (tr_pure.lookup b).getD d_fresh
      have hcomb_upd : Function.update (combineStore (traceStore tr_pure) P_tx) b (some y) =
          combineStore (traceStore ((b, y) :: tr_pure)) P_tx := by
        funext k'
        by_cases hk : k' = b
        · subst hk
          rw [Function.update_self]
          unfold combineStore
          rw [traceStore_cons_self]
          rfl
        · rw [Function.update_of_ne hk]
          unfold combineStore
          rw [traceStore_cons_ne tr_pure y hk]
      have hdisj' : DisjointDom (traceStore ((b, y) :: tr_pure)) P_tx := by
        intro k' hk'
        by_cases hk : k' = b
        · subst hk; exact hp
        · rw [traceStore_cons_ne tr_pure y hk] at hk'
          exact hdisj k' hk'
      simp only [hcomb]
      rw [hcomb_upd]
      have hrec := ih y ((b, y) :: tr_pure) P_tx ((b, y) :: tr_ask) qs txParents hdisj' htx
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrec
      exact hrec.mono (le_of_eq (by push_cast; ring))
  | pay i k ih =>
    rename_i n' r'
    simp only [record, Wire.interact, coupledInteract]
    rw [simulate_eq_bind_simCore, PMF.bind_bind, PMF.map_bind, PMF.map_bind]
    apply Close.bind_right (simCoreLaw e) _ _ _ (by
      exact div_nonneg (by positivity) hrad)
    intro core _
    have htx_cons : TxOnly family P_tx (i :: qs) txParents := by
      intro k' hk'
      obtain ⟨h1, h2, h3, h4, h5⟩ := htx k' hk'
      refine ⟨h1, h2, h3, ?_, h5⟩
      rcases h4 with ⟨i', hi', hl, hs⟩ | h | h
      · exact Or.inl ⟨i', List.mem_cons_of_mem _ hi', hl, hs⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    cases core with
    | inr isScan =>
      have hpub : V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) (failed [] isScan) =
          combineStore (traceStore tr_pure) P_tx := by
        funext k'
        unfold V2.ZK.Campaign.Seeded.Online.publish failed released
        cases isScan <;> simp only [Option.isSome] <;>
          cases combineStore (traceStore tr_pure) P_tx k' <;> simp
      simp only [evalSimCore, PMF.bind_map, Function.comp_apply, hpub, PMF.bind_const, PMF.map_bind]
      apply (ih (serialise (failed [] isScan)) tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons).mono
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      simp only [evalSimCore, PMF.bind_map, Function.comp_apply, renderPayment, assemble, PMF.map_bind]
      cases hs : sampleOfZ e z with
      | none =>
        have hlhs : ∀ u : Schedule.Rest,
            conclude (publicLog (tape u z)
              (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
              e (statement (family i))) att = .failedScan := by
          intro u
          rw [conclude_publicLog_eq e (statement (family i)) u z _ att (tape u z) (fun _ => rfl), hs]
        have hpub : V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) .failedScan =
            combineStore (traceStore tr_pure) P_tx := by
          funext k'; unfold V2.ZK.Campaign.Seeded.Online.publish released
          cases combineStore (traceStore tr_pure) P_tx k' <;> simp
        have hlhs_bind :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              let o := conclude (publicLog (tape u z)
                (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                e (statement (family i))) att
              (Wire.interact e family (record (k (serialise o)) tr_ask (i :: qs))
                (V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView) =
            (Wire.interact e family (record (k (serialise .failedScan)) tr_ask (i :: qs))
              (combineStore (traceStore tr_pure) P_tx)).map projectView := by
          trans ((uniformOfFintype Schedule.Rest).bind fun _ =>
            (Wire.interact e family (record (k (serialise .failedScan)) tr_ask (i :: qs))
              (combineStore (traceStore tr_pure) P_tx)).map projectView)
          · apply congrArg (PMF.bind _)
            funext u
            dsimp only
            rw [hlhs u, hpub]
          · exact PMF.bind_const _ _
        have hrhs_bind :
            ((uniformOfFintype Schedule.Rest).bind fun _ =>
              (coupledInteract e family (k .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents).map
                (fun (st : SimState I) => (st.tr_ask, st.qs))) =
            (coupledInteract e family (k (serialise .failedScan)) tr_pure P_tx tr_ask (i :: qs) txParents).map
              (fun (st : SimState I) => (st.tr_ask, st.qs)) :=
          PMF.bind_const _ _
        dsimp only [att] at hlhs_bind
        rw [hlhs_bind, hrhs_bind]
        apply (ih (serialise .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents hdisj htx_cons).mono
        apply div_le_div_of_nonneg_right _ hrad
        push_cast; nlinarith
      | some s =>
        set vs := disclosedVerts s
        have hnd := disclosedVerts_nodup s
        have hvle := disclosedVerts_length_le s
        let f_real : Schedule.Rest → PMF (Exchange.Trace × List I) := fun u' =>
          let x := tape u' z
          let val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
          let o := Outcome.published att s (release (publicLog x val e (statement (family i))) att s)
          (Wire.interact e family (record (k (serialise o)) tr_ask (i :: qs))
            (V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView
        let f_coup : Schedule.Rest → PMF (Exchange.Trace × List I) := fun u' =>
          let x := tape u' z
          let val := decode e (replies (Wire.nodes x) att) (statement (family i)) z b y
          let ds : Words vs.length := fun idx => u'.2 (disclCoord att vs[idx])
          let res := evalMerkleDet val att vs x tr_pure (List.ofFn ds)
          let o := Outcome.published att s
            (release (publicLog res.1 val e (statement (family i))) att s)
          let P_tx' := publishTx (traceStore res.2.1) P_tx o
          let txParents' := txParentsOf e res.1 att ++ txParents
          (coupledInteract e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) txParents').map
            (fun st => (st.tr_ask, st.qs))
        have hlhs_eq :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              let o := conclude (publicLog (tape u z)
                (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                e (statement (family i))) att
              (Wire.interact e family (record (k (serialise o)) tr_ask (i :: qs))
                (V2.ZK.Campaign.Seeded.Online.publish (combineStore (traceStore tr_pure) P_tx) o)).map projectView) =
            (uniformOfFintype Schedule.Rest).bind f_real := by
          apply congrArg (PMF.bind _)
          funext u
          rw [conclude_publicLog_eq e (statement (family i)) u z _ att (tape u z) (fun _ => rfl), hs]
        have hmap_eval : ∀ (val : Fields) (vs' : List (Fin 3 × Vertex)) (x₀ : AllWords)
            (tr₀ : Exchange.Trace) (cont : AllWords → Exchange.Trace → PMF (SimState I)),
            (evalMerklePMF val att vs' x₀ tr₀ cont).map (fun st => (st.tr_ask, st.qs)) =
            evalMerklePMF val att vs' x₀ tr₀
              (fun x_fin tr_fin => (cont x_fin tr_fin).map (fun st => (st.tr_ask, st.qs))) := by
          intro val vs'
          induction vs' with
          | nil => intro _ _ _; rfl
          | cons p rem ih_m =>
            intro x₀ tr₀ cont
            rcases p with ⟨t', v'⟩
            simp only [evalMerklePMF, PMF.map_bind]
            apply congrArg (PMF.bind _)
            funext d_fresh
            exact ih_m _ _ _
        have hrhs_eq :
            ((uniformOfFintype Schedule.Rest).bind fun u =>
              (match some s with
              | none => coupledInteract e family (k .failedScan) tr_pure P_tx tr_ask (i :: qs) txParents
              | some s' =>
                let x₀ := tape u z
                let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
                evalMerklePMF val att (disclosedVerts s') x₀ tr_pure fun x_fin tr_fin =>
                  let o := Outcome.published att s'
                    (release (publicLog x_fin val e (statement (family i))) att s')
                  let P_tx' := publishTx (traceStore tr_fin) P_tx o
                  let txParents' := txParentsOf e x_fin att ++ txParents
                  coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents').map
                  (fun (st : SimState I) => (st.tr_ask, st.qs))) =
            (uniformOfFintype Schedule.Rest).bind f_coup := by
          rw [← uniform_patchRest att hnd f_coup]
          apply congrArg (PMF.bind _)
          funext u
          rw [hmap_eval, evalMerklePMF_eq_det]
          apply congrArg (PMF.bind _)
          funext ds
          set u' := patchRest att vs u ds
          have hrep : replies (Wire.nodes (tape u' z)) att = replies (Wire.nodes (tape u z)) att :=
            replies_patchRest att vs u ds z
          have hds_eq : (fun idx : Fin vs.length => u'.2 (disclCoord att vs[idx])) = ds := by
            funext idx; exact patchRest_at att hnd u ds idx
          have heval_indep :
              evalMerkleDet (decode e (replies (Wire.nodes (tape u z)) att) (statement (family i)) z b y)
                att vs (tape u z) tr_pure (List.ofFn ds) =
              evalMerkleDet (decode e (replies (Wire.nodes (tape u' z)) att) (statement (family i)) z b y)
                att vs (tape u' z) tr_pure (List.ofFn ds) := by
            rw [hrep]
            exact evalMerkleDet_indep_disclosed s _ att (tape u z) (tape u' z) tr_pure _
              (fun k' hk' => (tape_patchRest_eq_outside att vs u ds z hk').symm)
          dsimp only [f_coup]
          rw [hds_eq, ← heval_indep, hrep]
        rw [hlhs_eq, hrhs_eq]
        set B_rec : ℝ := 1124 * (n' : ℝ) * (((tr_pure.length : ℝ) + 1124) + (r' : ℝ) + 1124 * (n' : ℝ)) / (radix : ℝ)
        let badU : Schedule.Rest → Prop :=
          fun u' => ¬ FreshMerkleKeys e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s u'
        have hdist0 : ∀ u' : Schedule.Rest, ¬ badU u' →
            Close (f_real u') (f_coup u') B_rec := by
          intro u' hb
          have hfresh : FreshMerkleKeys e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s u' :=
            not_not.mp hb
          obtain ⟨hx_fin, _, _, _⟩ :=
            evalMerkleDet_fresh_eq e (statement (family i)) rs z b y s u' tr_pure hfresh
          obtain ⟨hcomb_eq, hdisj_fin, htx_fin⟩ :=
            combineStore_publish_eq family e i rs z b y s u' tr_pure P_tx qs txParents hdisj htx hfresh
          dsimp only [f_real, f_coup]
          dsimp only [att, vs] at hx_fin hcomb_eq ⊢
          rw [hx_fin, ← hcomb_eq]
          apply (ih _ _ _ tr_ask (i :: qs) _ hdisj_fin htx_fin).mono
          have hlen_fin :
              ((evalMerkleDet (decode e (replies (Wire.nodes (tape u' z)) att) (statement (family i)) z b y)
                att vs (tape u' z) tr_pure
                (List.ofFn (fun idx : Fin vs.length => u'.2 (disclCoord att vs[idx])))).2.1.length : ℝ) ≤
              (tr_pure.length : ℝ) + 1124 := by
            rw [(evalMerkleDet_length _ _ _ _ _ _).1]
            exact_mod_cast Nat.add_le_add_left hvle tr_pure.length
          apply div_le_div_of_nonneg_right _ hrad
          have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
          nlinarith
        have hB0 : 0 ≤ B_rec := div_nonneg (by positivity) hrad
        have hbad_le : chance (uniformOfFintype Schedule.Rest) badU ≤
            1124 * ((tr_pure.length : ℝ) + 1124) / (radix : ℝ) := by
          have h := chance_not_FreshMerkleKeys_le e (statement (family i)) (tr_pure.map Prod.fst) rs z b y s
          rwa [List.length_map] at h
        apply (Close.mixture_bad_le f_real f_coup badU B_rec _ hB0 hdist0 hbad_le).mono
        dsimp only [B_rec]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hrad
        push_cast
        have hr'0 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
        have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
        nlinarith

/-! ### Part 4: `TxDigestHit` bound in `coupledInteract` -/

def TxDigestHit {I : Type} (st : SimState I) : Prop :=
  ∃ kv ∈ st.tr_pure_mid, kv.2 ∈ st.txParents

def NewTxHit {I : Type} (tr_init : Exchange.Trace) (tx_init : List Digest)
    (st : SimState I) : Prop :=
  (∃ kv ∈ st.tr_pure_mid, kv.2 ∉ tr_init.map Prod.snd ∧ kv.2 ∈ st.txParents) ∨
  (∃ d ∈ tr_init.map Prod.snd, d ∈ st.txParents ∧ d ∉ tx_init)

theorem NewTxHit_nil_iff {I : Type} (st : SimState I) :
    NewTxHit [] [] st ↔ TxDigestHit st := by
  simp [NewTxHit, TxDigestHit]

theorem prob_txDigestHit_aux {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r)
    (tr_pure : Exchange.Trace) (P_tx : Store) (tr_ask : Exchange.Trace)
    (qs : List I) (txParents : List Digest) (m_done : ℕ)
    (htx_len : txParents.length ≤ 245 * m_done) :
    yes ((coupledInteract e family t tr_pure P_tx tr_ask qs txParents).map
          (fun st => decide (NewTxHit tr_pure txParents st))) ≤
      (245 * (m_done : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) +
       245 * (n : ℝ) * ((tr_pure.length : ℝ) + (r : ℝ) + 1124 * (n : ℝ))) / (radix : ℝ) := by
  have hrad : (0 : ℝ) ≤ radix := Nat.cast_nonneg _
  induction t generalizing tr_pure P_tx tr_ask qs txParents m_done with
  | done v =>
    have hfalse : ¬ NewTxHit tr_pure txParents ⟨tr_ask, qs, tr_pure, P_tx, txParents⟩ := by
      rintro (⟨kv, hkv, hnot, _⟩ | ⟨d, _, hd, hnot⟩)
      · exact hnot (List.mem_map.mpr ⟨kv, hkv, rfl⟩)
      · exact hnot hd
    have hmap : (coupledInteract e family (.done v) tr_pure P_tx tr_ask qs txParents).map
        (fun st => decide (NewTxHit tr_pure txParents st)) = PMF.pure false := by
      simp only [coupledInteract, PMF.map, PMF.pure_bind, Function.comp_apply, hfalse, decide_false]
    rw [hmap]
    simp only [yes, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, ENNReal.toReal_zero]
    exact div_nonneg (by positivity) hrad
  | ask b k ih =>
    rename_i n' r'
    simp only [coupledInteract]
    cases hp : P_tx b with
    | some d =>
      apply (ih d tr_pure P_tx ((b, d) :: tr_ask) qs txParents m_done htx_len).trans
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | none =>
      rw [PMF.map_bind]
      cases hlu : tr_pure.lookup b with
      | some y₀ =>
        have hy_mem : y₀ ∈ tr_pure.map Prod.snd :=
          List.mem_map.mpr ⟨(b, y₀), mem_of_lookup_eq_some hlu, rfl⟩
        simp only [Option.getD_some, PMF.bind_const]
        have himp : ∀ (st : SimState I), NewTxHit tr_pure txParents st →
            NewTxHit ((b, y₀) :: tr_pure) txParents st := by
          intro st h
          rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd, htx, hnot⟩
          · left
            refine ⟨kv, hkv, ?_, htx⟩
            intro hm
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact hnot hy_mem
            · exact hnot hm'
          · right
            exact ⟨d, by simp [hd], htx, hnot⟩
        refine (yes_pure_decide_le _ _ _ himp).trans ?_
        apply (ih y₀ ((b, y₀) :: tr_pure) P_tx ((b, y₀) :: tr_ask) qs txParents m_done htx_len).trans
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        apply div_le_div_of_nonneg_right _ hrad
        nlinarith
      | none =>
        have hstep0 : ∀ d_fresh : Digest, d_fresh ∉ txParents →
            yes ((coupledInteract e family (k d_fresh) ((b, d_fresh) :: tr_pure) P_tx
                  ((b, d_fresh) :: tr_ask) qs txParents).map
                  (fun st => decide (NewTxHit tr_pure txParents st))) ≤
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * (((tr_pure.length + 1 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) := by
          intro d_fresh hd
          have himp : ∀ (st : SimState I), NewTxHit tr_pure txParents st →
              NewTxHit ((b, d_fresh) :: tr_pure) txParents st := by
            intro st h
            rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
            · by_cases heq : kv.2 = d_fresh
              · right; exact ⟨d_fresh, by simp, heq ▸ htx, hd⟩
              · left; exact ⟨kv, hkv, by simp [heq, hnot], htx⟩
            · right; exact ⟨d, by simp [hd'], htx, hnot⟩
          refine (yes_pure_decide_le _ _ _ himp).trans ?_
          exact ih d_fresh ((b, d_fresh) :: tr_pure) P_tx ((b, d_fresh) :: tr_ask) qs txParents m_done htx_len
        simp only [Option.getD_none]
        refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ txParents) _ _
          (div_nonneg (by positivity) hrad) hstep0).trans ?_
        have hch_tx : chance (uniformOfFintype Digest) (fun d => d ∈ txParents) ≤
            245 * (m_done : ℝ) / (radix : ℝ) := by
          rw [chance_uniform_eq]
          have hcard : (Finset.univ.filter (fun d : Digest => d ∈ txParents)).card ≤ txParents.length :=
            (Finset.card_le_card (fun d hd => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢; exact hd)).trans
              (List.toFinset_card_le txParents)
          have hcardR : ((Finset.univ.filter (fun d : Digest => d ∈ txParents)).card : ℝ) ≤ 245 * (m_done : ℝ) := by
            exact_mod_cast hcard.trans htx_len
          rw [Fintype.card_fin]
          exact div_le_div_of_nonneg_right hcardR hrad
        have hsum_step : 245 * (m_done : ℝ) / (radix : ℝ) +
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * (((tr_pure.length + 1 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) ≤
            (245 * (m_done : ℝ) * (((r' + 1 : ℕ) : ℝ) + 1124 * (n' : ℝ)) +
             245 * (n' : ℝ) * ((tr_pure.length : ℝ) + ((r' + 1 : ℕ) : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ) := by
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ hrad
          push_cast; linarith
        linarith [hch_tx, hsum_step]
  | pay i k ih =>
    rename_i n' r'
    simp only [coupledInteract, PMF.map_bind]
    apply yes_bind_le (simCoreLaw e) _ _ (div_nonneg (by positivity) hrad)
    intro core _
    cases core with
    | inr isScan =>
      simp only [PMF.bind_const]
      apply (ih (serialise (failed [] isScan)) tr_pure P_tx tr_ask (i :: qs) txParents m_done htx_len).trans
      apply div_le_div_of_nonneg_right _ hrad
      push_cast; nlinarith
    | inl tuple =>
      rcases tuple with ⟨rs, z, b, y⟩
      set att := Fin.ofNat 8 rs.length
      cases hs : sampleOfZ e z with
      | none =>
        simp only [hs, PMF.bind_const]
        apply (ih .failedScan tr_pure P_tx tr_ask (i :: qs) txParents m_done htx_len).trans
        apply div_le_div_of_nonneg_right _ hrad
        push_cast; nlinarith
      | some s =>
        have heval_hit : ∀ (val : Fields) (vs : List (Fin 3 × Vertex)) (x_cur : AllWords)
            (tr_cur : Exchange.Trace) (tx_all : List Digest)
            (htx_all : tx_all.length ≤ 245 * (m_done + 1))
            (cont : AllWords → Exchange.Trace → PMF (SimState I))
            (B_cont : ℝ) (hB0 : 0 ≤ B_cont)
            (hcont : ∀ x_fin tr_fin, tr_fin.length = tr_cur.length + vs.length →
              yes ((cont x_fin tr_fin).map (fun st => decide (NewTxHit tr_fin tx_all st))) ≤ B_cont),
            yes ((evalMerklePMF val att vs x_cur tr_cur cont).map
                  (fun st => decide (NewTxHit tr_cur tx_all st))) ≤
              (vs.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_cont := by
          intro val vs
          induction vs with
          | nil =>
            intro x_cur tr_cur tx_all _ cont B_cont _ hcont
            simp only [evalMerklePMF, List.length_nil, Nat.cast_zero, zero_mul, zero_div, zero_add]
            exact hcont x_cur tr_cur (by simp)
          | cons p rem ih_m =>
            intro x_cur tr_cur tx_all htx_all cont B_cont hB0 hcont
            rcases p with ⟨t', v'⟩
            simp only [evalMerklePMF, PMF.map_bind]
            set km := Wire.tree x_cur val (att, t') v'
            cases hlu : tr_cur.lookup km with
            | some d₀ =>
              have hd_mem : d₀ ∈ tr_cur.map Prod.snd :=
                List.mem_map.mpr ⟨(km, d₀), mem_of_lookup_eq_some hlu, rfl⟩
              simp only [Option.getD_some, PMF.bind_const]
              have himp : ∀ (st : SimState I), NewTxHit tr_cur tx_all st →
                  NewTxHit ((km, d₀) :: tr_cur) tx_all st := by
                intro st h
                rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
                · left; refine ⟨kv, hkv, ?_, htx⟩
                  intro hm; simp only [List.map_cons, List.mem_cons] at hm
                  rcases hm with rfl | hm'
                  · exact hnot hd_mem
                  · exact hnot hm'
                · right; exact ⟨d, by simp [hd'], htx, hnot⟩
              refine (yes_pure_decide_le _ _ _ himp).trans ?_
              have hrec := ih_m
                (Function.update x_cur (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) d₀)
                ((km, d₀) :: tr_cur) tx_all htx_all cont B_cont hB0
                (fun xf tf hlen => hcont xf tf (by simp [List.length_cons] at hlen ⊢; omega))
              refine hrec.trans ?_
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              have hnn : (0 : ℝ) ≤ 245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) :=
                div_nonneg (by positivity) hrad
              have hdist_add : ((rem.length : ℝ) + 1) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) =
                  (rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) +
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) := by ring
              push_cast at hnn hdist_add ⊢
              linarith [hnn, hdist_add]
            | none =>
              simp only [Option.getD_none]
              have hstep0 : ∀ d_fresh : Digest, d_fresh ∉ tx_all →
                  yes ((evalMerklePMF val att rem
                        (Function.update x_cur (V2.ZK.Campaign.Seeded.Online.slot (.inl ((att, t'), v'))) d_fresh)
                        ((km, d_fresh) :: tr_cur) cont).map
                        (fun st => decide (NewTxHit tr_cur tx_all st))) ≤
                  ((rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_cont) := by
                intro d_fresh hd
                have himp : ∀ (st : SimState I), NewTxHit tr_cur tx_all st →
                    NewTxHit ((km, d_fresh) :: tr_cur) tx_all st := by
                  intro st h
                  rcases h with ⟨kv, hkv, hnot, htx⟩ | ⟨d, hd', htx, hnot⟩
                  · by_cases heq : kv.2 = d_fresh
                    · right; exact ⟨d_fresh, by simp, heq ▸ htx, hd⟩
                    · left; exact ⟨kv, hkv, by simp [heq, hnot], htx⟩
                  · right; exact ⟨d, by simp [hd'], htx, hnot⟩
                refine (yes_pure_decide_le _ _ _ himp).trans ?_
                exact ih_m _ ((km, d_fresh) :: tr_cur) tx_all htx_all cont B_cont hB0
                  (fun xf tf hlen => hcont xf tf (by simp [List.length_cons] at hlen ⊢; omega))
              refine (yes_bind_uniform_le_chance_add (fun d : Digest => d ∈ tx_all) _ _
                (add_nonneg (div_nonneg (by positivity) hrad) hB0) hstep0).trans ?_
              have hch : chance (uniformOfFintype Digest) (fun d => d ∈ tx_all) ≤
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) := by
                rw [chance_uniform_eq]
                have hcard : (Finset.univ.filter (fun d : Digest => d ∈ tx_all)).card ≤ tx_all.length :=
                  (Finset.card_le_card (fun d hd => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hd ⊢; exact hd)).trans
                    (List.toFinset_card_le tx_all)
                have hcardR : ((Finset.univ.filter (fun d : Digest => d ∈ tx_all)).card : ℝ) ≤
                    245 * ((m_done + 1 : ℕ) : ℝ) := by exact_mod_cast hcard.trans htx_all
                rw [Fintype.card_fin]
                exact div_le_div_of_nonneg_right hcardR hrad
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              have hdist_add : ((rem.length : ℝ) + 1) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) =
                  245 * ((m_done + 1 : ℕ) : ℝ) / (radix : ℝ) +
                  (rem.length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) := by ring
              push_cast at hch hdist_add ⊢
              linarith [hch, hdist_add]
        simp only [hs]
        set B_next : ℝ :=
          (245 * ((m_done + 1 : ℕ) : ℝ) * ((r' : ℝ) + 1124 * (n' : ℝ)) +
           245 * (n' : ℝ) * (((tr_pure.length + 1124 : ℕ) : ℝ) + (r' : ℝ) + 1124 * (n' : ℝ))) / (radix : ℝ)
        let hitPrior : Schedule.Rest → Prop := fun u =>
          ∃ d ∈ txParentsOf e (tape u z) att, d ∈ tr_pure.map Prod.snd
        have hu_bound0 : ∀ u : Schedule.Rest, ¬ hitPrior u →
            yes ((let x₀ := tape u z
              let val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents').map
                (fun st => decide (NewTxHit tr_pure txParents st))) ≤
            (1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_next) := by
          intro u hp_u
          set x₀ := tape u z
          set val := decode e (replies (Wire.nodes x₀) att) (statement (family i)) z b y
          set tx_new := txParentsOf e x₀ att
          set tx_all := tx_new ++ txParents
          have htx_all_len : tx_all.length ≤ 245 * (m_done + 1) := by
            dsimp only [tx_all, tx_new]
            rw [List.length_append]
            have h1 := txParentsOf_length_le e x₀ att
            omega
          have htx_eq : ∀ (vs' : List (Fin 3 × Vertex)) (x' : AllWords) (tr' : Exchange.Trace)
              (ds' : List Digest),
              (∀ j : Fin 245, x' (hashAt (att, j)) = x₀ (hashAt (att, j))) →
              txParentsOf e (evalMerkleDet val att vs' x' tr' ds').1 att = tx_new := by
            intro vs' x' tr' ds' hhash
            have hrep : replies (Wire.nodes (evalMerkleDet val att vs' x' tr' ds').1) att =
                replies (Wire.nodes x₀) att := by
              rw [replies_nodes_eq, replies_nodes_eq]
              funext j
              rw [evalMerkleDet_hashAt, hhash j]
            dsimp only [tx_new]
            unfold txParentsOf
            simp only [hrep]
          have himp_all : ∀ (st : SimState I), NewTxHit tr_pure txParents st → NewTxHit tr_pure tx_all st := by
            intro st h
            rcases h with h1 | ⟨d, hd, hst, hnot⟩
            · exact Or.inl h1
            · right
              refine ⟨d, hd, hst, ?_⟩
              intro hm
              rcases List.mem_append.mp hm with hm_new | hm_old
              · exact hp_u ⟨d, hm_new, hd⟩
              · exact hnot hm_old
          refine (yes_pure_decide_le _ _ _ himp_all).trans ?_
          have hcont_eq :
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure (fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                let txParents' := txParentsOf e x_fin att ++ txParents
                coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) txParents') =
              evalMerklePMF val att (disclosedVerts s) x₀ tr_pure (fun x_fin tr_fin =>
                let o := Outcome.published att s
                  (release (publicLog x_fin val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore tr_fin) P_tx o
                coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) tx_all) := by
            rw [evalMerklePMF_eq_det, evalMerklePMF_eq_det]
            have hfun : (fun ds : Words (disclosedVerts s).length =>
                let res := evalMerkleDet val att (disclosedVerts s) x₀ tr_pure (List.ofFn ds)
                let o := Outcome.published att s
                  (release (publicLog res.1 val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore res.2.1) P_tx o
                let txParents' := txParentsOf e res.1 att ++ txParents
                coupledInteract e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) txParents') =
              (fun ds : Words (disclosedVerts s).length =>
                let res := evalMerkleDet val att (disclosedVerts s) x₀ tr_pure (List.ofFn ds)
                let o := Outcome.published att s
                  (release (publicLog res.1 val e (statement (family i))) att s)
                let P_tx' := publishTx (traceStore res.2.1) P_tx o
                coupledInteract e family (k (serialise o)) res.2.1 P_tx' tr_ask (i :: qs) tx_all) := by
              funext ds
              have h1 := htx_eq (disclosedVerts s) x₀ tr_pure (List.ofFn ds) (fun _ => rfl)
              dsimp only
              rw [h1]
            rw [hfun]
          rw [hcont_eq]
          have hmain := heval_hit val (disclosedVerts s) x₀ tr_pure tx_all htx_all_len
            (fun x_fin tr_fin =>
              let o := Outcome.published att s
                (release (publicLog x_fin val e (statement (family i))) att s)
              let P_tx' := publishTx (traceStore tr_fin) P_tx o
              coupledInteract e family (k (serialise o)) tr_fin P_tx' tr_ask (i :: qs) tx_all)
            B_next (div_nonneg (by positivity) hrad)
            (fun x_fin tr_fin hlen_fin => by
              apply (ih _ tr_fin _ tr_ask (i :: qs) tx_all (m_done + 1) htx_all_len).trans
              dsimp only [B_next]
              apply div_le_div_of_nonneg_right _ hrad
              have hle_vs : (tr_fin.length : ℝ) ≤ (tr_pure.length : ℝ) + 1124 := by
                rw [hlen_fin]
                have := disclosedVerts_length_le s
                exact_mod_cast Nat.add_le_add_left this tr_pure.length
              push_cast
              have hn'0 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
              nlinarith)
          refine hmain.trans ?_
          have hvs_le : ((disclosedVerts s).length : ℝ) ≤ 1124 := by
            exact_mod_cast disclosedVerts_length_le s
          have hmul : ((disclosedVerts s).length : ℝ) * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) ≤
              1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvs_le (by positivity)) hrad
          linarith
        refine (yes_bind_uniform_le_chance_add hitPrior _ _
          (add_nonneg (div_nonneg (by positivity) hrad) (div_nonneg (by positivity) hrad))
          hu_bound0).trans ?_
        have hch_prior : chance (uniformOfFintype Schedule.Rest) hitPrior ≤
            245 * (tr_pure.length : ℝ) / (radix : ℝ) := by
          have h := chance_txParents_hit_le e z att (tr_pure.map Prod.snd)
          rwa [List.length_map] at h
        have hsum_pay : 245 * (tr_pure.length : ℝ) / (radix : ℝ) +
            (1124 * (245 * ((m_done + 1 : ℕ) : ℝ)) / (radix : ℝ) + B_next) ≤
            (245 * (m_done : ℝ) * ((r' : ℝ) + 1124 * ((n' + 1 : ℕ) : ℝ)) +
             245 * ((n' + 1 : ℕ) : ℝ) * ((tr_pure.length : ℝ) + (r' : ℝ) + 1124 * ((n' + 1 : ℕ) : ℝ))) / (radix : ℝ) := by
          dsimp only [B_next]
          rw [← add_div, ← add_div]
          apply div_le_div_of_nonneg_right _ hrad
          push_cast; linarith
        linarith [hch_prior, hsum_pay]

theorem prob_txDigestHit_le {I V : Type} (e : Fin orderF ≃ F) (family : I → PublicPayment)
    {n r : ℕ} (t : Client I V n r) :
    yes ((coupledInteract e family t [] start [] [] []).map (fun st => decide (TxDigestHit st))) ≤
      245 * (n : ℝ) * ((r : ℝ) + 1124 * (n : ℝ)) / (radix : ℝ) := by
  have h := prob_txDigestHit_aux e family t [] start [] [] [] 0 (by simp)
  have heq : (fun st : SimState I => decide (NewTxHit [] [] st)) =
      (fun st : SimState I => decide (TxDigestHit st)) := by
    funext st; simp only [NewTxHit_nil_iff]
  rw [heq] at h
  simpa using h

#print axioms Close_interact_coupled
#print axioms prob_txDigestHit_le

end V2.SimSound
