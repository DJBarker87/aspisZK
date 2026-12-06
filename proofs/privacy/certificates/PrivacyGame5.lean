import PrivacyGame4

/-! Finite classical games, per proof. Public shared addresses are fixed by
 the statement. Intentional rereads use the cache; `renew` labels the reads
 whose collisions are charged. The public ideal sampler is a kernel on the
 shared answers, not a witness-dependent publication marginal.
 Query trees include arbitrary adaptive optional queries and retained state;
 independent finite observer coins are averaged only after the pointwise hops. -/
noncomputable section
open Classical
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace PTOP.PrivacyGame.Chain

/-- `base` is used by the observer and at public shared addresses. -/
inductive Mode | base | cache | renew deriving DecidableEq

/-- A bounded adaptive query program; skip pads an unused query slot. -/
inductive Tree (A B Z : Type*) : ℕ → Type _
  | done (z : Z) : Tree A B Z 0
  | skip {n} (t : Tree A B Z n) : Tree A B Z (n+1)
  | ask {n} (mode : Mode) (a : A) (k : B → Tree A B Z n) : Tree A B Z (n+1)

variable {A B Z : Type*} [Fintype A] [Fintype B] [Nonempty B]

abbrev Cache (A B : Type*) := A → Option B

def complete (c : Cache A B) (h : A → B) (a : A) : B := (c a).getD (h a)

@[simp] theorem complete_none (h : A → B) : complete (fun _ : A => (none : Option B)) h = h := rfl

theorem complete_update (c : Cache A B) (h : A → B) (a : A) (b : B) :
    complete (Function.update c a (some b)) h = Function.update (complete c h) a b := by
  funext x
  by_cases hx : x = a <;> simp [complete, hx]

theorem complete_hit (c : Cache A B) (h : A → B) (a : A) (b : B)
    (hc : c a = some b) : Function.update c a (some b) = c := by
  exact Function.update_eq_self_iff.mpr hc.symm

def real : {n : ℕ} → Tree A B Z n → (A → B) → Z
  | _, .done z, _ => z
  | _, .skip t, h => real t h
  | _, .ask _ a k, h => real (k (h a)) h

/-- Consistent lazy sampling: every hit, including renew-labelled hits,
 reuses the cache. `base` misses use H; other misses use the next tape cell. -/
def cached : {n : ℕ} → Tree A B Z n → Cache A B →
    (Fin n → B) → (A → B) → Z × Cache A B
  | _, .done z, c, _, _ => (z,c)
  | _, .skip t, c, u, h => cached t c (Fin.tail u) h
  | _, .ask m a k, c, u, h =>
    let b := (c a).getD (if m = .base then h a else u 0)
    cached (k b) (Function.update c a (some b)) (Fin.tail u) h

def cachedView {n} (t : Tree A B Z n) (c : Cache A B)
    (u : Fin n → B) (h : A → B) : Z × (A → B) :=
  let r := cached t c u h
  (r.1, complete r.2 h)

theorem complete_congr_update (c : Cache A B) (h h' : A → B)
    (eq : complete c h = complete c h') (a : A) (b : B) :
    complete (Function.update c a (some b)) h =
      complete (Function.update c a (some b)) h' := by
  simp only [complete_update, eq]

/-- Once a coordinate is cached, changing its unused baseline value has
 no effect on the entire run and completed oracle. -/
theorem cached_congr {n} (t : Tree A B Z n) (c : Cache A B)
    (u : Fin n → B) (h h' : A → B) (eq : complete c h = complete c h') :
    cachedView t c u h = cachedView t c u h' := by
  induction t generalizing c with
  | done z => exact congrArg (fun f => (z,f)) eq
  | skip t ih => exact ih c (Fin.tail u) eq
  | ask m a k ih =>
    have hb : (c a).getD (if m = .base then h a else u 0) =
        (c a).getD (if m = .base then h' a else u 0) := by
      cases hc : c a with
      | some b => simp [hc]
      | none =>
        have he := congrFun eq a
        simp only [complete, hc, Option.getD_none] at he
        simp [hc, he]
    simp only [cachedView, cached]
    rw [hb]
    exact ih _ _ _ (complete_congr_update c h h' eq a _)

theorem complete_cached_coordinate (c : Cache A B) (h : A → B) (a : A) (b v : B) :
    complete (Function.update c a (some b)) (Function.update h a v) =
      complete (Function.update c a (some b)) h := by
  funext x
  by_cases hx : x = a <;> simp [complete, hx]

/-- The consistent-cache random-oracle theorem, including ALL repeats and
 the entire final oracle, with an arbitrary already-fixed cache. -/
theorem cached_expectation {n} (t : Tree A B Z n) (c : Cache A B)
    (test : Z × (A → B) → ℚ) :
    average (fun h => test (real t (complete c h), complete c h)) =
      average (fun u : Fin n → B => average (fun h => test (cachedView t c u h))) := by
  induction t generalizing c with
  | done z => simp only [real, cachedView, cached, average_const]
  | skip t ih =>
    rw [average_tape_succ]
    change average (fun h => test (real t (complete c h), complete c h)) =
      average (fun _b : B => average (fun u => average (fun h => test (cachedView t c u h))))
    simp only [average_const]
    exact ih c
  | ask m a k ih =>
    rw [average_tape_succ]
    cases hc : c a with
    | some b =>
      have hu := complete_hit c (fun _ => b) a b hc
      simp only [real, complete, hc, Option.getD_some, cachedView, cached, hu,
        Fin.tail_cons]
      change average (fun h => test (real (k b) (complete c h), complete c h)) = _
      rw [ih b c]
      simp only [average_const]
      rfl
    | none =>
      let c' := fun b => Function.update c a (some b)
      have promote (b : B) (h : A → B) (he : h a = b) : complete (c' b) h = complete c h := by
        funext x
        by_cases hx : x = a <;> simp [c', complete, hx, hc, he]
      have left : average (fun h => test (real (.ask m a k) (complete c h), complete c h)) =
          average (fun b => average (fun h =>
            test (real (k b) (complete (c' b) h), complete (c' b) h))) := by
        calc
          _ = average (fun h => test (real (k (h a)) (complete (c' (h a)) h),
              complete (c' (h a)) h)) := by
            apply congrArg average; funext h
            simp only [real, complete, hc, Option.getD_none]
            rw [promote (h a) h rfl]
          _ = _ := average_read a (fun (b : B) (h : A → B) =>
            test (real (k b) (complete (c' b) h), complete (c' b) h)) (by
            intro b h v
            change test (real (k b) (complete (Function.update c a (some b)) (Function.update h a v)), _) = _
            rw [complete_cached_coordinate])
      rw [left]
      simp only [cachedView, cached, hc, Option.getD_none, Fin.tail_cons]
      by_cases hm : m = .base
      · simp only [hm, ↓reduceIte, average_const]
        change average (fun b => average (fun h => test (real (k b) (complete (c' b) h), complete (c' b) h))) =
          average (fun u => average (fun h => test (cachedView (k (h a)) (c' (h a)) u h)))
        simp_rw [ih]
        rw [average_comm]
        apply congrArg average; funext u
        symm
        exact average_read a (fun b h => test (cachedView (k b) (c' b) u h)) (by
          intro b h v
          rw [cached_congr (k b) (c' b) u _ h (complete_cached_coordinate c h a b v)])
      · simp only [hm, ↓reduceIte, Fin.cons_zero]
        apply congrArg average; funext b
        exact ih b (c' b)

/-- Baseline prefix evaluation retains every answer in the cache. -/
def eager : {n : ℕ} → Tree A B Z n → Cache A B → (A → B) → Z × Cache A B
  | _, .done z, c, _ => (z,c)
  | _, .skip t, c, h => eager t c h
  | _, .ask _ a k, c, h =>
    let b := complete c h a
    eager (k b) (Function.update c a (some b)) h

theorem eager_complete {n} (t : Tree A B Z n) (c : Cache A B) (h : A → B) :
    complete (eager t c h).2 h = complete c h := by
  induction t generalizing c with
  | done z => rfl
  | skip t ih => exact ih c
  | ask m a k ih =>
    simp only [eager]
    rw [ih, complete_update]
    exact Function.update_eq_self_iff.mpr rfl

theorem eager_real {n} (t : Tree A B Z n) (c : Cache A B) (h : A → B) :
    (eager t c h).1 = real t (complete c h) := by
  induction t generalizing c with
  | done z => rfl
  | skip t ih => exact ih c
  | ask m a k ih =>
    simp only [eager, real]
    rw [ih, complete_update, Function.update_eq_self]

theorem eager_congr {n} (t : Tree A B Z n) (c : Cache A B) (h h' : A → B)
    (eq : complete c h = complete c h') : eager t c h = eager t c h' := by
  induction t generalizing c with
  | done z => rfl
  | skip t ih => exact ih c eq
  | ask m a k ih =>
    simp only [eager, eq]
    exact ih _ _ (complete_congr_update c h h' eq a _)

variable {R Pi : Type*}

def pipeline {q n} (pre : Tree A B R q) (p : Tree A B Pi n)
    (c : Cache A B) (u : Fin n → B) (h : A → B) : R × (Pi × (A → B)) :=
  let r := eager pre c h
  (r.1, cachedView p r.2 u h)

theorem pipeline_congr {q n} (pre : Tree A B R q) (p : Tree A B Pi n)
    (c : Cache A B) (u : Fin n → B) (h h' : A → B)
    (eq : complete c h = complete c h') : pipeline pre p c u h = pipeline pre p c u h' := by
  have he := eager_congr pre c h h' eq
  have hf : complete (eager pre c h').2 h = complete (eager pre c h').2 h' := by
    rw [← he, eager_complete, he, eager_complete]
    exact eq
  simp only [pipeline, he, cached_congr p _ u h h' hf]

/-- Deferred sampling AFTER any adaptive baseline prefix. This is the exact
 D1-cache law, including D1's retained state and the complete final oracle. -/
theorem prefix_expectation {q n} (pre : Tree A B R q) (p : Tree A B Pi n)
    (c : Cache A B) (test : R × (Pi × (A → B)) → ℚ) :
    average (fun h => test (real pre (complete c h),
      real p (complete c h), complete c h)) =
    average (fun u : Fin n → B => average (fun h => test (pipeline pre p c u h))) := by
  induction pre generalizing c with
  | done r => exact cached_expectation p c (fun z => test (r,z))
  | skip t ih => exact ih c
  | ask m a k ih =>
    cases hc : c a with
    | some b =>
      have hu := complete_hit c (fun _ => b) a b hc
      simpa only [real, complete, hc, Option.getD_some, pipeline, eager, hu]
        using ih b c
    | none =>
      let c' := fun b => Function.update c a (some b)
      have promote (h : A → B) : complete (c' (h a)) h = complete c h := by
        funext x
        by_cases hx : x = a <;> simp [c', complete, hx, hc]
      have left : average (fun h => test (real (.ask m a k) (complete c h),
          real p (complete c h), complete c h)) =
          average (fun b => average (fun h => test (real (k b) (complete (c' b) h),
            real p (complete (c' b) h), complete (c' b) h))) := by
        calc
          _ = average (fun h => test (real (k (h a)) (complete (c' (h a)) h),
              real p (complete (c' (h a)) h), complete (c' (h a)) h)) := by
            apply congrArg average; funext h
            rw [promote]
            simp only [real, complete, hc, Option.getD_none]
          _ = _ := average_read a (fun (b : B) (h : A → B) =>
            test (real (k b) (complete (c' b) h), real p (complete (c' b) h), complete (c' b) h))
            (by intro b h v; change test (_, _, complete (Function.update c a (some b)) (Function.update h a v)) = _
                rw [complete_cached_coordinate])
      rw [left]
      simp_rw [ih]
      rw [average_comm]
      apply congrArg average; funext u
      symm
      simpa only [pipeline, eager, complete, hc, Option.getD_none, c'] using
        average_read a (fun b h => test (pipeline (k b) p (c' b) u h)) (by
          intro b h v
          rw [pipeline_congr (k b) p (c' b) u _ h (complete_cached_coordinate c h a b v)])

/-- Public address classification takes precedence over the refresh label. -/
def sharedTree (S : Finset A) : {n : ℕ} → Tree A B Z n → Tree A B Z n
  | _, .done z => .done z
  | _, .skip t => .skip (sharedTree S t)
  | _, .ask m a k => .ask (if a ∈ S then .base else if m = .renew then .renew else .cache)
      a (fun b => sharedTree S (k b))

def sharedContext (S : Finset A) (h : A → B) : (↥S → B) := fun a => h a

def sharedTable (S : Finset A) (sigma : ↥S → B) : A → B :=
  fun a => if ha : a ∈ S then sigma ⟨a,ha⟩ else Classical.choice inferInstance

/-- Fresh run, with explicit intentional cache reuse. Alias records only a
 renew-labelled non-shared read which already has a cache entry. `reads` is
 the set of all non-shared addresses, including intentional repetitions. -/
structure FreshResult (A B Z : Type*) where
  output : Z
  cache : Cache A B
  reads : Finset A
  aliased : Bool

def fresh (S : Finset A) : {n : ℕ} → Tree A B Z n → Cache A B →
    (Fin n → B) → (↥S → B) → FreshResult A B Z
  | _, .done z, c, _, _ => ⟨z,c,∅,false⟩
  | _, .skip t, c, u, sigma => fresh S t c (Fin.tail u) sigma
  | _, .ask m a k, c, u, sigma =>
    let b := if ha : a ∈ S then sigma ⟨a,ha⟩ else
      if m = .renew then u 0 else (c a).getD (u 0)
    let r := fresh S (k b) (Function.update c a (some b)) (Fin.tail u) sigma
    ⟨r.output, r.cache, if a ∈ S then r.reads else insert a r.reads,
      ((!decide (a ∈ S) && decide (m = .renew) && (c a).isSome) || r.aliased)⟩

/-- Coverage includes every programmed address, even a putative unread one.
 The classification is observer-free and made on the fresh run. -/
structure B1 {n} (S : Finset A) (p : Tree A B Pi n)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) : Prop where
  coverage : ∀ sigma u a b,
    det (fresh S p (fun _ => none) u sigma).output a = some b ↔
      mark (fresh S p (fun _ => none) u sigma).output a ∧
      (fresh S p (fun _ => none) u sigma).cache a = some b
  marked_read : ∀ sigma u a,
    mark (fresh S p (fun _ => none) u sigma).output a →
      a ∈ (fresh S p (fun _ => none) u sigma).reads
  shared_disjoint : ∀ pi a, a ∈ S → det pi a = none

def CacheRel (D : Finset A) (h : A → B) (c d : Cache A B) : Prop :=
  complete c h = complete d h ∧ ∀ a, a ∉ D → c a = d a

theorem cacheRel_update (D : Finset A) (h : A → B) (c d : Cache A B)
    (rel : CacheRel D h c d) (a : A) (b : B) :
    CacheRel D h (Function.update c a (some b)) (Function.update d a (some b)) := by
  constructor
  · simp only [complete_update, rel.1]
  · intro x hx
    by_cases he : x = a <;> simp [he, rel.2 x hx]

/-- At shared coordinates the fresh run keeps exactly the shared baseline. -/
theorem shared_update (S : Finset A) (h : A → B) (c : Cache A B)
    (ok : ∀ a ∈ S, complete c h a = h a) (a : A) (b : B)
    (hb : a ∈ S → b = h a) :
    ∀ x ∈ S, complete (Function.update c a (some b)) h x = h x := by
  intro x hx
  by_cases he : x = a
  · subst x; simp [complete, hb hx]
  · simpa [complete_update, he] using ok x hx

/-- Deterministic common-space coupling. The caches may initially differ
 at D1's addresses, but complete to the SAME table there. -/
theorem cached_fresh_safe {n} (S D : Finset A) (p : Tree A B Pi n)
    (h : A → B) (u : Fin n → B) (c d : Cache A B)
    (rel : CacheRel D h c d)
    (ok : ∀ a ∈ S, complete d h a = h a)
    (ha : (fresh S p d u (sharedContext S h)).aliased = false)
    (hp : ∀ a ∈ (fresh S p d u (sharedContext S h)).reads, a ∉ D) :
    cachedView (sharedTree S p) c u h =
      ((fresh S p d u (sharedContext S h)).output,
       complete (fresh S p d u (sharedContext S h)).cache h) := by
  induction p generalizing c d with
  | done z => exact congrArg (fun f => (z,f)) rel.1
  | skip t ih => exact ih (Fin.tail u) c d rel ok ha hp
  | ask m a k ih =>
    let b := if hs : a ∈ S then h a else if m = .renew then u 0 else (d a).getD (u 0)
    let d' := Function.update d a (some b)
    let r := fresh S (k b) d' (Fin.tail u) (sharedContext S h)
    have hf : fresh S (.ask m a k) d u (sharedContext S h) =
        ⟨r.output,r.cache,if a ∈ S then r.reads else insert a r.reads,
          ((!decide (a ∈ S) && decide (m = .renew) && (d a).isSome) || r.aliased)⟩ := by
      rfl
    rw [hf] at ha hp ⊢
    have ht : r.aliased = false := by
      exact (Bool.or_eq_false_iff.mp ha).2
    have hpt : ∀ x ∈ r.reads, x ∉ D := by
      intro x hx
      apply hp x
      by_cases hs : a ∈ S <;> simp [hs, hx]
    have hb : (c a).getD
        (if (if a ∈ S then Mode.base else if m = .renew then Mode.renew else Mode.cache) = .base
          then h a else u 0) = b := by
      by_cases hs : a ∈ S
      · have he := congrFun rel.1 a
        have hh : (c a).getD (h a) = h a := he.trans (ok a hs)
        simpa [hs, b] using hh
      · have hn : a ∉ D := hp a (by simp [hs])
        have he := rel.2 a hn
        by_cases hm : m = .renew
        · have hd : d a = none := by
            cases hd : d a with
            | none => rfl
            | some v => simp [hs, hm, hd] at ha
          simp [hs, hm, he, hd, b]
        · simp [hs, hm, he, b]
    have hok : ∀ x ∈ S, complete d' h x = h x :=
      shared_update S h d ok a b (by intro hs; simp [b, hs])
    have hi := ih b (Fin.tail u) (Function.update c a (some b)) d'
      (cacheRel_update D h c d rel a b) hok ht hpt
    simpa only [cachedView, sharedTree, cached, hb] using hi

/-- Every bounded adaptive two-phase observer, with arbitrary retained state.
 Both phases permit skip slots. A total-Q observer embeds by padding each
 phase to Q and retaining its stopping counter; this class also permits the
 stronger separate Q1/Q2 budgets. No observer-specific premise is imposed. -/
structure TwoPhase (A B Pi R : Type*) (Q1 Q2 : ℕ) where
  before : Tree A B R Q1
  after : Pi → R → Tree A B Bool Q2

variable [Fintype Pi]

abbrev Tape (B C : Type*) (N : ℕ) := C × (Fin N → B)
abbrev Space (A B C : Type*) (N : ℕ) := (A → B) × Tape B C N

def weight {C : Type*} [Fintype C] {N} : Space A B C N → ℚ :=
  productWeight uniform uniform

def firstCache {q} (pre : Tree A B R q) (h : A → B) : Cache A B :=
  (eager pre (fun _ => none) h).2

def firstSet {q} (pre : Tree A B R q) (h : A → B) : Finset A :=
  Finset.univ.filter (fun a => (firstCache pre h a).isSome = true)

def G0 {C : Type*} {N Q1 Q2} (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  real (d.after (real (p x.2.1) x.1) (real d.before x.1)) x.1

def G1 {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  let r := pipeline d.before (sharedTree S (p x.2.1)) (fun _ => none) x.2.2 x.1
  real (d.after r.2.1 r.1) r.2.2

def freshRun {C : Type*} {N} (S : Finset A) (p : C → Tree A B Pi N)
    (x : Space A B C N) := fresh S (p x.2.1) (fun _ => none) x.2.2 (sharedContext S x.1)

def G2 {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  let r := freshRun S p x
  real (d.after r.output (real d.before x.1)) (complete r.cache x.1)

def removed (det : Pi → A → Option B) (pi : Pi) (c : Cache A B) (h : A → B) : A → B :=
  fun a => if (det pi a).isSome then complete c h a else h a

def G3 {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (det : Pi → A → Option B) (d : TwoPhase A B Pi R Q1 Q2)
    (x : Space A B C N) : Bool :=
  let r := freshRun S p x
  real (d.after r.output (real d.before x.1)) (removed det r.output r.cache x.1)

/-- G4 has no prover or witness argument. The shared oracle context is read
 publicly, pi is sampled from pub(context), and only det(pi) is programmed. -/
def idealW (S : Finset A) (pub : (↥S → B) → Pi → ℚ) (x : (A → B) × Pi) : ℚ :=
  uniform x.1 * pub (sharedContext S x.1) x.2

def G4 {Q1 Q2} (det : Pi → A → Option B)
    (d : TwoPhase A B Pi R Q1 Q2) (x : (A → B) × Pi) : Bool :=
  real (d.after x.2 (real d.before x.1)) (programmed det x.2 x.1)

def Alias {C : Type*} {N} (S : Finset A) (p : C → Tree A B Pi N)
    (x : Space A B C N) : Prop := (freshRun S p x).aliased = true

def PreAny {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Prop :=
  ∃ a ∈ (freshRun S p x).reads, a ∈ firstSet d.before x.1

/-- Postpublication hidden-address event, on the common fresh experiment. -/
def Hidden (S : Finset A) (det : Pi → A → Option B) (pi : Pi)
    (c : Cache A B) (a : A) : Prop := a ∉ S ∧ c a ≠ none ∧ det pi a = none

def touchedTree (bad : A → Prop) : {n : ℕ} → Tree A B Z n → (A → B) → Prop
  | _, .done _, _ => False
  | _, .skip t, h => touchedTree bad t h
  | _, .ask _ a k, h => bad a ∨ touchedTree bad (k (h a)) h

def Hit {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (det : Pi → A → Option B) (d : TwoPhase A B Pi R Q1 Q2)
    (x : Space A B C N) : Prop :=
  let r := freshRun S p x
  touchedTree (Hidden S det r.output r.cache)
    (d.after r.output (real d.before x.1)) (complete r.cache x.1)

theorem real_sharedTree {n} (S : Finset A) (p : Tree A B Z n) (h : A → B) :
    real (sharedTree S p) h = real p h := by
  induction p with
  | done z => rfl
  | skip t ih => exact ih
  | ask m a k ih => exact ih (h a)

theorem mass_uniform_average {X : Type*} [Fintype X] (e : X → Prop) :
    mass (uniform (X := X)) e = average (fun x => if e x then 1 else 0) := by
  simp only [mass, average, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [uniform]

theorem weight_uniform {C : Type*} [Fintype C] {N} :
    weight (A := A) (B := B) (C := C) (N := N) = uniform := by
  funext x
  simp [weight, productWeight, uniform, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm, mul_comm, mul_left_comm, mul_assoc]

theorem common_average {C : Type*} [Fintype C] {N} (e : Space A B C N → Prop) :
    mass weight e = average (fun c : C => average (fun u : Fin N → B =>
      average (fun h : A → B => if e (h,c,u) then 1 else 0))) := by
  rw [weight_uniform, mass_uniform_average, average_prod, average_comm]
  exact average_prod _

def bit : Bool → ℚ | true => 1 | false => 0

theorem common_output {C : Type*} [Fintype C] {N} (out : Space A B C N → Bool) :
    mass weight (fun x => out x = true) = average (fun c : C => average (fun u : Fin N → B =>
      average (fun h : A → B => bit (out (h,c,u))))) := by
  rw [common_average]
  apply congrArg average; funext c
  apply congrArg average; funext u
  apply congrArg average; funext h
  cases out (h,c,u) <;> simp [bit]

/-- Exact first hop: D1's complete adaptive answer cache is retained. -/
theorem hop01 {C : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Finset A) (p : C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) :
    mass weight (fun x => G0 p d x = true) =
      mass weight (fun x => G1 S p d x = true) := by
  rw [common_output, common_output]
  apply congrArg average; funext c
  have he := prefix_expectation d.before (sharedTree S (p c)) (fun _ => none)
    (fun z => bit (real (d.after z.2.1 z.1) z.2.2))
  simpa only [G0, G1, complete_none, real_sharedTree, average_const] using he

theorem initial_cache_rel {q} (pre : Tree A B R q) (h : A → B) :
    CacheRel (firstSet pre h) h (firstCache pre h) (fun _ => none) := by
  constructor
  · simpa only [firstCache, complete, Option.getD_none] using eager_complete pre (fun _ => none) h
  · intro a ha
    cases he : firstCache pre h a with
    | none => rfl
    | some b => exact False.elim (ha (by simp [firstSet, he]))

theorem hop12_point {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N)
    (off : ¬(Alias S p x ∨ PreAny S p d x)) : G1 S p d x = G2 S p d x := by
  have ha : (freshRun S p x).aliased = false := by
    cases he : (freshRun S p x).aliased
    · rfl
    · exact False.elim (off (Or.inl he))
  have hp : ∀ a ∈ (freshRun S p x).reads, a ∉ firstSet d.before x.1 := by
    intro a hr hd; exact off (Or.inr ⟨a,hr,hd⟩)
  have he := cached_fresh_safe S (firstSet d.before x.1) (p x.2.1) x.1 x.2.2
    (firstCache d.before x.1) (fun _ => none) (initial_cache_rel d.before x.1)
    (by intro a _; rfl) ha hp
  have hf := congrArg (fun z : Pi × (A → B) =>
    real (d.after z.1 (real d.before x.1)) z.2) he
  simpa only [G1, G2, pipeline, firstCache, cachedView, freshRun, eager_real,
    complete_none] using hf

theorem fresh_shared_complete {n} (S : Finset A) (p : Tree A B Z n)
    (h : A → B) (c : Cache A B) (u : Fin n → B)
    (ok : ∀ a ∈ S, complete c h a = h a) :
    ∀ a ∈ S, complete (fresh S p c u (sharedContext S h)).cache h a = h a := by
  induction p generalizing c with
  | done z => exact ok
  | skip t ih => exact ih c (Fin.tail u) ok
  | ask m a k ih =>
    apply ih
    apply shared_update S h c ok
    intro ha
    simp [ha, sharedContext]

theorem tree_off {n} (t : Tree A B Z n) (bad : A → Prop) (h k : A → B)
    (agree : ∀ a, ¬bad a → h a = k a) (off : ¬touchedTree bad t h) :
    real t h = real t k := by
  induction t with
  | done z => rfl
  | skip t ih => exact ih off
  | ask m a next ih =>
    have hn : ¬bad a := fun ha => off (Or.inl ha)
    have ht : ¬touchedTree bad (next (h a)) h := fun hh => off (Or.inr hh)
    simp only [real, ← agree a hn]
    exact ih (h a) ht

theorem hop23_point {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (det : Pi → A → Option B) (d : TwoPhase A B Pi R Q1 Q2)
    (x : Space A B C N) (off : ¬Hit S p det d x) : G2 S p d x = G3 S p det d x := by
  apply tree_off _ (Hidden S det (freshRun S p x).output (freshRun S p x).cache) _ _ _ off
  intro a hn
  by_cases hd : det (freshRun S p x).output a = none
  · by_cases hs : a ∈ S
    · have he := fresh_shared_complete S (p x.2.1) x.1 (fun _ => none) x.2.2
        (by intro _ _; rfl) a hs
      have hr : removed det (freshRun S p x).output (freshRun S p x).cache x.1 a = x.1 a := by
        simp [removed, hd]
      rw [hr]
      exact he
    · have hc : (freshRun S p x).cache a = none := by
        by_contra hc; exact hn ⟨hs,hc,hd⟩
      simp [removed, hd, complete, hc]
  · cases he : det (freshRun S p x).output a with
    | none => exact False.elim (hd he)
    | some b => simp [removed, he]

def T1 {C W : Type*} [Fintype C] {N} (S : Finset A)
    (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) : Prop :=
  ∀ w, valid w → ∀ sigma,
    SameLaw (uniform (X := Tape B C N))
      (fun z => (fresh S (family w z.1) (fun _ => none) z.2 sigma).output) (pub sigma) id

theorem removed_programmed {C : Type*} {N} (S : Finset A) (p : C → Tree A B Pi N)
    (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (b1 : ∀ c, B1 S (p c) mark det) (x : Space A B C N) :
    removed det (freshRun S p x).output (freshRun S p x).cache x.1 =
      programmed det (freshRun S p x).output x.1 := by
  funext a
  cases hd : det (freshRun S p x).output a with
  | none => simp [removed, programmed, hd]
  | some b =>
    have hc := ((b1 x.2.1).coverage (sharedContext S x.1) x.2.2 a b).mp hd |>.2
    change (freshRun S p x).cache a = some b at hc
    simp [removed, programmed, hd, complete, hc]

theorem mass_kernel (S : Finset A) (pub : (↥S → B) → Pi → ℚ)
    (e : ((A → B) × Pi) → Prop) :
    mass (idealW S pub) e = ∑ h, uniform h * mass (pub (sharedContext S h)) (fun pi => e (h,pi)) := by
  simp only [mass, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro pi _
  split_ifs <;> simp [idealW]

/-- Exact last hop, CONDITIONAL on shared answers. B2 is unnecessary. -/
theorem hop34 {C W : Type*} [Fintype C] {N Q1 Q2} (S : Finset A)
    (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (t1 : T1 S family valid pub)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (w : W) (hw : valid w) (d : TwoPhase A B Pi R Q1 Q2) :
    mass weight (fun x => G3 S (family w) det d x = true) =
      mass (idealW S pub) (fun x => G4 det d x = true) := by
  rw [weight, mass_product, mass_kernel]
  apply Finset.sum_congr rfl; intro h _
  congr 1
  have he := law_event (t1 w hw (sharedContext S h))
    (fun pi => G4 det d (h,pi) = true)
  calc
    _ = mass uniform (fun z : Tape B C N => G4 det d (h,
        (fresh S (family w z.1) (fun _ => none) z.2 (sharedContext S h)).output) = true) := by
      apply Finset.sum_congr rfl; intro z _
      have hh := removed_programmed S (family w) mark det (b1 w hw) (h,z)
      have ho : G3 S (family w) det d (h,z) =
          G4 det d (h,(fresh S (family w z.1) (fun _ => none) z.2 (sharedContext S h)).output) := by
        exact congrArg (fun oracle => real (d.after (freshRun S (family w) (h,z)).output
          (real d.before h)) oracle) hh
      by_cases hx : G3 S (family w) det d (h,z) = true
      · have hy := ho ▸ hx
        simp only [hx, hy, ↓reduceIte]
      · have hy : G4 det d (h,(fresh S (family w z.1) (fun _ => none) z.2
            (sharedContext S h)).output) ≠ true := by rw [← ho]; exact hx
        simp only [hx, hy, ↓reduceIte]
    _ = _ := by simpa only [id_eq] using he

/-- Identical-until-bad on ONE finite probability space. -/
theorem common_bound {X : Type*} [Fintype X] (v : X → ℚ) (hv : ∀ x, 0 ≤ v x)
    (e f bad : X → Prop) (off : ∀ x, ¬bad x → (e x ↔ f x)) :
    |mass v e - mass v f| ≤ mass v bad := by
  simpa only [or_false] using identical_until_bad v v hv hv e f f bad
    (fun _ => False) (fun _ => False) off rfl rfl

theorem weight_nonneg {C : Type*} [Fintype C] {N} :
    ∀ x : Space A B C N, 0 ≤ weight x := by
  intro x
  rw [weight_uniform]
  exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem privacy_chain_at {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (t1 : T1 S family valid pub)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (w : W) (hw : valid w) (d : TwoPhase A B Pi R Q1 Q2) :
    |mass weight (fun x => G0 (family w) d x = true) -
      mass (idealW S pub) (fun x => G4 det d x = true)| ≤
      mass weight (Alias S (family w)) + mass weight (PreAny S (family w) d) +
        mass weight (Hit S (family w) det d) := by
  rw [hop01 S (family w) d, ← hop34 S family valid pub mark det t1 b1 w hw d]
  have h12 := common_bound weight weight_nonneg
    (fun x => G1 S (family w) d x = true) (fun x => G2 S (family w) d x = true)
    (fun x => Alias S (family w) x ∨ PreAny S (family w) d x)
    (fun x hx => by rw [hop12_point S (family w) d x hx])
  have h23 := common_bound weight weight_nonneg
    (fun x => G2 S (family w) d x = true) (fun x => G3 S (family w) det d x = true)
    (Hit S (family w) det d)
    (fun x hx => by rw [hop23_point S (family w) det d x hx])
  exact (abs_sub_le _ _ _).trans (add_le_add (h12.trans (mass_union weight weight_nonneg _ _)) h23)

/-- The public kernel and all structural hypotheses precede the witness and
 ALL randomized two-phase observers. No unproved hop is a premise. -/
theorem privacy_chain {C W O : Type*} [Fintype C] [Nonempty C] [Fintype O] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (t1 : T1 S family valid pub)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o) :
    ∀ w, valid w → ∀ d : O → TwoPhase A B Pi R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0 (family w) (d z.1) z.2 = true) -
      mass (productWeight ow (idealW S pub)) (fun z => G4 det (d z.1) z.2 = true)| ≤
      mass (productWeight ow weight) (fun z => Alias S (family w) z.2) +
      mass (productWeight ow weight) (fun z => PreAny S (family w) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => Hit S (family w) det (d z.1) z.2) := by
  intro w hw d
  simp only [mass_product]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, |ow o * mass weight (fun x => G0 (family w) (d o) x = true) -
        ow o * mass (idealW S pub) (fun x => G4 det (d o) x = true)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (how o)]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left
        (privacy_chain_at S family valid pub mark det t1 b1 w hw (d o)) (how o)

def support (c : Cache A B) : Finset A := Finset.univ.filter (fun a => (c a).isSome = true)

theorem support_update (c : Cache A B) (a : A) (b : B) :
    support (Function.update c a (some b)) = insert a (support c) := by
  ext x
  by_cases hx : x = a <;> simp [support, hx]

theorem eager_support_bound {q} (pre : Tree A B R q) (c : Cache A B) (h : A → B) :
    (support (eager pre c h).2).card ≤ (support c).card + q := by
  induction pre generalizing c with
  | done r => simp [eager]
  | skip t ih => exact (ih c).trans (by omega)
  | ask m a k ih =>
    have he := ih (complete c h a) (Function.update c a (some (complete c h a)))
    rw [support_update] at he
    have hc := Finset.card_insert_le a (support c)
    exact he.trans (by omega)

theorem firstSet_card {q} (pre : Tree A B R q) (h : A → B) :
    (firstSet pre h).card ≤ q := by
  have he : firstSet pre h = support (eager pre (fun _ => none) h).2 := rfl
  rw [he]
  simpa [support] using eager_support_bound pre (fun _ => none) h

theorem mass_exists_le {X I : Type*} [Fintype X] [Fintype I]
    (v : X → ℚ) (hv : ∀ x, 0 ≤ v x) (cell : I → X → Prop) :
    mass v (fun x => ∃ i, cell i x) ≤ ∑ i, mass v (cell i) := by
  simp only [mass]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro x _
  by_cases hx : ∃ i, cell i x
  · obtain ⟨i,hi⟩ := hx
    rw [if_pos ⟨i,hi⟩]
    simpa only [hi, ↓reduceIte] using
      Finset.single_le_sum (f := fun j => if cell j x then v x else 0)
        (fun j _ => by split_ifs <;> simp [hv x]) (Finset.mem_univ i)
  · simp only [if_neg hx]
    exact Finset.sum_nonneg (fun i _ => by split_ifs <;> simp [hv x])

/-- Every non-shared read is covered, not just the determined reads.
 All carrier data and laws are on the FRESH product experiment, before any
 observer is supplied. Rest contains the baseline H; the uniform carrier is
 discharged by a prover coin or an earlier independent tape coordinate, not
 by claiming a real-oracle-derived value independent of the real oracle. -/
theorem pre_any_bound {C Rest Car : Type*} [Fintype C] [Fintype Rest]
    [Fintype Car] [Nonempty Car] {N K Q1 Q2}
    (S : Finset A) (p : C → Tree A B Pi N)
    (site : Fin K → Space A B C N → A)
    (cover : ∀ x a, a ∈ (freshRun S p x).reads → ∃ i, site i x = a)
    (rest : Fin K → Space A B C N → Rest)
    (carrier : Fin K → Space A B C N → Car) (wr : Fin K → Rest → ℚ)
    (nonneg : ∀ i r, 0 ≤ wr i r) (total : ∀ i, ∑ r, wr i r = 1)
    (product : ∀ i, SameLaw weight (fun x => (rest i x, carrier i x))
      (fun z : Rest × Car => wr i z.1 / Fintype.card Car) id)
    (oracle : Fin K → Rest → A → B) (oracle_rest : ∀ i x, x.1 = oracle i (rest i x))
    (enc : Fin K → Rest → Car → A) (injective : ∀ i r, Function.Injective (enc i r))
    (address : ∀ i x, site i x = enc i (rest i x) (carrier i x))
    (M : ℕ) (positive : 0 < M) (size : M ≤ Fintype.card Car) :
    ∀ d : TwoPhase A B Pi R Q1 Q2,
    mass weight (PreAny S p d) ≤ (Q1 : ℚ) * K / M := by
  intro d
  let cell : Fin K → Space A B C N → Prop := fun i x => site i x ∈ firstSet d.before x.1
  have bound (i : Fin K) : mass weight (cell i) ≤ (Q1 : ℚ) / Fintype.card Car := by
    have he : cell i = fun x => enc i (rest i x) (carrier i x) ∈
        firstSet d.before (oracle i (rest i x)) := by
      funext x; simp only [cell, address, oracle_rest i x]
    rw [he, law_event (product i) (fun z : Rest × Car =>
      enc i z.1 z.2 ∈ firstSet d.before (oracle i z.1))]
    exact carrier_queries (wr i) (nonneg i) (total i) (enc i) (injective i)
      (fun r => firstSet d.before (oracle i r)) Q1 (fun _ => firstSet_card _ _)
  have hc : ∀ x, PreAny S p d x → ∃ i, cell i x := by
    rintro x ⟨a,ha,hq⟩
    obtain ⟨i,hi⟩ := cover x a ha
    exact ⟨i, by simpa only [cell, hi] using hq⟩
  calc
    _ ≤ mass weight (fun x => ∃ i, cell i x) := mass_mono weight weight_nonneg hc
    _ ≤ ∑ i, mass weight (cell i) := mass_exists_le weight weight_nonneg cell
    _ ≤ ∑ _i : Fin K, (Q1 : ℚ) / Fintype.card Car := Finset.sum_le_sum (fun i _ => bound i)
    _ = (Q1 : ℚ) * K / Fintype.card Car := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast positive)
      (by exact_mod_cast size)

def queryAt : {n : ℕ} → Tree A B Z n → (A → B) → Fin n → Option A
  | _, .done _, _, j => Fin.elim0 j
  | _, .skip t, h, j => Fin.cases none (fun i => queryAt t h i) j
  | _, .ask _ a k, h, j => Fin.cases (some a) (fun i => queryAt (k (h a)) h i) j

theorem touched_query_iff {n} (t : Tree A B Z n) (bad : A → Prop) (h : A → B) :
    touchedTree bad t h ↔ ∃ j a, queryAt t h j = some a ∧ bad a := by
  induction t with
  | done z => simp [touchedTree]
  | skip t ih => simpa [touchedTree, queryAt, Fin.exists_fin_succ] using ih
  | ask m a k ih => simpa [touchedTree, queryAt, Fin.exists_fin_succ] using
      (or_congr Iff.rfl (ih (h a)))

theorem touched_tree_invariant {n} (t : Tree A B Z n) (bad : A → Prop) (h k : A → B)
    (agree : ∀ a, ¬bad a → h a = k a) : touchedTree bad t h ↔ touchedTree bad t k := by
  induction t with
  | done z => rfl
  | skip t ih => exact ih
  | ask m a next ih =>
    by_cases ha : bad a
    · simp [touchedTree, ha]
    · simpa only [touchedTree, ha, false_or, ← agree a ha] using ih (h a)

theorem hidden_agree {C : Type*} {N} (S : Finset A) (p : C → Tree A B Pi N)
    (det : Pi → A → Option B) (x : Space A B C N) :
    ∀ a, ¬Hidden S det (freshRun S p x).output (freshRun S p x).cache a →
      complete (freshRun S p x).cache x.1 a =
        removed det (freshRun S p x).output (freshRun S p x).cache x.1 a := by
  intro a hn
  cases hd : det (freshRun S p x).output a with
  | some b => simp [removed, hd]
  | none =>
    have hr : removed det (freshRun S p x).output (freshRun S p x).cache x.1 a = x.1 a := by
      simp [removed, hd]
    rw [hr]
    by_cases hs : a ∈ S
    · exact fresh_shared_complete S (p x.2.1) x.1 (fun _ => none) x.2.2 (by intro _ _; rfl) a hs
    · have hc : (freshRun S p x).cache a = none := by
        by_contra hc; exact hn ⟨hs,hc,hd⟩
      simp [complete, hc]

theorem hit_blind_iff {C : Type*} {N Q1 Q2} (S : Finset A) (p : C → Tree A B Pi N)
    (mark : Pi → A → Prop) (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) :
    Hit S p det d x ↔ ∃ j a,
      queryAt (d.after (freshRun S p x).output (real d.before x.1))
        (programmed det (freshRun S p x).output x.1) j = some a ∧
      Hidden S det (freshRun S p x).output (freshRun S p x).cache a := by
  have he := touched_tree_invariant
    (d.after (freshRun S p x).output (real d.before x.1))
    (Hidden S det (freshRun S p x).output (freshRun S p x).cache)
    (complete (freshRun S p x).cache x.1)
    (removed det (freshRun S p x).output (freshRun S p x).cache x.1)
    (hidden_agree S p det x)
  rw [removed_programmed S p mark det b1 x] at he
  exact he.trans (touched_query_iff _ _ _)

/-- Fresh-tape exposure bound, V = card Leak. S3 is the fresh product law;
 S4 factors the ENTIRE public pair (publication,H) through Rest and at most
 V leakage values on each hidden carrier. These hypotheses precede d and
 mention no observer, prefixes, guesses, or success probabilities. -/
theorem fresh_tape_hit_bound_sharp {C Rest Car Leak : Type*} [Fintype C]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak] {N K Q1 Q2}
    (S : Finset A) (p : C → Tree A B Pi N) (mark : Pi → A → Prop)
    (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (site : Fin K → Space A B C N → A)
    (cover : ∀ x a, Hidden S det (freshRun S p x).output (freshRun S p x).cache a →
      ∃ i, site i x = a)
    (rest : (Fin Q2 × Fin K) → Space A B C N → Rest)
    (carrier : (Fin Q2 × Fin K) → Space A B C N → Car)
    (wr : (Fin Q2 × Fin K) → Rest → ℚ)
    (nonneg : ∀ i r, 0 ≤ wr i r) (total : ∀ i, ∑ r, wr i r = 1)
    (product : ∀ i, SameLaw weight (fun x => (rest i x, carrier i x))
      (fun z : Rest × Car => wr i z.1 / Fintype.card Car) id)
    (enc : (Fin Q2 × Fin K) → Rest → Car → A)
    (injective : ∀ i r, Function.Injective (enc i r))
    (address : ∀ i x, Hidden S det (freshRun S p x).output (freshRun S p x).cache (site i.2 x) →
      site i.2 x = enc i (rest i x) (carrier i x))
    (ell : (Fin Q2 × Fin K) → Rest → Car → Leak)
    (publicView : (Fin Q2 × Fin K) → Rest → Leak → Pi × (A → B))
    (s4 : ∀ i x, Hidden S det (freshRun S p x).output (freshRun S p x).cache (site i.2 x) →
      ((freshRun S p x).output, x.1) = publicView i (rest i x) (ell i (rest i x) (carrier i x))) :
    ∀ d : TwoPhase A B Pi R Q1 Q2,
    mass weight (Hit S p det d) ≤ Q2 * K * ((Fintype.card Leak : ℚ) / Fintype.card Car) := by
  intro d
  let keep := fun (i : Fin Q2 × Fin K) (x : Space A B C N) =>
    Hidden S det (freshRun S p x).output (freshRun S p x).cache (site i.2 x)
  let actual := fun (i : Fin Q2 × Fin K) (x : Space A B C N) =>
    (i.1, ((freshRun S p x).output, x.1))
  let blind := fun (i : Fin Q2 × Fin K) r l => (i.1, publicView i r l)
  let guess := fun z : Fin Q2 × (Pi × (A → B)) =>
    queryAt (d.after z.2.1 (real d.before z.2.2)) (programmed det z.2.1 z.2.2) z.1
  have factor : ∀ i x, keep i x → actual i x = blind i (rest i x) (ell i (rest i x) (carrier i x)) := by
    intro i x hx
    exact congrArg (fun z : Pi × (A → B) => (i.1,z)) (s4 i x hx)
  have events (x : Space A B C N) : Hit S p det d x ↔
      ∃ i, keep i x ∧ guess (actual i x) = some (enc i (rest i x) (carrier i x)) := by
    rw [hit_blind_iff S p mark det b1 d x]
    constructor
    · rintro ⟨j,a,hq,hh⟩
      obtain ⟨k,hk⟩ := cover x a hh
      have hs : keep (j,k) x := by simpa only [keep, hk] using hh
      refine ⟨(j,k),hs,?_⟩
      change queryAt _ _ j = _
      rw [← address (j,k) x hs, hk]
      exact hq
    · rintro ⟨i,hi,hq⟩
      refine ⟨i.1,site i.2 x,?_,hi⟩
      rw [address i x hi]
      exact hq
  have he : Hit S p det d = (fun x => ∃ i, keep i x ∧
      guess (actual i x) = some (enc i (rest i x) (carrier i x))) := funext (fun x => propext (events x))
  rw [he]
  exact hit_from_carriers Q2 K weight weight_nonneg rest carrier wr nonneg total product
    (fun i r c => some (enc i r c)) (fun i r a b h => injective i r (Option.some.inj h))
    keep ell blind actual guess factor

/-- Cardinal lower bound M and leakage alphabet upper bound V. -/
theorem fresh_tape_hit_bound {C Rest Car Leak : Type*} [Fintype C]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak] {N K Q1 Q2}
    (S : Finset A) (p : C → Tree A B Pi N) (mark : Pi → A → Prop)
    (det : Pi → A → Option B) (b1 : ∀ c, B1 S (p c) mark det)
    (site : Fin K → Space A B C N → A)
    (cover : ∀ x a, Hidden S det (freshRun S p x).output (freshRun S p x).cache a →
      ∃ i, site i x = a)
    (rest : (Fin Q2 × Fin K) → Space A B C N → Rest)
    (carrier : (Fin Q2 × Fin K) → Space A B C N → Car)
    (wr : (Fin Q2 × Fin K) → Rest → ℚ)
    (nonneg : ∀ i r, 0 ≤ wr i r) (total : ∀ i, ∑ r, wr i r = 1)
    (product : ∀ i, SameLaw weight (fun x => (rest i x, carrier i x))
      (fun z : Rest × Car => wr i z.1 / Fintype.card Car) id)
    (enc : (Fin Q2 × Fin K) → Rest → Car → A)
    (injective : ∀ i r, Function.Injective (enc i r))
    (address : ∀ i x, Hidden S det (freshRun S p x).output (freshRun S p x).cache (site i.2 x) →
      site i.2 x = enc i (rest i x) (carrier i x))
    (ell : (Fin Q2 × Fin K) → Rest → Car → Leak)
    (publicView : (Fin Q2 × Fin K) → Rest → Leak → Pi × (A → B))
    (s4 : ∀ i x, Hidden S det (freshRun S p x).output (freshRun S p x).cache (site i.2 x) →
      ((freshRun S p x).output, x.1) = publicView i (rest i x) (ell i (rest i x) (carrier i x)))
    (M V : ℕ) (positive : 0 < M) (size : M ≤ Fintype.card Car)
    (leakage : Fintype.card Leak ≤ V) :
    ∀ d : TwoPhase A B Pi R Q1 Q2,
    mass weight (Hit S p det d) ≤ (Q2 : ℚ) * K * V / M := by
  intro d
  have hb := fresh_tape_hit_bound_sharp S p mark det b1 site cover rest carrier wr nonneg total
    product enc injective address ell publicView s4 d
  have hf : (Fintype.card Leak : ℚ) / Fintype.card Car ≤ (V : ℚ) / M := by
    calc
      _ ≤ (Fintype.card Leak : ℚ) / M :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast positive)
          (by exact_mod_cast size)
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast leakage) (Nat.cast_nonneg _)
  calc
    _ ≤ (Q2 : ℚ) * K * ((Fintype.card Leak : ℚ) / Fintype.card Car) := hb
    _ ≤ (Q2 : ℚ) * K * ((V : ℚ) / M) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = _ := by ring

/-- Conditional T1 itself supplies normalization and positivity of the
 PUBLIC kernel. There is no additional sampling-law assumption. -/
theorem kernel_probability {C W : Type*} [Fintype C] [Nonempty C] {N}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (t1 : T1 S family valid pub) (w : W) (hw : valid w) :
    (∀ sigma pi, 0 ≤ pub sigma pi) ∧ (∀ sigma, ∑ pi, pub sigma pi = 1) := by
  constructor
  · intro sigma pi
    have he := t1 w hw sigma pi
    have hn := mass_nonneg (uniform (X := Tape B C N))
      (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      (fun z => (fresh S (family w z.1) (fun _ => none) z.2 sigma).output = pi)
    rw [he] at hn
    simpa [mass] using hn
  · intro sigma
    have he := law_event (t1 w hw sigma) (fun _ : Pi => True)
    rw [mass_uniform_average] at he
    simpa only [ite_true, average_const, mass, id_eq] using he.symm

namespace Examples
local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

/-- The unread programmed-bit obstruction is rejected by exact B1 coverage. -/
theorem unread_programming_rejected (mark : Unit → Unit → Prop) :
    ¬B1 (∅ : Finset Unit) (Tree.done () : Tree Unit Bool Unit 0)
      mark TapeObstruction.unreadDet := by
  intro h
  let sigma : ↥(∅ : Finset Unit) → Bool := fun _ => false
  have he := (h.coverage sigma (fun j => Fin.elim0 j) () false).mp rfl
  have hn := he.2
  change (none : Option Bool) = some false at hn
  cases hn

/-- With empty det the final G3 uses exactly the old H, regardless of the
 hidden address, tape value, prehistory, or observer. Thus the recorded
 `exact_hop_34_false` fresh-refill distinguisher cannot separate these games. -/
theorem hidden_baseline_repaired {C : Type*} {N Q1 Q2} (S : Finset A)
    (p : C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) :
    G3 S p (fun _ _ => none) d x =
      G4 (fun _ _ => none) d (x.1,(freshRun S p x).output) := by
  have he : removed (fun (_ : Pi) (_ : A) => (none : Option B)) (freshRun S p x).output
      (freshRun S p x).cache x.1 = programmed (fun _ _ => none) (freshRun S p x).output x.1 := by
    funext a
    simp [removed, programmed]
  exact congrArg (fun h => real (d.after (freshRun S p x).output (real d.before x.1)) h) he

def sharedS : Finset Unit := Finset.univ
def sharedP : Unit → Tree Unit Bool Bool 1 :=
  fun _ => .ask .renew () (fun b => .done b)
def sharedFamily (_ : Unit) := sharedP

def sharedPub (sigma : ↥sharedS → Bool) (pi : Bool) : ℚ :=
  if pi = sigma ⟨(), Finset.mem_univ ()⟩ then 1 else 0

def sharedD : TwoPhase Unit Bool Bool Unit 0 1 where
  before := .done ()
  after := fun pi _ => .ask .base () (fun b => .done (decide (b = pi)))

theorem shared_b1 (c : Unit) :
    B1 sharedS (sharedP c) (fun _ _ => False) (fun _ _ => none) := by
  constructor
  · intro sigma u a b
    simp
  · intro sigma u a hf
    exact False.elim hf
  · intros; rfl

theorem shared_t1 : T1 sharedS sharedFamily (fun _ => True) sharedPub := by
  intro w hw sigma pi
  have hout (z : Tape Bool Unit 1) :
      (fresh sharedS (sharedFamily w z.1) (fun _ => none) z.2 sigma).output =
        sigma ⟨(), Finset.mem_univ ()⟩ := by
    simp [fresh, sharedS, sharedFamily, sharedP]
  have hatom : mass (sharedPub sigma) (fun y => id y = pi) = sharedPub sigma pi := by
    cases pi <;> simp [mass]
  rw [hatom, mass_uniform_average]
  simp_rw [hout]
  rw [average_const]
  unfold sharedPub
  by_cases hp : pi = sigma ⟨(), Finset.mem_univ ()⟩
  · rw [if_pos hp.symm, if_pos hp]
  · rw [if_neg (Ne.symm hp), if_neg hp]

/-- The SAME shared-read example now has a public context-conditional ideal
 sampler. Both games retain the correlation pi = H(()). -/
theorem shared_final_exact :
    mass weight (fun x => G3 sharedS sharedP (fun _ _ => none) sharedD x = true) =
      mass (idealW sharedS sharedPub) (fun x => G4 (fun _ _ => none) sharedD x = true) := by
  simpa only [sharedFamily] using hop34 sharedS sharedFamily (fun _ => True) sharedPub (fun _ _ => False)
    (fun _ _ => none) shared_t1 (fun _ _ c => shared_b1 c) () trivial sharedD

theorem shared_bad_zero :
    mass weight (Alias sharedS sharedP) + mass weight (PreAny sharedS sharedP sharedD) +
      mass weight (Hit sharedS sharedP (fun _ _ => none) sharedD) = 0 := by
  simp [mass, Alias, PreAny, Hit, freshRun, sharedS, sharedP, fresh, sharedD,
    Hidden, touchedTree, real]

theorem shared_final_advantage_zero :
    |mass weight (fun x => G0 sharedP sharedD x = true) -
      mass (idealW sharedS sharedPub) (fun x => G4 (fun _ _ => none) sharedD x = true)| = 0 := by
  have hb := privacy_chain_at sharedS sharedFamily (fun _ => True) sharedPub (fun _ _ => False)
    (fun _ _ => none) shared_t1 (fun _ _ c => shared_b1 c) () trivial sharedD
  simp only [sharedFamily] at hb
  rw [shared_bad_zero] at hb
  exact le_antisymm hb (abs_nonneg _)

end Examples

#print axioms cached_expectation
#print axioms prefix_expectation
#print axioms cached_fresh_safe
#print axioms hop01
#print axioms hop12_point
#print axioms hop23_point
#print axioms hop34
#print axioms privacy_chain
#print axioms pre_any_bound
#print axioms fresh_tape_hit_bound_sharp
#print axioms fresh_tape_hit_bound
#print axioms kernel_probability
#print axioms Examples.unread_programming_rejected
#print axioms Examples.hidden_baseline_repaired
#print axioms Examples.shared_t1
#print axioms Examples.shared_final_exact
#print axioms Examples.shared_bad_zero
#print axioms Examples.shared_final_advantage_zero
end PTOP.PrivacyGame.Chain

namespace PTOP.PrivacyGame
export Chain (privacy_chain pre_any_bound fresh_tape_hit_bound)
#print axioms privacy_chain
end PTOP.PrivacyGame
