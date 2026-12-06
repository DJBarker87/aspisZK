import PrivacyGame5

/-! MANY-PAYMENT PLAN ITEM 1: the generic one-payment privacy chain with the
statement CHOSEN BY THE FIRST PHASE of the observer, on the same uniform table.
Generic only; no Aspis instance. Nothing in PrivacyGame5 is changed.

* The observer is the unchanged `TwoPhase A B Pi R Q1 Q2`. A selector
  `sel : R → Stmt` reads the statement off the first phase's result, so the
  statement is `stmtOf sel d h = sel (real d.before h)`: an arbitrary function
  of every answer the first phase saw. The prover family, the shared set, the
  public kernel, `mark` and `det` are all indexed by the statement.
* `prefix_expectationA` is the exact lazy-sampling identity with a prover tree
  that depends on the prefix result. `hop01A` is exact. `hop12A_point`,
  `hop23A_point` are the old pointwise hops at the chosen statement. `hop34A`
  is exact, pointwise in the table, with the public kernel evaluated at the
  chosen statement (`idealWA`). `privacy_chain_atA` is the adaptive chain with
  EXACTLY the old three charges, evaluated at the chosen statement.
* `pre_any_boundA`: the PreAny charge has the SAME numeric bound Q1·K/M as
  `pre_any_bound`. Sites and encodings may depend on the statement; the
  (rest, carrier) product law is statement-free; the bound has no factor for
  the number of statements (no union loss).
* `alias_boundA` and `fresh_tape_hit_boundA` say when the remaining two charges
  transfer. Alias: a per-statement bound that holds for every shared context
  transfers with no loss (`adaptive_lift`). Hit: the old exposure bound
  transfers with the same number, given one ADDED named hypothesis
  `oracle_rest` (the Rest projection determines the table), which the PreAny
  bound already has and the old Hit bound did not need.
* `privacy_chain_at_recovered`: the old fixed-statement chain is the special
  case `Stmt := Unit`; the adaptive statement is not weaker.
* `mixture_bound`, `mixture_bound_const` (plan item 10): averaging a pointwise
  bound over finite independent coins. -/
noncomputable section
open Classical
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace PTOP.PrivacyGame.Chain.Adaptive

variable {A B Z : Type*} [Fintype A] [Fintype B] [Nonempty B]
variable {R Pi : Type*}

/-- The lazy-sampling pipeline whose prover tree depends on the prefix result. -/
def pipelineA {q n} (pre : Tree A B R q) (p : R → Tree A B Pi n)
    (c : Cache A B) (u : Fin n → B) (h : A → B) : R × (Pi × (A → B)) :=
  let r := eager pre c h
  (r.1, cachedView (p r.1) r.2 u h)

theorem pipelineA_congr {q n} (pre : Tree A B R q) (p : R → Tree A B Pi n)
    (c : Cache A B) (u : Fin n → B) (h h' : A → B)
    (eq : complete c h = complete c h') : pipelineA pre p c u h = pipelineA pre p c u h' := by
  have he := eager_congr pre c h h' eq
  have hf : complete (eager pre c h').2 h = complete (eager pre c h').2 h' := by
    rw [← he, eager_complete, he, eager_complete]
    exact eq
  simp only [pipelineA, he, cached_congr (p (eager pre c h').1) _ u h h' hf]

/-- Deferred sampling after an adaptive baseline prefix, with the prover tree
CHOSEN by the prefix result. Same induction as `prefix_expectation`: the prover
is used only at the `done` leaf, where its tree is now `p r`. -/
theorem prefix_expectationA {q n} (pre : Tree A B R q) (p : R → Tree A B Pi n)
    (c : Cache A B) (test : R × (Pi × (A → B)) → ℚ) :
    average (fun h => test (real pre (complete c h),
      real (p (real pre (complete c h))) (complete c h), complete c h)) =
    average (fun u : Fin n → B => average (fun h => test (pipelineA pre p c u h))) := by
  induction pre generalizing c with
  | done r => exact cached_expectation (p r) c (fun z => test (r,z))
  | skip t ih => exact ih c
  | ask m a k ih =>
    cases hc : c a with
    | some b =>
      have hu := complete_hit c (fun _ => b) a b hc
      simpa only [real, complete, hc, Option.getD_some, pipelineA, eager, hu]
        using ih b c
    | none =>
      let c' := fun b => Function.update c a (some b)
      have promote (h : A → B) : complete (c' (h a)) h = complete c h := by
        funext x
        by_cases hx : x = a <;> simp [c', complete, hx, hc]
      have left : average (fun h => test (real (.ask m a k) (complete c h),
          real (p (real (.ask m a k) (complete c h))) (complete c h), complete c h)) =
          average (fun b => average (fun h => test (real (k b) (complete (c' b) h),
            real (p (real (k b) (complete (c' b) h))) (complete (c' b) h), complete (c' b) h))) := by
        calc
          _ = average (fun h => test (real (k (h a)) (complete (c' (h a)) h),
              real (p (real (k (h a)) (complete (c' (h a)) h))) (complete (c' (h a)) h),
              complete (c' (h a)) h)) := by
            apply congrArg average; funext h
            rw [promote]
            simp only [real, complete, hc, Option.getD_none]
          _ = _ := average_read a (fun (b : B) (h : A → B) =>
            test (real (k b) (complete (c' b) h), real (p (real (k b) (complete (c' b) h)))
              (complete (c' b) h), complete (c' b) h))
            (by intro b h v
                change test (real (k b) (complete (Function.update c a (some b)) (Function.update h a v)),
                  real (p (real (k b) (complete (Function.update c a (some b)) (Function.update h a v))))
                    (complete (Function.update c a (some b)) (Function.update h a v)),
                  complete (Function.update c a (some b)) (Function.update h a v)) = _
                rw [complete_cached_coordinate])
      rw [left]
      simp_rw [ih]
      rw [average_comm]
      apply congrArg average; funext u
      symm
      simpa only [pipelineA, eager, complete, hc, Option.getD_none, c'] using
        average_read a (fun b h => test (pipelineA (k b) p (c' b) u h)) (by
          intro b h v
          rw [pipelineA_congr (k b) p (c' b) u _ h (complete_cached_coordinate c h a b v)])

variable [Fintype Pi] {Stmt : Type*}

/-- The statement the first phase chooses, read off its result on the SAME table. -/
def stmtOf {Q1 Q2} (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2) (h : A → B) : Stmt :=
  sel (real d.before h)

/-- Real game: the honest prover runs on the chosen statement. -/
def G0A {C : Type*} {N Q1 Q2} (sel : R → Stmt) (p : Stmt → C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  real (d.after (real (p (stmtOf sel d x.1) x.2.1) x.1) (real d.before x.1)) x.1

/-- Lazy-sampling game: the prefix answers are cached, then the prover tree
selected by the prefix result is run with deferred sampling. -/
def G1A {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  let r := pipelineA d.before (fun z => sharedTree (S (sel z)) (p (sel z) x.2.1))
    (fun _ => none) x.2.2 x.1
  real (d.after r.2.1 r.1) r.2.2

def G2A {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  G2 (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) d x

def G3A {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (det : Stmt → Pi → A → Option B)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Bool :=
  G3 (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) (det (stmtOf sel d x.1)) d x

/-- Ideal weight: the table is uniform; the publication is drawn from the public
kernel OF THE CHOSEN STATEMENT, conditioned on that statement's shared answers. -/
def idealWA {Q1 Q2} (S : Stmt → Finset A) (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ)
    (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2) (x : (A → B) × Pi) : ℚ :=
  uniform x.1 * pub (stmtOf sel d x.1) (sharedContext (S (stmtOf sel d x.1)) x.1) x.2

/-- Ideal game: no prover, no witness; only det of the chosen statement is programmed. -/
def G4A {Q1 Q2} (det : Stmt → Pi → A → Option B) (sel : R → Stmt)
    (d : TwoPhase A B Pi R Q1 Q2) (x : (A → B) × Pi) : Bool :=
  G4 (det (stmtOf sel d x.1)) d x

/-- The three charges are the OLD events, evaluated at the chosen statement. -/
def AliasA {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Prop :=
  Alias (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) x

def PreAnyA {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Prop :=
  PreAny (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) d x

def HitA {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (det : Stmt → Pi → A → Option B)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) : Prop :=
  Hit (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) (det (stmtOf sel d x.1)) d x

/-- The adaptive lazy-sampling game is, pointwise, the old G1 at the chosen
statement: the prefix result that selects the tree is `real d.before x.1`. -/
theorem G1A_eq {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) :
    G1A S sel p d x = G1 (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) d x := by
  have he : (eager d.before (fun _ => none) x.1).1 = real d.before x.1 := by
    rw [eager_real, complete_none]
  simp only [G1A, G1, pipelineA, pipeline, stmtOf, he]

/-- Exact first hop with an adaptively chosen statement. -/
theorem hop01A {C : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Stmt → Finset A) (sel : R → Stmt) (p : Stmt → C → Tree A B Pi N)
    (d : TwoPhase A B Pi R Q1 Q2) :
    mass weight (fun x => G0A sel p d x = true) =
      mass weight (fun x => G1A S sel p d x = true) := by
  rw [common_output, common_output]
  apply congrArg average; funext c
  have he := prefix_expectationA d.before (fun z => sharedTree (S (sel z)) (p (sel z) c))
    (fun _ => none) (fun z => bit (real (d.after z.2.1 z.1) z.2.2))
  simpa only [G0A, G1A, stmtOf, complete_none, real_sharedTree, average_const] using he

theorem hop12A_point {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N)
    (off : ¬(AliasA S sel p d x ∨ PreAnyA S sel p d x)) :
    G1A S sel p d x = G2A S sel p d x := by
  rw [G1A_eq]
  exact hop12_point (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) d x off

theorem hop23A_point {C : Type*} {N Q1 Q2} (S : Stmt → Finset A) (sel : R → Stmt)
    (p : Stmt → C → Tree A B Pi N) (det : Stmt → Pi → A → Option B)
    (d : TwoPhase A B Pi R Q1 Q2) (x : Space A B C N) (off : ¬HitA S sel p det d x) :
    G2A S sel p d x = G3A S sel p det d x :=
  hop23_point (S (stmtOf sel d x.1)) (p (stmtOf sel d x.1)) (det (stmtOf sel d x.1)) d x off

theorem mass_kernelA {Q1 Q2} (S : Stmt → Finset A) (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ)
    (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2) (e : ((A → B) × Pi) → Prop) :
    mass (idealWA S pub sel d) e = ∑ h, uniform h *
      mass (pub (stmtOf sel d h) (sharedContext (S (stmtOf sel d h)) h)) (fun pi => e (h,pi)) := by
  simp only [mass, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _
  apply Finset.sum_congr rfl; intro pi _
  split_ifs <;> simp [idealWA]

/-- Exact last hop, pointwise in the table: for a fixed table the chosen
statement is fixed, so T1 and B1 of THAT statement apply. -/
theorem hop34A {C W : Type*} [Fintype C] {N Q1 Q2} (S : Stmt → Finset A)
    (family : W → Stmt → C → Tree A B Pi N) (valid : W → Stmt → Prop)
    (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ) (mark : Stmt → Pi → A → Prop)
    (det : Stmt → Pi → A → Option B)
    (t1 : ∀ s, T1 (S s) (fun w => family w s) (fun w => valid w s) (pub s))
    (b1 : ∀ w s, valid w s → ∀ c, B1 (S s) (family w s c) (mark s) (det s))
    (sel : R → Stmt) (w : W) (d : TwoPhase A B Pi R Q1 Q2)
    (hw : ∀ h, valid w (stmtOf sel d h)) :
    mass weight (fun x => G3A S sel (family w) det d x = true) =
      mass (idealWA S pub sel d) (fun x => G4A det sel d x = true) := by
  rw [weight, mass_product, mass_kernelA]
  apply Finset.sum_congr rfl; intro h _
  congr 1
  have he := law_event (t1 (stmtOf sel d h) w (hw h) (sharedContext (S (stmtOf sel d h)) h))
    (fun pi => G4A det sel d (h,pi) = true)
  calc
    _ = mass uniform (fun z : Tape B C N => G4A det sel d (h,
        (fresh (S (stmtOf sel d h)) (family w (stmtOf sel d h) z.1) (fun _ => none) z.2
          (sharedContext (S (stmtOf sel d h)) h)).output) = true) := by
      apply Finset.sum_congr rfl; intro z _
      have hh := removed_programmed (S (stmtOf sel d h)) (family w (stmtOf sel d h))
        (mark (stmtOf sel d h)) (det (stmtOf sel d h)) (b1 w (stmtOf sel d h) (hw h)) (h,z)
      have ho : G3A S sel (family w) det d (h,z) =
          G4A det sel d (h,(fresh (S (stmtOf sel d h)) (family w (stmtOf sel d h) z.1)
            (fun _ => none) z.2 (sharedContext (S (stmtOf sel d h)) h)).output) := by
        exact congrArg (fun oracle => real (d.after
          (freshRun (S (stmtOf sel d h)) (family w (stmtOf sel d h)) (h,z)).output
          (real d.before h)) oracle) hh
      by_cases hx : G3A S sel (family w) det d (h,z) = true
      · have hy := ho ▸ hx
        simp only [hx, hy, ↓reduceIte]
      · have hy : G4A det sel d (h,(fresh (S (stmtOf sel d h)) (family w (stmtOf sel d h) z.1)
            (fun _ => none) z.2 (sharedContext (S (stmtOf sel d h)) h)).output) ≠ true := by
          rw [← ho]; exact hx
        simp only [hx, hy, ↓reduceIte]
    _ = _ := by simpa only [id_eq] using he

/-- ADAPTIVE one-payment chain. The statement is an output of the observer's
first phase on the SAME uniform table. The charges are exactly the old Alias,
PreAny and Hit, evaluated at the chosen statement. `hw` asks validity only of
statements the first phase can choose (see `privacy_chain_atA_all`). -/
theorem privacy_chain_atA {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Stmt → Finset A) (family : W → Stmt → C → Tree A B Pi N) (valid : W → Stmt → Prop)
    (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ) (mark : Stmt → Pi → A → Prop)
    (det : Stmt → Pi → A → Option B)
    (t1 : ∀ s, T1 (S s) (fun w => family w s) (fun w => valid w s) (pub s))
    (b1 : ∀ w s, valid w s → ∀ c, B1 (S s) (family w s c) (mark s) (det s))
    (sel : R → Stmt) (w : W) (d : TwoPhase A B Pi R Q1 Q2)
    (hw : ∀ h, valid w (stmtOf sel d h)) :
    |mass weight (fun x => G0A sel (family w) d x = true) -
      mass (idealWA S pub sel d) (fun x => G4A det sel d x = true)| ≤
      mass weight (AliasA S sel (family w) d) + mass weight (PreAnyA S sel (family w) d) +
        mass weight (HitA S sel (family w) det d) := by
  rw [hop01A S sel (family w) d, ← hop34A S family valid pub mark det t1 b1 sel w d hw]
  have h12 := common_bound weight weight_nonneg
    (fun x => G1A S sel (family w) d x = true) (fun x => G2A S sel (family w) d x = true)
    (fun x => AliasA S sel (family w) d x ∨ PreAnyA S sel (family w) d x)
    (fun x hx => by rw [hop12A_point S sel (family w) d x hx])
  have h23 := common_bound weight weight_nonneg
    (fun x => G2A S sel (family w) d x = true) (fun x => G3A S sel (family w) det d x = true)
    (HitA S sel (family w) det d)
    (fun x hx => by rw [hop23A_point S sel (family w) det d x hx])
  exact (abs_sub_le _ _ _).trans (add_le_add (h12.trans (mass_union weight weight_nonneg _ _)) h23)

/-- Observer-free form of the validity premise: every statement valid. -/
theorem privacy_chain_atA_all {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Stmt → Finset A) (family : W → Stmt → C → Tree A B Pi N) (valid : W → Stmt → Prop)
    (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ) (mark : Stmt → Pi → A → Prop)
    (det : Stmt → Pi → A → Option B)
    (t1 : ∀ s, T1 (S s) (fun w => family w s) (fun w => valid w s) (pub s))
    (b1 : ∀ w s, valid w s → ∀ c, B1 (S s) (family w s c) (mark s) (det s))
    (w : W) (hw : ∀ s, valid w s) (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2) :
    |mass weight (fun x => G0A sel (family w) d x = true) -
      mass (idealWA S pub sel d) (fun x => G4A det sel d x = true)| ≤
      mass weight (AliasA S sel (family w) d) + mass weight (PreAnyA S sel (family w) d) +
        mass weight (HitA S sel (family w) det d) :=
  privacy_chain_atA S family valid pub mark det t1 b1 sel w d (fun h => hw _)

/-- Randomized observers (finite independent observer coins), as `privacy_chain`.
The ideal side is written as a sum because the ideal kernel depends on the
observer through the chosen statement. -/
theorem privacy_chainA {C W O : Type*} [Fintype C] [Nonempty C] [Fintype O] {N Q1 Q2}
    (S : Stmt → Finset A) (family : W → Stmt → C → Tree A B Pi N) (valid : W → Stmt → Prop)
    (pub : (s : Stmt) → (↥(S s) → B) → Pi → ℚ) (mark : Stmt → Pi → A → Prop)
    (det : Stmt → Pi → A → Option B)
    (t1 : ∀ s, T1 (S s) (fun w => family w s) (fun w => valid w s) (pub s))
    (b1 : ∀ w s, valid w s → ∀ c, B1 (S s) (family w s c) (mark s) (det s))
    (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o) (sel : R → Stmt) :
    ∀ w, (∀ s, valid w s) → ∀ d : O → TwoPhase A B Pi R Q1 Q2,
    |mass (productWeight ow weight) (fun z => G0A sel (family w) (d z.1) z.2 = true) -
      ∑ o, ow o * mass (idealWA S pub sel (d o)) (fun x => G4A det sel (d o) x = true)| ≤
      mass (productWeight ow weight) (fun z => AliasA S sel (family w) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => PreAnyA S sel (family w) (d z.1) z.2) +
      mass (productWeight ow weight) (fun z => HitA S sel (family w) det (d z.1) z.2) := by
  intro w hw d
  simp only [mass_product]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ o, |ow o * mass weight (fun x => G0A sel (family w) (d o) x = true) -
        ow o * mass (idealWA S pub sel (d o)) (fun x => G4A det sel (d o) x = true)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (how o)]
      simpa only [mul_add] using mul_le_mul_of_nonneg_left
        (privacy_chain_atA_all S family valid pub mark det t1 b1 w hw sel (d o)) (how o)

/-- The old fixed-statement chain is the special case `Stmt := Unit`. -/
theorem privacy_chain_at_recovered {C W : Type*} [Fintype C] [Nonempty C] {N Q1 Q2}
    (S : Finset A) (family : W → C → Tree A B Pi N) (valid : W → Prop)
    (pub : (↥S → B) → Pi → ℚ) (mark : Pi → A → Prop) (det : Pi → A → Option B)
    (t1 : T1 S family valid pub)
    (b1 : ∀ w, valid w → ∀ c, B1 S (family w c) mark det)
    (w : W) (hw : valid w) (d : TwoPhase A B Pi R Q1 Q2) :
    |mass weight (fun x => G0 (family w) d x = true) -
      mass (idealW S pub) (fun x => G4 det d x = true)| ≤
      mass weight (Alias S (family w)) + mass weight (PreAny S (family w) d) +
        mass weight (Hit S (family w) det d) :=
  privacy_chain_atA (Stmt := Unit) (fun _ => S) (fun w _ => family w) (fun w _ => valid w)
    (fun _ => pub) (fun _ => mark) (fun _ => det) (fun _ => t1) (fun w _ hv c => b1 w hv c)
    (fun _ => ()) w d (fun _ => hw)

/-- PreAny with the statement inside Rest. Same number Q1·K/M as `pre_any_bound`;
the sum is over the K sites only, never over statements. Sites and encodings
may depend on the statement; the product law of (rest, carrier) does not. -/
theorem pre_any_boundA {C Rest Car : Type*} [Fintype C] [Fintype Rest]
    [Fintype Car] [Nonempty Car] {N K Q1 Q2}
    (S : Stmt → Finset A) (p : Stmt → C → Tree A B Pi N)
    (site : Fin K → Stmt → Space A B C N → A)
    (cover : ∀ s x a, a ∈ (freshRun (S s) (p s) x).reads → ∃ i, site i s x = a)
    (rest : Fin K → Space A B C N → Rest)
    (carrier : Fin K → Space A B C N → Car) (wr : Fin K → Rest → ℚ)
    (nonneg : ∀ i r, 0 ≤ wr i r) (total : ∀ i, ∑ r, wr i r = 1)
    (product : ∀ i, SameLaw weight (fun x => (rest i x, carrier i x))
      (fun z : Rest × Car => wr i z.1 / Fintype.card Car) id)
    (oracle : Fin K → Rest → A → B) (oracle_rest : ∀ i x, x.1 = oracle i (rest i x))
    (enc : Fin K → Stmt → Rest → Car → A)
    (injective : ∀ i s r, Function.Injective (enc i s r))
    (address : ∀ i s x, site i s x = enc i s (rest i x) (carrier i x))
    (M : ℕ) (positive : 0 < M) (size : M ≤ Fintype.card Car) :
    ∀ (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2),
    mass weight (PreAnyA S sel p d) ≤ (Q1 : ℚ) * K / M := by
  intro sel d
  let st : Fin K → Rest → Stmt := fun i r => stmtOf sel d (oracle i r)
  let cell : Fin K → Space A B C N → Prop := fun i x =>
    site i (stmtOf sel d x.1) x ∈ firstSet d.before x.1
  have bound (i : Fin K) : mass weight (cell i) ≤ (Q1 : ℚ) / Fintype.card Car := by
    have he : cell i = fun x => enc i (st i (rest i x)) (rest i x) (carrier i x) ∈
        firstSet d.before (oracle i (rest i x)) := by
      funext x; simp only [cell, st, address, oracle_rest i x]
    rw [he, law_event (product i) (fun z : Rest × Car =>
      enc i (st i z.1) z.1 z.2 ∈ firstSet d.before (oracle i z.1))]
    exact carrier_queries (wr i) (nonneg i) (total i) (fun r => enc i (st i r) r)
      (fun r => injective i (st i r) r)
      (fun r => firstSet d.before (oracle i r)) Q1 (fun _ => firstSet_card _ _)
  have hc : ∀ x, PreAnyA S sel p d x → ∃ i, cell i x := by
    rintro x ⟨a,ha,hq⟩
    obtain ⟨i,hi⟩ := cover (stmtOf sel d x.1) x a ha
    exact ⟨i, by simpa only [cell, hi] using hq⟩
  calc
    _ ≤ mass weight (fun x => ∃ i, cell i x) := mass_mono weight weight_nonneg hc
    _ ≤ ∑ i, mass weight (cell i) := mass_exists_le weight weight_nonneg cell
    _ ≤ ∑ _i : Fin K, (Q1 : ℚ) / Fintype.card Car := Finset.sum_le_sum (fun i _ => bound i)
    _ = (Q1 : ℚ) * K / Fintype.card Car := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast positive)
      (by exact_mod_cast size)

theorem sum_uniform {X : Type*} [Fintype X] [Nonempty X] : ∑ x : X, uniform x = 1 := by
  have hn : (Fintype.card X : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [uniform, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_one_div, div_self hn]

/-- A per-statement bound that holds CONDITIONALLY on the table (for every
table, over the prover coins and tape) transfers to a table-chosen statement
with no loss. A bound that holds only on average over the table need not. -/
theorem adaptive_lift {C : Type*} [Fintype C] {N} (E : Stmt → Space A B C N → Prop)
    (s : (A → B) → Stmt) (eps : ℚ)
    (cond : ∀ st h, mass (uniform (X := Tape B C N)) (fun z => E st (h,z)) ≤ eps) :
    mass weight (fun x => E (s x.1) x) ≤ eps := by
  rw [weight, mass_product]
  calc
    _ ≤ ∑ h : A → B, uniform h * eps := Finset.sum_le_sum (fun h _ =>
        mul_le_mul_of_nonneg_left (cond (s h) h) (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    _ = eps := by rw [← Finset.sum_mul, sum_uniform, one_mul]

/-- Alias transfers with no loss from a per-statement bound stated for every
shared context (the same quantifier as T1). -/
theorem alias_boundA {C : Type*} [Fintype C] {N Q1 Q2} (S : Stmt → Finset A)
    (p : Stmt → C → Tree A B Pi N) (eps : ℚ)
    (cond : ∀ s (sigma : ↥(S s) → B), mass (uniform (X := Tape B C N))
      (fun z => (fresh (S s) (p s z.1) (fun _ => none) z.2 sigma).aliased = true) ≤ eps) :
    ∀ (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2), mass weight (AliasA S sel p d) ≤ eps := by
  intro sel d
  exact adaptive_lift (fun s x => Alias (S s) (p s) x) (stmtOf sel d) eps
    (fun s h => cond s (sharedContext (S s) h))

/-- Hit with the statement chosen by the first phase. Same number as
`fresh_tape_hit_bound_sharp`. ADDED named hypothesis `oracle_rest` (Rest
determines the table, as in the PreAny bound): it is what lets the
statement-dependent site encoding be a function of Rest alone. -/
theorem fresh_tape_hit_boundA {C Rest Car Leak : Type*} [Fintype C]
    [Fintype Rest] [Fintype Car] [Nonempty Car] [Fintype Leak] {N K Q1 Q2}
    (S : Stmt → Finset A) (p : Stmt → C → Tree A B Pi N) (mark : Stmt → Pi → A → Prop)
    (det : Stmt → Pi → A → Option B) (b1 : ∀ s c, B1 (S s) (p s c) (mark s) (det s))
    (site : Fin K → Stmt → Space A B C N → A)
    (cover : ∀ s x a, Hidden (S s) (det s) (freshRun (S s) (p s) x).output
      (freshRun (S s) (p s) x).cache a → ∃ i, site i s x = a)
    (rest : (Fin Q2 × Fin K) → Space A B C N → Rest)
    (carrier : (Fin Q2 × Fin K) → Space A B C N → Car)
    (wr : (Fin Q2 × Fin K) → Rest → ℚ)
    (nonneg : ∀ i r, 0 ≤ wr i r) (total : ∀ i, ∑ r, wr i r = 1)
    (product : ∀ i, SameLaw weight (fun x => (rest i x, carrier i x))
      (fun z : Rest × Car => wr i z.1 / Fintype.card Car) id)
    (oracle : (Fin Q2 × Fin K) → Rest → A → B) (oracle_rest : ∀ i x, x.1 = oracle i (rest i x))
    (enc : (Fin Q2 × Fin K) → Stmt → Rest → Car → A)
    (injective : ∀ i s r, Function.Injective (enc i s r))
    (address : ∀ i s x, Hidden (S s) (det s) (freshRun (S s) (p s) x).output
      (freshRun (S s) (p s) x).cache (site i.2 s x) →
      site i.2 s x = enc i s (rest i x) (carrier i x))
    (ell : (Fin Q2 × Fin K) → Rest → Car → Leak)
    (publicView : (Fin Q2 × Fin K) → Rest → Leak → Pi × (A → B))
    (s4 : ∀ i s x, Hidden (S s) (det s) (freshRun (S s) (p s) x).output
      (freshRun (S s) (p s) x).cache (site i.2 s x) →
      ((freshRun (S s) (p s) x).output, x.1) =
        publicView i (rest i x) (ell i (rest i x) (carrier i x))) :
    ∀ (sel : R → Stmt) (d : TwoPhase A B Pi R Q1 Q2),
    mass weight (HitA S sel p det d) ≤ Q2 * K * ((Fintype.card Leak : ℚ) / Fintype.card Car) := by
  intro sel d
  let sx := fun x : Space A B C N => stmtOf sel d x.1
  let keep := fun (i : Fin Q2 × Fin K) (x : Space A B C N) =>
    Hidden (S (sx x)) (det (sx x)) (freshRun (S (sx x)) (p (sx x)) x).output
      (freshRun (S (sx x)) (p (sx x)) x).cache (site i.2 (sx x) x)
  let actual := fun (i : Fin Q2 × Fin K) (x : Space A B C N) =>
    (i.1, ((freshRun (S (sx x)) (p (sx x)) x).output, x.1))
  let blind := fun (i : Fin Q2 × Fin K) r l => (i.1, publicView i r l)
  let guess := fun z : Fin Q2 × (Pi × (A → B)) =>
    queryAt (d.after z.2.1 (real d.before z.2.2))
      (programmed (det (stmtOf sel d z.2.2)) z.2.1 z.2.2) z.1
  let encA := fun (i : Fin Q2 × Fin K) (r : Rest) (c : Car) =>
    (some (enc i (stmtOf sel d (oracle i r)) r c) : Option A)
  have factor : ∀ i x, keep i x →
      actual i x = blind i (rest i x) (ell i (rest i x) (carrier i x)) := by
    intro i x hx
    exact congrArg (fun z : Pi × (A → B) => (i.1,z)) (s4 i (sx x) x hx)
  have events (x : Space A B C N) : HitA S sel p det d x ↔
      ∃ i, keep i x ∧ guess (actual i x) = encA i (rest i x) (carrier i x) := by
    have ho : ∀ i, encA i (rest i x) (carrier i x) =
        some (enc i (sx x) (rest i x) (carrier i x)) := by
      intro i
      simp only [encA, sx, ← oracle_rest i x]
    have hh := hit_blind_iff (S (sx x)) (p (sx x)) (mark (sx x)) (det (sx x)) (b1 (sx x)) d x
    change Hit (S (sx x)) (p (sx x)) (det (sx x)) d x ↔ _
    rw [hh]
    simp only [ho]
    constructor
    · rintro ⟨j,a,hq,hk⟩
      obtain ⟨k,hk'⟩ := cover (sx x) x a hk
      have hs : keep (j,k) x := by simpa only [keep, hk'] using hk
      refine ⟨(j,k),hs,?_⟩
      change queryAt _ _ j = _
      rw [← address (j,k) (sx x) x hs, hk']
      exact hq
    · rintro ⟨i,hi,hq⟩
      refine ⟨i.1,site i.2 (sx x) x,?_,hi⟩
      rw [address i (sx x) x hi]
      exact hq
  have he : HitA S sel p det d = (fun x => ∃ i, keep i x ∧
      guess (actual i x) = encA i (rest i x) (carrier i x)) :=
    funext (fun x => propext (events x))
  rw [he]
  exact hit_from_carriers Q2 K weight weight_nonneg rest carrier wr nonneg total product
    encA (fun i r a b h => injective i (stmtOf sel d (oracle i r)) r (Option.some.inj h))
    keep ell blind actual guess factor

/-- PLAN ITEM 10 (pure). A pointwise bound averages over finite independent coins. -/
theorem mixture_bound {O : Type*} [Fintype O] (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o)
    (f g e : O → ℚ) (h : ∀ o, |f o - g o| ≤ e o) :
    |∑ o, ow o * f o - ∑ o, ow o * g o| ≤ ∑ o, ow o * e o := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ o, |ow o * f o - ow o * g o| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum; intro o _
      rw [← mul_sub, abs_mul, abs_of_nonneg (how o)]
      exact mul_le_mul_of_nonneg_left (h o) (how o)

/-- A bound valid for every deterministic coin value, with a right-hand side
independent of the coins, holds for the mixture with the same right-hand side. -/
theorem mixture_bound_const {O : Type*} [Fintype O] (ow : O → ℚ) (how : ∀ o, 0 ≤ ow o)
    (total : ∑ o, ow o = 1) (f g : O → ℚ) (eps : ℚ) (h : ∀ o, |f o - g o| ≤ eps) :
    |∑ o, ow o * f o - ∑ o, ow o * g o| ≤ eps := by
  have hm := mixture_bound ow how f g (fun _ => eps) h
  rwa [← Finset.sum_mul, total, one_mul] at hm

end PTOP.PrivacyGame.Chain.Adaptive

#print axioms PTOP.PrivacyGame.Chain.Adaptive.pipelineA_congr
#print axioms PTOP.PrivacyGame.Chain.Adaptive.prefix_expectationA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.G1A_eq
#print axioms PTOP.PrivacyGame.Chain.Adaptive.hop01A
#print axioms PTOP.PrivacyGame.Chain.Adaptive.hop12A_point
#print axioms PTOP.PrivacyGame.Chain.Adaptive.hop23A_point
#print axioms PTOP.PrivacyGame.Chain.Adaptive.mass_kernelA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.hop34A
#print axioms PTOP.PrivacyGame.Chain.Adaptive.privacy_chain_atA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.privacy_chain_atA_all
#print axioms PTOP.PrivacyGame.Chain.Adaptive.privacy_chainA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.privacy_chain_at_recovered
#print axioms PTOP.PrivacyGame.Chain.Adaptive.pre_any_boundA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.sum_uniform
#print axioms PTOP.PrivacyGame.Chain.Adaptive.adaptive_lift
#print axioms PTOP.PrivacyGame.Chain.Adaptive.alias_boundA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.fresh_tape_hit_boundA
#print axioms PTOP.PrivacyGame.Chain.Adaptive.mixture_bound
#print axioms PTOP.PrivacyGame.Chain.Adaptive.mixture_bound_const
