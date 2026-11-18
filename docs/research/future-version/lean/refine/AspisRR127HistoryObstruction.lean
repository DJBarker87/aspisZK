import AspisV8R19.MemoizedProgramLaw

/-! Fresh parent answers alone do not imply hidden-history transport for an
arbitrary memoised program. The public answer count can depend on the hidden
operand. This diagnostic does not claim a counterexample to the fixed-tree
client or to the missing-label mass bound. -/
set_option autoImplicit false
noncomputable section
namespace AspisV8R19.HiddenHistoryObstruction
open MemoizedProgramLaw OracleResampling AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable

abbrev Address := Bool ⊕ (Bool × Bool)
def leaf : Address := .inl false
def baseline : Address := .inl true
def parent (v slot : Bool) : Address := .inr (v, slot)
abbrev Outcome := Bool × (List Bool × Bool)
abbrev Run := View Address Bool Outcome

/-- The baseline query is adversarial; leaf and parent queries are honest.
Only the baseline answer and the list of parent answers are published. -/
def program : Program Address Bool Outcome :=
  .ask baseline fun b => .ask leaf fun v =>
    .ask (parent v false) fun a =>
      if v then .done (b, [a], v) else
        .ask (parent v true) fun c => .done (b, [a,c], v)

def publicView (r : Run) : Bool × List Bool := (r.2.1, r.2.2.1)
def hidden (r : Run) : Bool := r.2.2.2
def short (r : Run) : Prop := (publicView r).2.length = 1

/-- D is exactly the parent reads that were actually executed, in both
directions. In particular no unread cell is programmed or classified as read. -/
def dependent (H : Address → Bool) : List Address :=
  if H leaf then [parent true false] else [parent false false, parent false true]

theorem exact_coverage (H : Address → Bool) :
    (eval H program).1.map Prod.fst = [baseline,leaf] ++ dependent H := by
  cases hv : H leaf <;> simp [program,eval,dependent,hv]

/-- All reads, including every parent read, are first reads in the shared
table. Hence they are fresh against earlier honest AND adversarial reads. -/
theorem all_reads_fresh (H : Address → Bool) :
    ((eval H program).1.map Prod.fst).Nodup := by
  rw [exact_coverage]
  cases hv : H leaf <;> simp only [dependent,hv,Bool.false_eq_true,
    ite_false,ite_true] <;> simp [baseline,leaf,parent]

theorem no_adversarial_parent (H : Address → Bool) (a : Address)
    (ha : a ∈ dependent H) : a ≠ baseline := by
  cases hv : H leaf
  · simp [dependent,hv] at ha
    rcases ha with rfl | rfl <;> simp [parent,baseline]
  · simp [dependent,hv] at ha
    subst a
    simp [parent,baseline]

/-- No adversarial answer is resampled by changing any honest coordinate. -/
theorem baseline_retained (H : Address → Bool) (v x : Bool) :
    Function.update (Function.update H leaf v) (parent v false) x baseline =
      H baseline := by
  simp [parent,baseline,leaf]

theorem count_reveals_hidden (H : Address → Bool) :
    short (eval H program) ↔ hidden (eval H program) = true := by
  cases hv : H leaf <;> simp [short,publicView,hidden,eval,program,hv]

theorem joint_mass :
    lazyMean program (fun _ => none)
      (fun r => if short r ∧ hidden r = true then 1 else 0) = 1/2 := by
  norm_num [program,lazyMean,put,short,publicView,hidden,baseline,leaf,parent,
    mean,Fintype.sum_bool]

theorem view_mass :
    lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) = 1/2 := by
  norm_num [program,lazyMean,put,short,publicView,baseline,leaf,parent,
    mean,Fintype.sum_bool]

/-- The product law's corresponding rectangle has mass 1/4, not 1/2. -/
theorem product_mass :
    lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) *
      mean (fun v : Bool => if v = true then (1:ℚ) else 0) = 1/4 := by
  rw [view_mass]
  norm_num [mean,Fintype.sum_bool]

theorem fresh_parent_transport_false :
    lazyMean program (fun _ => none)
      (fun r => if short r ∧ hidden r = true then 1 else 0) ≠
    lazyMean program (fun _ => none) (fun r => if short r then 1 else 0) *
      mean (fun v : Bool => if v = true then (1:ℚ) else 0) := by
  rw [joint_mass,product_mass]
  norm_num

/-- The same obstruction holds in the uniform complete-oracle semantics;
it is not an artifact of replacing the memoised interpreter. -/
theorem complete_oracle_obstruction :
    mean (fun H : Address → Bool =>
      if short (eval (complete (fun _ => none) H) program) ∧
        hidden (eval (complete (fun _ => none) H) program) = true then (1:ℚ) else 0) ≠
    mean (fun H : Address → Bool =>
      if short (eval (complete (fun _ => none) H) program) then (1:ℚ) else 0) *
      mean (fun v : Bool => if v = true then (1:ℚ) else 0) := by
  rw [exact_oracle_law program (fun _ => none)
    (fun r => if short r ∧ hidden r = true then 1 else 0),
    exact_oracle_law program (fun _ => none)
    (fun r => if short r then 1 else 0)]
  exact fresh_parent_transport_false

/-- Satisfier: a fixed honest read schedule, still at a label-dependent
parent input, with the same separate baseline adversarial query. -/
def fixed : Program Address Bool Outcome :=
  .ask baseline fun b => .ask leaf fun v =>
    .ask (parent v false) fun a => .done (b,[a],v)

theorem fixed_transport (f : (Bool × List Bool) → Bool → ℚ) :
    lazyMean fixed (fun _ => none) (fun r => f (publicView r) (hidden r)) =
    lazyMean fixed (fun _ => none) (fun r => mean (f (publicView r))) := by
  simp [fixed,lazyMean,put,publicView,hidden,baseline,leaf,parent,
    mean,Fintype.sum_bool]
  ring

/-- Without freshness, even a fixed schedule fails: the baseline adversary
queried one possible parent input. Its answer is retained, never resampled. -/
def cached : Program Address Bool Outcome :=
  .ask (parent false false) fun b => .ask leaf fun v =>
    .ask (parent v false) fun a => .done (b,[a],v)

theorem no_freshness_counterexample :
    lazyMean cached (fun _ => none)
      (fun r => if (publicView r).2 = [(publicView r).1] ∧ hidden r = false then 1 else 0) = 1/2 ∧
    lazyMean cached (fun _ => none)
      (fun r => if (publicView r).2 = [(publicView r).1] then 1 else 0) *
      mean (fun v : Bool => if v = false then (1:ℚ) else 0) = 3/8 := by
  norm_num [cached,lazyMean,put,publicView,hidden,parent,leaf,
    mean,Fintype.sum_bool]

#print axioms exact_coverage
#print axioms all_reads_fresh
#print axioms no_adversarial_parent
#print axioms baseline_retained
#print axioms count_reveals_hidden
#print axioms joint_mass
#print axioms view_mass
#print axioms product_mass
#print axioms fresh_parent_transport_false
#print axioms complete_oracle_obstruction
#print axioms fixed_transport
#print axioms no_freshness_counterexample
end AspisV8R19.HiddenHistoryObstruction
