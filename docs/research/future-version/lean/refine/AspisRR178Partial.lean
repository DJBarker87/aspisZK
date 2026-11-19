import AspisRR178FirstReads

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Retain the initially installed cells; renew every other syntactic read.
Aliases among renewed cells are excluded by PartialFresh on both sides. -/
def partialMean (installed : Table I A) : Program I A O → (View I A O → ℚ) → ℚ
  | .done o, score => score ([],o)
  | .ask input next, score =>
    match installed input with
    | some answer => partialMean installed (next answer)
        (fun r => score ((input,answer)::r.1,r.2))
    | none => mean (fun answer => partialMean installed (next answer)
        (fun r => score ((input,answer)::r.1,r.2)))

/-- A renewed cell must be fresh at this logical write. Installed cells
are hits and must return their installed value. This constrains honest
execution data only, with no restriction on a suffix. -/
def PartialFresh (installed : Table I A) : Table I A → List (I × A) → Prop
  | _, [] => True
  | current, (input,answer)::rest =>
    (match installed input with
     | some value => answer = value
     | none => current input = none) ∧
      PartialFresh installed (put current input answer) rest

/-- The current table extends the initially installed table. -/
def Extends (installed current : Table I A) : Prop :=
  ∀ input answer, installed input = some answer → current input = some answer

theorem extends_put (installed current : Table I A) (extension : Extends installed current)
    (input : I) (answer : A)
    (valid : ∀ value, installed input = some value → answer = value) :
    Extends installed (put current input answer) := by
  intro key value hit
  by_cases same : key = input
  · subst key; simp only [put,ite_true,valid value hit]
  · simpa only [put,if_neg same] using extension key value hit

theorem partialMean_const (p : Program I A O) (installed : Table I A) (c : ℚ) :
    partialMean installed p (fun _ => c) = c := by
  induction p with
  | done _ => rfl
  | ask input next ih => cases hit : installed input <;> simp only [partialMean,hit,ih,mean_const]

/-- Exact partially pre-sampled law on its good subdistribution. Cached
labels are retained; non-label writes are independent, without normalization. -/
theorem partial_fresh_law (p : Program I A O) (installed current : Table I A)
    (extension : Extends installed current) (score : View I A O → ℚ) :
    lazyMean p current (fun r => if PartialFresh installed current r.1 then score r else 0) =
      partialMean installed p (fun r => if PartialFresh installed current r.1 then score r else 0) := by
  induction p generalizing current score with
  | done _ => rfl
  | ask input next ih =>
    cases hit : installed input with
    | some value =>
      have actual := extension input value hit
      simp only [lazyMean,actual,partialMean,hit,PartialFresh,true_and]
      exact ih value (put current input value) (extends_put installed current extension input value
        (fun v hv => Option.some.inj (hit.symm.trans hv))) _
    | none =>
      cases cached : current input with
      | some value =>
        simp only [lazyMean,cached,partialMean,hit,PartialFresh,Option.some_ne_none,false_and,
          ite_false,lazyMean_const,partialMean_const,mean_const]
      | none =>
        simp only [lazyMean,cached,partialMean,hit,PartialFresh,true_and]
        apply mean_congr
        intro value
        exact ih value (put current input value) (extends_put installed current extension input value
          (fun v hv => False.elim (by rw [hit] at hv; cases hv))) _

theorem partial_bind {X Y : Type} (p : Program I A X) (next : X → Program I A Y)
    (installed : Table I A) (score : View I A Y → ℚ) :
    partialMean installed (bind p next) score =
      partialMean installed p (fun r => partialMean installed (next r.2)
        (fun s => score (r.1 ++ s.1,s.2))) := by
  induction p generalizing score with
  | done _ => rfl
  | ask input tail ih =>
    cases hit : installed input with
    | some answer =>
      simp only [AspisV8R19.OracleProgramOps.bind,partialMean,hit]
      exact ih answer _
    | none =>
      simp only [AspisV8R19.OracleProgramOps.bind,partialMean,hit]
      exact mean_congr (fun answer => ih answer _)

#print axioms extends_put
#print axioms partialMean_const
#print axioms partial_fresh_law
#print axioms partial_bind
end AspisRR.Round178
end
