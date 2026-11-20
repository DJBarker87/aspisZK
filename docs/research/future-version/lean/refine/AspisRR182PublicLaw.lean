import AspisRR181SuffixBudgets

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round182
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- A grammar for an honest visible phase. No suffix is required to satisfy it. -/
def PublicReads {O : Type} (visible : Bytes → Prop) : Program Bytes State O → Prop
  | .done _ => True
  | .ask input next => visible input ∧ ∀ answer, PublicReads visible (next answer)

theorem public_reads_bind {X Y : Type} (visible : Bytes → Prop)
    (p : Program Bytes State X) (next : X → Program Bytes State Y)
    (hp : PublicReads visible p) (hn : ∀ x, PublicReads visible (next x)) :
    PublicReads visible (bind p next) := by
  induction p with
  | done x => exact hn x
  | ask input tail ih => exact ⟨hp.1,fun a => ih a (hp.2 a)⟩

/-- Equality of visible phases includes their complete logs and every hit. -/
theorem public_reads_law {O : Type} (visible : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads visible p)
    (t u : Table Bytes State) (agree : ∀ input, visible input → t input = u input)
    (score : View Bytes State O → ℚ) : lazyMean p t score = lazyMean p u score := by
  induction p generalizing t u score with
  | done _ => rfl
  | ask input next ih =>
    have eq := agree input hp.1
    simp only [lazyMean,← eq]
    cases hit : t input with
    | some a => exact ih a (hp.2 a) t u agree _
    | none =>
      apply mean_congr
      intro a
      apply ih a (hp.2 a)
      intro key pub
      by_cases same : key = input
      · simp only [put,if_pos same]
      · simp only [put,if_neg same,agree key pub]

/-- Arbitrary hidden finite writes may be removed from an honest visible
phase. The observable may retain Collision and all hidden indicators. -/
theorem public_cache_law {O : Type} (visible : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads visible p)
    (t : Table Bytes State) (empty : ∀ input, visible input → t input = none)
    (entries : List (Bytes × State))
    (hidden : ∀ entry ∈ entries, ¬ visible entry.1)
    (score : View Bytes State O → ℚ) :
    lazyMean p (Round167.cacheWrites entries t) score = lazyMean p emptyTable score := by
  apply public_reads_law visible p hp
  intro input pub
  rw [Round167.cacheWrites_safe (fun a => ¬ visible a) entries t hidden input
    (not_not.mpr pub),empty input pub]
  rfl

/-- Joint, unnormalized factorization. Roots and the visible oracle are
outside the hidden mean, even when the score couples every coordinate.
The premises describe only honest cache writes and the honest visible phase. -/
theorem joint_public_factorization {Private Roots O : Type}
    [Fintype Private] [Nonempty Private] [Fintype Roots] [Nonempty Roots]
    (visible : Bytes → Prop) (p : Roots → Program Bytes State O)
    (hp : ∀ roots, PublicReads visible (p roots))
    (t : Private → Table Bytes State)
    (empty : ∀ v input, visible input → t v input = none)
    (entries : Private → Roots → List (Bytes × State))
    (hidden : ∀ v roots entry, entry ∈ entries v roots → ¬ visible entry.1)
    (score : Private → Roots → View Bytes State O → ℚ) :
    mean (fun v : Private => mean (fun roots : Roots =>
      lazyMean (p roots) (Round167.cacheWrites (entries v roots) (t v)) (score v roots))) =
    mean (fun roots : Roots => lazyMean (p roots) emptyTable
      (fun r => mean (fun v : Private => score v roots r))) := by
  trans mean (fun v : Private => mean (fun roots : Roots =>
    lazyMean (p roots) emptyTable (score v roots)))
  · apply mean_congr
    intro v
    apply mean_congr
    intro roots
    exact public_cache_law visible (p roots) (hp roots) (t v) (empty v)
      (entries v roots) (hidden v roots) (score v roots)
  · rw [HonestIdeal.mean_comm]
    apply mean_congr
    intro roots
    exact lazyMean_mean (p roots) emptyTable (fun v r => score v roots r)

#print axioms public_reads_bind
#print axioms public_reads_law
#print axioms public_cache_law
#print axioms joint_public_factorization
end AspisRR.Round182
end
