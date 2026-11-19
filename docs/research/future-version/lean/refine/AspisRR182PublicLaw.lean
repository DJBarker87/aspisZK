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

/-- A grammar for an honest public phase. No suffix is required to satisfy it. -/
def PublicReads {O : Type} (public : Bytes → Prop) : Program Bytes State O → Prop
  | .done _ => True
  | .ask input next => public input ∧ ∀ answer, PublicReads public (next answer)

theorem public_reads_bind {X Y : Type} (public : Bytes → Prop)
    (p : Program Bytes State X) (next : X → Program Bytes State Y)
    (hp : PublicReads public p) (hn : ∀ x, PublicReads public (next x)) :
    PublicReads public (bind p next) := by
  induction p with
  | done x => exact hn x
  | ask input tail ih => exact ⟨hp.1,fun a => ih a (hp.2 a)⟩

/-- Equality of public phases includes their complete logs and every hit. -/
theorem public_reads_law {O : Type} (public : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads public p)
    (t u : Table Bytes State) (agree : ∀ input, public input → t input = u input)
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

/-- Arbitrary private finite writes may be removed from an honest public
phase. The observable may retain Collision and all private indicators. -/
theorem public_cache_law {O : Type} (public : Bytes → Prop)
    (p : Program Bytes State O) (hp : PublicReads public p)
    (t : Table Bytes State) (empty : ∀ input, public input → t input = none)
    (entries : List (Bytes × State))
    (private : ∀ entry ∈ entries, ¬ public entry.1)
    (score : View Bytes State O → ℚ) :
    lazyMean p (Round167.cacheWrites entries t) score = lazyMean p emptyTable score := by
  apply public_reads_law public p hp
  intro input pub
  rw [Round167.cacheWrites_safe (fun a => ¬ public a) entries t private input
    (not_not.mpr pub),empty input pub]
  rfl

/-- Joint, unnormalized factorization. Roots and the public oracle are
outside the private mean, even when the score couples every coordinate.
The premises describe only honest cache writes and the honest public phase. -/
theorem joint_public_factorization {Private Roots O : Type}
    [Fintype Private] [Nonempty Private] [Fintype Roots] [Nonempty Roots]
    (public : Bytes → Prop) (p : Roots → Program Bytes State O)
    (hp : ∀ roots, PublicReads public (p roots))
    (t : Private → Table Bytes State)
    (empty : ∀ v input, public input → t v input = none)
    (entries : Private → Roots → List (Bytes × State))
    (private : ∀ v roots entry, entry ∈ entries v roots → ¬ public entry.1)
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
    exact public_cache_law public (p roots) (hp roots) (t v) (empty v)
      (entries v roots) (private v roots) (score v roots)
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
