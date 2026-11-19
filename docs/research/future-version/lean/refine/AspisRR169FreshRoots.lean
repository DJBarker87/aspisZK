import AspisRR169Honest

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Corrected publication law: distinct honest parent inputs are necessary.
This premise concerns honest sampled values, never a suffix or an adversary. -/
theorem fresh_roots_law (left right : State) (different : right ≠ left)
    (score : State × State → ℚ) :
    lazyMean (publishParents left right) emptyTable (fun r => score r.2) =
      mean (fun rootLeft : State => mean (fun rootRight : State => score (rootLeft,rootRight))) := by
  have addresses : Fixed.nodeAddress right 0 ≠ Fixed.nodeAddress left 0 :=
    fun eq => different (Round167.parent_address_injective eq)
  simp only [publishParents,lazyMean,emptyTable,put,if_neg addresses]

/-- Root publication followed by an entirely arbitrary stopped suffix. The
entire suffix view, its output and the published roots remain in the score.
The two honest parent writes are retained in the actual cache. -/
theorem fresh_roots_boundary_blindness {O : Type}
    (left right : State) (different : right ≠ left)
    (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ) :
    let danger := fun input => Round56.SuppliedLabel input left ∨ Round56.SuppliedLabel input right
    lazyMean (publishParents left right) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p r.2)) (Round167.cacheWrites r.1 emptyTable)
        (score r.2)) =
      mean (fun rootLeft : State => mean (fun rootRight : State =>
        lazyMean (Round167.stopBefore danger (p (rootLeft,rootRight))) emptyTable
          (score (rootLeft,rootRight)))) := by
  intro danger
  have eraseCache : lazyMean (publishParents left right) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p r.2)) (Round167.cacheWrites r.1 emptyTable)
        (score r.2)) =
    lazyMean (publishParents left right) emptyTable (fun r =>
      lazyMean (Round167.stopBefore danger (p r.2)) emptyTable (score r.2)) := by
    apply OracleProgramLawExt.lazyMean_eq_of_eval
    intro H
    exact Round167.boundary_observation_blindness danger
      (eval H (publishParents left right)).1 emptyTable
      (publication_write_shape left right H) _ _
  exact eraseCache.trans (fresh_roots_law left right different
    (fun roots => lazyMean (Round167.stopBefore danger (p roots)) emptyTable (score roots)))

/-- The excluded honest-parent alias has positive mass under independent
uniform hidden leaf answers. Injective salts do not remove this branch. -/
theorem honest_parent_alias_mass :
    mean (fun left : State => mean (fun right : State =>
      if right = left then (1:ℚ) else 0)) = 1/(2:ℚ)^256 := by
  have each (left : State) :
      mean (fun right : State => if right = left then (1:ℚ) else 0) =
        1/(Fintype.card State : ℚ) := by
    simp [mean]
  simp only [each,mean_const,Round168.seed_card,Nat.cast_pow,Nat.cast_ofNat]

/-- There is no label-independent publication law covering both the alias
and nonalias cases, even when no adversary has yet been run. -/
theorem no_common_publication_law :
    ¬ ∃ law : (State × State → ℚ) → ℚ,
      ∀ left right score,
        lazyMean (publishParents left right) emptyTable (fun r => score r.2) = law score := by
  rintro ⟨law,all⟩
  have same := (all 0 0 (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)).trans
    (all (fun _ => 1) 0 (fun roots => if roots.1 = roots.2 then (1:ℚ) else 0)).symm
  exact publication_blindness_counterexample.2.2 same

#print axioms fresh_roots_law
#print axioms fresh_roots_boundary_blindness
#print axioms honest_parent_alias_mass
#print axioms no_common_publication_law
end AspisRR.Round169
end
