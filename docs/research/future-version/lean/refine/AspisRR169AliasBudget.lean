import AspisRR169FreshRoots

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round169
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean
variable {O : Type}

def parentDanger (left right : State) (input : Bytes) : Prop :=
  Round56.SuppliedLabel input left ∨ Round56.SuppliedLabel input right

def actualBoundary (left right : State) (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ) : ℚ :=
  lazyMean (publishParents left right) emptyTable (fun r =>
    lazyMean (Round167.stopBefore (parentDanger left right) (p r.2))
      (Round167.cacheWrites r.1 emptyTable) (score r.2))

def referenceBoundary (left right : State) (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ) : ℚ :=
  mean (fun rootLeft : State => mean (fun rootRight : State =>
    lazyMean (Round167.stopBefore (parentDanger left right) (p (rootLeft,rootRight)))
      emptyTable (score (rootLeft,rootRight))))

/-- An explicit correction: the honest-parent alias is charged once. The
suffix is unrestricted. Bounds concern only the test function's range. -/
theorem boundary_alias_bound (p : State × State → Program Bytes State O)
    (score : State × State → View Bytes State (Option O) → ℚ)
    (unit : ∀ roots view, 0 ≤ score roots view ∧ score roots view ≤ 1) :
    mean (fun left : State => mean (fun right : State => actualBoundary left right p score)) ≤
      mean (fun left : State => mean (fun right : State => referenceBoundary left right p score)) +
        1/(2:ℚ)^256 := by
  have step (left right : State) :
      actualBoundary left right p score ≤ referenceBoundary left right p score +
        (if right = left then (1:ℚ) else 0) := by
    by_cases same : right = left
    · have upper : actualBoundary left right p score ≤ 1 := by
        exact (LazyContext.bounds _ _ _ (fun r => LazyContext.bounds _ _ _ (unit r.2))).2
      have lower : 0 ≤ referenceBoundary left right p score := by
        have h (a b : State) : 0 ≤
            lazyMean (Round167.stopBefore (parentDanger left right) (p (a,b)))
              emptyTable (score (a,b)) := (LazyContext.bounds _ _ _ (unit (a,b))).1
        have ha (a : State) := mean_mono (h a)
        simp only [mean_const] at ha
        have hb := mean_mono ha
        simpa only [referenceBoundary,mean_const] using hb
      rw [if_pos same]
      linarith
    · have eq : actualBoundary left right p score = referenceBoundary left right p score :=
        fresh_roots_boundary_blindness left right same p score
      rw [eq,if_neg same,add_zero]
  have averaged := mean_mono (fun left : State => mean_mono (step left))
  simp only [HonestIdeal.mean_add,honest_parent_alias_mass] at averaged
  exact averaged

#print axioms boundary_alias_bound
end AspisRR.Round169
end
