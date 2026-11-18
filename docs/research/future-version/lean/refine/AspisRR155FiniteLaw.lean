import AspisRR154Toy

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round155
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
open AspisRR.Repaired
attribute [local instance] Classical.propDecidable

variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

/-- Finite symbolic enumeration of the memoized program's output law. -/
def outputs : Program I A O → Table I A → Law O
  | .done o, _ => [(o,1)]
  | .ask a next, tab => match tab a with
    | some v => outputs (next v) tab
    | none => (Finset.univ.toList : List A).flatMap fun v =>
        (outputs (next v) (put tab a v)).map fun ow =>
          (ow.1,ow.2 / (Fintype.card A : ℚ))

theorem score_flatMap {X Y : Type} (xs : List X) (g : X → List Y) (f : Y → ℚ) :
    ((xs.flatMap g).map f).sum = (xs.map fun x => ((g x).map f).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]

theorem score_div (xs : Law O) (f : O → ℚ) (d : ℚ) :
    ((xs.map fun ow => (ow.1,ow.2/d)).map (fun ow => ow.2*f ow.1)).sum =
      ((xs.map (fun ow => ow.2*f ow.1)).sum)/d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem sum_div (xs : List ℚ) (d : ℚ) :
    (xs.map fun q => q/d).sum = xs.sum/d := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem outputs_score (P : Program I A O) (tab : Table I A) (f : O → ℚ) :
    ((outputs P tab).map (fun ow => ow.2 * f ow.1)).sum =
      lazyMean P tab (fun r => f r.2) := by
  induction P generalizing tab with
  | done o => simp [outputs,lazyMean]
  | ask a next ih =>
    cases ht : tab a with
    | some v => simpa only [outputs,lazyMean,ht] using ih v tab
    | none =>
      simp only [outputs,lazyMean,ht]
      rw [score_flatMap]
      simp_rw [score_div,ih]
      rw [show (Finset.univ.toList.map fun v =>
          lazyMean (next v) (put tab a v) (fun r => f r.2) / (Fintype.card A : ℚ)).sum =
          ((Finset.univ.toList.map fun v =>
          lazyMean (next v) (put tab a v) (fun r => f r.2)).sum) / (Fintype.card A : ℚ) by
        simpa only [List.map_map,Function.comp_def] using
          sum_div (Finset.univ.toList.map fun v =>
            lazyMean (next v) (put tab a v) (fun r => f r.2)) (Fintype.card A : ℚ)]
      rw [Finset.sum_map_toList]
      rfl

theorem outputs_nonnegative (P : Program I A O) (tab : Table I A) :
    ∀ ow ∈ outputs P tab, 0 ≤ ow.2 := by
  induction P generalizing tab with
  | done o => intro ow mem; simp only [outputs,List.mem_singleton] at mem; subst ow; norm_num
  | ask a next ih =>
    cases ht : tab a with
    | some v => simpa only [outputs,ht] using ih v tab
    | none =>
      intro ow mem
      simp only [outputs,ht,List.mem_flatMap,List.mem_map] at mem
      obtain ⟨v,_,old,hold,eq⟩ := mem
      subst ow
      exact div_nonneg (ih v _ old hold) (Nat.cast_nonneg _)

theorem outputs_isLaw (P : Program I A O) (tab : Table I A) : IsLaw (outputs P tab) := by
  refine ⟨outputs_nonnegative P tab,?_⟩
  have total := outputs_score P tab (fun _ => (1:ℚ))
  simpa only [mul_one,FS.lazyMean_const] using total

/-- The private execution distribution is derived from the program, then
passed through the existing fixed replay interpreter. -/
def runLaw (code : Program Bytes State (JointCall PVSim.Round23.Provenance.SRun)) :
    Table Bytes State → Law PVSim.Round23.Provenance.SRun :=
  fun tab => (outputs code tab).map fun ow => (ow.1.privateRun,ow.2)

#print axioms outputs_score
#print axioms outputs_nonnegative
#print axioms outputs_isLaw
end AspisRR.Round155
end
