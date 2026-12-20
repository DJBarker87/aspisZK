import F2CountWitness
import F2CountExtScan
import F2CountExtObstruction

/-! Candidate accounting at the permutation-query level. Public answers are still
supplied separately. Costs here concern explicit permutation queries. -/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.F2Night

open HonestCall
open AspisE2E.IdealKeyRecovery AspisE2E.F2WitnessIdeal AspisE2E.F2Reduction
open AspisE2E.F2Count AspisE2E.F2CountExt
open AspisE2E.WitnessHardnessN1 (Key)
open AspisV8R15.ExactTowerBase (M31Exact)

def derive (x : Point) : PermQ M31Exact Key :=
  match x.2 with
  | none => ownerKeyQ x.1
  | some salt => nullifierHashQ x.1 salt

theorem derive_run (F : PState → PState) (x : Point) :
    run F (derive x) = inducedKDF F x := by
  obtain ⟨key, tag⟩ := x
  cases tag <;> rfl

theorem derive_count (F : PState → PState) (x : Point) :
    (qs F (derive x)).length = if x.2.isSome then 2 else 1 := by
  obtain ⟨key, tag⟩ := x
  cases tag <;> rfl

variable {R : Type}

/-- Inline each KDF query at the point where its answer is needed. -/
def expand : KQ R → PermQ M31Exact R
  | .ret r => .ret r
  | .query x k => (derive x).bind fun y => expand (k y)

theorem expand_run (F : PState → PState) (p : KQ R) :
    run F (expand p) = run (inducedKDF F) p := by
  induction p with
  | ret => rfl
  | query x k ih =>
    rw [expand, F2WitnessIdeal.run_bind, derive_run, ih]
    rfl

theorem expand_queries (F : PState → PState) (p : KQ R) :
    qs F (expand p) = (qs (inducedKDF F) p).flatMap (fun x => qs F (derive x)) := by
  induction p with
  | ret => rfl
  | query x k ih =>
    change qs F ((derive x).bind fun y => expand (k y)) =
      (x :: qs (inducedKDF F) (k (inducedKDF F x))).flatMap _
    rw [qs_bind, derive_run, ih, List.flatMap_cons]

theorem expand_count_le (F : PState → PState) (p : KQ R) :
    (qs F (expand p)).length ≤ 2 * (qs (inducedKDF F) p).length := by
  induction p with
  | ret => exact Nat.le_refl _
  | query x k ih =>
    change (qs F ((derive x).bind fun y => expand (k y))).length ≤
      2 * (x :: qs (inducedKDF F) (k (inducedKDF F x))).length
    rw [qs_bind, derive_run, List.length_append, derive_count, List.length_cons]
    have h := ih (inducedKDF F x)
    split <;> omega

#print axioms derive_run
#print axioms derive_count
#print axioms expand_run
#print axioms expand_queries
#print axioms expand_count_le

end AspisE2E.F2Night
