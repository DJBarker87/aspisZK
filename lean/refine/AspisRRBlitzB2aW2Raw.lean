import AspisRRBlitzB2aW2Frozen

set_option autoImplicit false
namespace AspisRR.BlitzB2aW2
open HonestCall HonestCall.Rev2 AspisRR.RealCoupling AspisRR.RealSimSplit
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- Exact raw sublog of one frozen external invocation, including invocations
which hit patches. This is stronger than the older patch-free-only receipt. -/
theorem external_raw
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) {R : Type} (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A),
    pfTable (marked ((embed (external P o p st ss)).runFrom H s).journal) =
      (progRun (effective s.patches H) p).2.filter (fun qa => (findPatch s.patches qa.1).isNone) := by
  induction p with
  | done r => intro st ss s; rfl
  | ask q next ih =>
    intro st ss s
    simp only [external, embed, runFrom_read_eq]
    cases hp : findPatch s.patches q with
    | none =>
      simp only [hitList, hp, List.nil_append, marked, hitOwner_runFrom, pfTable,
        List.filterMap_cons, progRun, List.filter_cons, Option.isNone_none, ↓reduceIte]
      exact congrArg (List.cons (q, effective s.patches H q)) (ih _ _ _ _)
    | some v =>
      simp only [hitList, hp, List.singleton_append, marked, hitOwner, pfTable,
        List.filterMap_cons, progRun, List.filter_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _

/-- A patched-read marker inside this invocation really refers to one of its
reads. No global ordinal-uniqueness assumption is needed for this local fact. -/
theorem external_patched_read
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (H : Q → A) (o : Origin) {R : Type} (p : HonestCall.Program Q A R) :
    ∀ (st : Store) (ss : SimStore) (s : OracleState Q A) (q : Q) (k : Nat),
    Aux.patchedRead o q k ∈ auxOf ((embed (external P o p st ss)).runFrom H s).journal →
      q ∈ ((progRun (effective s.patches H) p).2.map Prod.fst) := by
  induction p with
  | done r => intro st ss s q k h; simp [external, embed, PTrace.runFrom, auxOf] at h
  | ask a next ih =>
    intro st ss s q k h
    simp only [external, embed, runFrom_read_eq] at h
    cases hp : findPatch s.patches a with
    | none =>
      simp only [hitList, hp, List.nil_append, auxOf] at h
      exact List.mem_cons_of_mem _ (ih _ _ _ {s with reads := (a,o) :: s.reads} q k h)
    | some v =>
      simp only [hitList, hp, List.singleton_append, auxOf, List.mem_cons] at h
      rcases h with h | h
      · have eq : q = a := by cases h; rfl
        subst q
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ _ _ {s with reads := (a,o) :: s.reads} q k h)

end AspisRR.BlitzB2aW2
#check AspisRR.BlitzB2aW2.external_raw
#print axioms AspisRR.BlitzB2aW2.external_raw
#check AspisRR.BlitzB2aW2.external_patched_read
#print axioms AspisRR.BlitzB2aW2.external_patched_read
