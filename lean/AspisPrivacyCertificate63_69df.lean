import AspisPrivacyCertificate63_69cr

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false

/-- A pure relation on oracle programs: asks align, addresses may differ,
and equal received answers retain the relation. No execution axiom or row. -/
inductive ProgramPair69 {I J A O P : Type} (R : O → P → Prop) :
    Program I A O → Program J A P → Prop
  | done (o : O) (p : P) (related_added : R o p) : ProgramPair69 R (.done o) (.done p)
  | ask (a : I) (b : J) (k : A → Program I A O) (l : A → Program J A P)
      (next_added : ∀ v, ProgramPair69 R (k v) (l v)) : ProgramPair69 R (.ask a k) (.ask b l)

/-- Bind preserves the structural program relation. ADDED continuation
fact is purely relational; no oracle or execution hypothesis. -/
theorem programPair_bind69 {I J A O P X Y : Type} (R : O → P → Prop) (S : X → Y → Prop)
    (p : Program I A O) (q : Program J A P) (k : O → Program I A X) (l : P → Program J A Y)
    (pair_added : ProgramPair69 R p q)
    (continuation_added : ∀ o p, R o p → ProgramPair69 S (k o) (l p)) :
    ProgramPair69 S (bind p k) (bind q l) := by
  induction pair_added with
  | done o p related_added => exact continuation_added o p related_added
  | ask a b kp lp next_added ih => exact .ask a b _ _ ih

#print axioms programPair_bind69
end PTOP.AspisPrivacyCertificate62
