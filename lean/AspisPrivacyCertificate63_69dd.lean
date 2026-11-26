import AspisPrivacyCertificate63_69df

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
set_option autoImplicit false

/-- Equal answers at only the COMMON actual indices suffice; initial log
length equality is discharged by induction. ADDED facts are the structural
program relation and local overlapping-answer implication. -/
theorem programPair_eval69 {I J A O P : Type} (R : O → P → Prop) (H : I → A) (H' : J → A)
    (p : Program I A O) (q : Program J A P) (pair_added : ProgramPair69 R p q)
    : (∀ (i : Nat) (a : I × A) (b : J × A), (eval H p).1[i]? = some a → (eval H' q).1[i]? = some b → a.2 = b.2) →
    R (eval H p).2 (eval H' q).2 ∧ (eval H p).1.map Prod.snd = (eval H' q).1.map Prod.snd := by
  induction pair_added with
  | done o p related_added => intro answers_added; exact ⟨related_added,rfl⟩
  | ask a b k l next_added ih =>
    intro answers_added
    have head_added : H a = H' b := answers_added 0 (a,H a) (b,H' b) rfl rfl
    have tail_added := ih (H a) (by
      intro i c d left_added right_added
      apply answers_added (i+1) c d
      · simpa only [eval,List.getElem?_cons_succ] using left_added
      · simpa only [eval,List.getElem?_cons_succ,← head_added] using right_added)
    constructor
    · simpa only [eval,← head_added] using tail_added.1
    · simp only [eval,← head_added,List.map_cons,tail_added.2]

#print axioms programPair_eval69
end PTOP.AspisPrivacyCertificate62
