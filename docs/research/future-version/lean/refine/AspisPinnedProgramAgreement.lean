import AspisV8R19.MemoizedProgramLaw

/-! Symbolic finite-record transport. Coverage is checked on the reference
run, including repeated queries; both the complete trace and result agree. -/
set_option autoImplicit false
namespace AspisRefine.PinnedProgramAgreement
open AspisV8R19.MemoizedProgramLaw
variable {I A O : Type}

def Agrees (pairs : List (I × A)) (H : I → A) : Prop :=
  ∀ p ∈ pairs, H p.1 = p.2

theorem eval_of_trace_agreement (p : Program I A O) (H K : I → A)
    (h : ∀ q ∈ (eval K p).1, H q.1 = K q.1) : eval H p = eval K p := by
  induction p with
  | done o => rfl
  | ask i next ih =>
    have hi : H i = K i := h (i,K i) (by simp only [eval, List.mem_cons, true_or])
    have ht := ih (K i) (fun q hq => h q (by
      simp only [eval, List.mem_cons]; exact Or.inr hq))
    simp only [eval, hi, ht]

theorem eval_of_recorded (pairs : List (I × A)) (p : Program I A O) (H K : I → A)
    (hH : Agrees pairs H) (hK : Agrees pairs K)
    (cover : ∀ q ∈ (eval K p).1, ∃ a, (q.1,a) ∈ pairs) :
    eval H p = eval K p := by
  apply eval_of_trace_agreement
  intro q hq
  obtain ⟨a,ha⟩ := cover q hq
  exact (hH _ ha).trans (hK _ ha).symm

#print axioms eval_of_trace_agreement
#print axioms eval_of_recorded
end AspisRefine.PinnedProgramAgreement
