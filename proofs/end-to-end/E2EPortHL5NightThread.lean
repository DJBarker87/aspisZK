import contracts.RuntimeCpi_children28

set_option autoImplicit false

namespace AspisE2E.PortH.L5.Sat
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool.Logged28

/-- A root body's atomic steps and its immediate calls, in execution order.
The body of a nested call belongs to that call. -/
def directSteps : Execution21 → List Execution21
  | e@(.atom _ _) => [e]
  | e@(.call _ _ _ _ _ _ _) => [e]
  | .seq a b => directSteps a ++ directSteps b

def isCall : Execution21 → Bool
  | .call .. => true
  | _ => false

theorem directSteps_calls (e : Execution21) :
    (directSteps e).filter isCall = directCalls22 e := by
  induction e with
  | atom => rfl
  | call => rfl
  | seq a b ha hb => simp only [directSteps, directCalls22, List.filter_append, ha, hb]

private theorem thread_append {front back : List Execution21} {start middle finish : PhysicalAccountState}
    (ha : Thread21 front start middle) (hb : Thread21 back middle finish) :
    Thread21 (front ++ back) start finish := by
  induction ha with
  | nil => exact hb
  | cons a rest b _ he _ ih => exact Thread21.cons a (rest ++ back) b finish he (ih hb)

private theorem thread_prefix (front : List Execution21)
    {back : List Execution21} {start finish : PhysicalAccountState}
    (h : Thread21 (front ++ back) start finish) : ∃ middle, Thread21 front start middle := by
  induction front generalizing start with
  | nil => exact ⟨start, Thread21.nil start⟩
  | cons a front ih =>
    cases h with
    | cons _ _ _ _ he ht =>
      obtain ⟨middle, hm⟩ := ih ht
      exact ⟨middle, Thread21.cons a front start middle he hm⟩

theorem directSteps_thread {atom invoke} {e : Execution21} (h : e.Valid atom invoke) :
    Thread21 (directSteps e) e.pre e.post := by
  induction e with
  | atom =>
    exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  | call =>
    exact Thread21.cons _ [] _ _ rfl (Thread21.nil _)
  | seq a b ha hb =>
    change a.Valid atom invoke ∧ b.Valid atom invoke ∧ a.post = b.pre at h
    rw [← h.2.2] at hb
    exact thread_append (ha h.1) (hb h.2.1)

/-- When the direct steps start with the CPI list, validity supplies all
initial and adjacent CPI state links. The suffix may mutate the root
endpoint. -/
theorem rootChildren_thread {atom invoke} {ix accounts signers before after success body}
    {suffix : List Execution21}
    (hv : (Execution21.call ix accounts signers before after success body).Valid atom invoke)
    (horder : directSteps body = directCalls22 body ++ suffix) :
    ∃ middle, Thread21 (directCalls22 body) before middle := by
  have ht := directSteps_thread hv.2.1
  rw [horder, hv.2.2.1] at ht
  exact thread_prefix _ ht

/-- Dropping a state-changing direct atom can erase the initial state link
even for a valid root with a successful child. -/
theorem rootChildren_thread_counterexample
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (a b : PhysicalAccountState) (hne : a ≠ b) :
    ∃ root, root.pre = a ∧ root.RootSuccess ∧
      root.Valid (fun _ _ => True) (fun _ _ _ _ _ _ _ => True) ∧
      rootChildren root ≠ [] ∧ ¬ ∃ stop, Thread21 (rootChildren root) root.pre stop := by
  let child := Execution21.call ix accounts [] b b true (.atom b b)
  let root := Execution21.call ix accounts [] a b true (.seq (.atom a b) child)
  refine ⟨root, rfl, rfl, ⟨trivial, ⟨trivial, ⟨trivial, trivial, rfl, rfl⟩, rfl⟩, rfl, rfl⟩, ?_, ?_⟩
  · change [child] ≠ []
    simp
  · change ¬ ∃ stop, Thread21 [child] a stop
    rintro ⟨stop, h⟩
    cases h with
    | cons _ _ _ _ he _ => exact hne he.symm

#print axioms directSteps_thread
#print axioms rootChildren_thread
#print axioms rootChildren_thread_counterexample

end AspisE2E.PortH.L5.Sat
