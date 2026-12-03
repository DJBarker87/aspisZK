import AspisRR244First

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round284
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Address-keyed replay: an already cached address incurs no new query. -/
def cached {I A O : Type} (T : I → Option A) : Program I A O → Program I A O
  | .done o => .done o
  | .ask i next => match T i with
    | some a => cached T (next a)
    | none => .ask i (fun a => cached T (next a))

/-- A consistent cache preserves the result of a replay. -/
theorem cached_result {I A O : Type} (T : I → Option A) (H : I → A)
    (consistent : ∀ i a, T i = some a → H i = a) (p : Program I A O) :
    (eval H (cached T p)).2 = (eval H p).2 := by
  induction p with
  | done o => rfl
  | ask i next ih =>
    cases h : T i with
    | none => simp only [cached, h, eval]; exact ih (H i)
    | some a =>
      have ha := consistent i a h
      simp only [cached, h, eval]
      rw [ha]
      exact ih a

/-- Repeating an already cached read changes the recorded log. -/
theorem address_cache_loses_repeated_read :
    (eval (fun _ : Bool => true)
      (cached (fun _ : Bool => some true) (.ask false (fun _ => .done ())))).1 ≠
    (eval (fun _ : Bool => true) (.ask false (fun _ => .done ()))).1 := by
  decide

#print axioms cached_result
#print axioms address_cache_loses_repeated_read
end AspisRR.Round284
end

-- The cache preserves values but does not preserve query multiplicity.
-- Replay log correspondence requires a position-aware prefix boundary.
