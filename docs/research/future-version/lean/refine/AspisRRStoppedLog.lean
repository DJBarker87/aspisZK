import AspisRRMaterializedLog

/-! Charged ghost completion after an actual chronological prefix. The exact
prefix and materialization log enter score. Conflict is an explicit failure
arm, rather than a cache overwrite or an uncharged conditioning event. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.MaterializedLog
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment AspisRR.GhostTable AspisRR.LazyContext
variable {I A O R : Type} [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A]

theorem stopped_charged_log (pre : Program I A O) (t : Table I A)
    (reserve : View I A O → Finset I)
    (order : (r : View I A O) → List (reserve r))
    (k : View I A O → List A → Program I A R)
    (score : View I A O → View I A R → ℚ)
    (failure : View I A O → ℚ) :
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        mean (fun H => mean (fun labels : reserve r → A =>
          let v := eval (complete (finalTable t r.1) (splice (reserve r) H labels))
            (k r ((order r).map labels))
          score r (r.1 ++ (order r).map (fun i => (i.val,labels i)) ++ v.1,v.2)))
      else failure r) =
    lazyMean pre t (fun r =>
      if _hf : ∀ i ∈ reserve r, finalTable t r.1 i = none then
        lazyMean (readThen ((order r).map Subtype.val) (k r)) (finalTable t r.1)
          (fun v => score r (r.1 ++ v.1,v.2))
      else failure r) := by
  apply congrArg (lazyMean pre t)
  funext r
  split <;> rename_i hf
  · simpa only [List.append_assoc] using charged_lazy_completion (reserve r)
      (finalTable t r.1) hf (order r) (k r) (fun v => score r (r.1 ++ v.1,v.2))
  · rfl

omit [DecidableEq I] [Fintype I] [Fintype A] [Nonempty A] in
/-- Exact total log charge, retaining the prefix, every materialization
(including repeated/cached addresses), and every continuation read. -/
theorem joined_log_cost (before : List (I × A)) (order : List I)
    (k : List A → Program I A R) (H : I → A) :
    (before ++ (eval H (readThen order k)).1).length =
      before.length + order.length + (eval H (k (order.map H))).1.length := by
  simp only [List.length_append, readThen_cost, Nat.add_assoc]

#check @joined_log_cost
#print axioms joined_log_cost
#check @stopped_charged_log
#print axioms stopped_charged_log
end AspisRR.MaterializedLog
end
