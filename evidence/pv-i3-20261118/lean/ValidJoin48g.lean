import ValidJoin48d
noncomputable section
namespace I3
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

theorem fold_take48 {α β : Type} [Inhabited α] (xs : List α)
    (step : β → α → β) (st : β) (k : Nat) (hk : k ≤ xs.length) :
    Nat.recOn k st (fun i acc => step acc xs[i]!) = (xs.take k).foldl step st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb : k < xs.length := by omega
    change step (Nat.recOn k st (fun i acc => step acc xs[i]!)) xs[k]! = _
    rw [ih (by omega), List.take_succ_eq_append_getElem hb, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, getElem!_pos xs k hb]

/-- A symbolic recurrence/list-fold identity; no concrete fold is reduced. -/
theorem emitted_fold_list48 (high low pattern : Nat → Polynomial QM31Exact)
    (append : U64) (variant : CopyVariant) :
    copyFoldPolynomial high low pattern append variant 136 =
      copyLinks.val.foldl (fun st e => copyStepPolynomial high low pattern e
        (copyLinkWeight e append variant) st) zeroCopyPolyState := by
  have hlen : copyLinks.val.length = 136 := by simpa using copyLinks.property
  unfold copyFoldPolynomial
  have he := fold_take48 copyLinks.val
    (fun st e => copyStepPolynomial high low pattern e (copyLinkWeight e append variant) st)
    zeroCopyPolyState 136 (by omega)
  simp only [Array.getElem!_Nat_eq] at *
  rw [he, List.take_of_length_le (by omega)]

#print axioms fold_take48
#print axioms emitted_fold_list48
end I3
