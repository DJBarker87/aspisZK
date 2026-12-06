import RplProvider
import AspisRRRealCoupling
import AspisRRRealSwap

/-! Withheld-call hidden-read event definitions (`Withheld`, `NotDelivered`,
`HiddenReadWithheldAt`, `HiddenReadWithheld`), split out of `RplHiddenWTarget`
so `RplHiddenWCleanRun`/`Lockstep`/`Prefix` do not pull in `SimFreshBound` or
`RplAttemptCarrier`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical HonestCall HonestCall.Rev2

section Events
variable {Public Request Publication Q A Ctx : Type}

/-- Call ordinal `k` was withheld (`deliver = false`) in journal `J`. -/
def Withheld (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) : Prop :=
  ∃ rep, Entry.event (.replyReturned k rep false) ∈ entries J

/-- Alternative formulation: call ordinal `k` never had a delivered `some pub` reply in `J`. -/
def NotDelivered (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) (k : Nat) : Prop :=
  ∀ pub, Entry.event (.replyReturned k (some pub) true) ∉ entries J

/-- A patch point owned by withheld call `k` is read (by any origin) in journal `J`. -/
def HiddenReadWithheldAt (k : Nat)
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q, Aux.patchedRead o q k ∈ auxOf J ∧ Withheld J k

/-- DO (1): Some patch point of a withheld call (`deliver = false`) is read (any origin) in `J`. -/
def HiddenReadWithheld
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) : Prop :=
  ∃ o q k, Aux.patchedRead o q k ∈ auxOf J ∧ Withheld J k

theorem hiddenReadWithheld_iff_exists
    (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    HiddenReadWithheld J ↔ ∃ k, HiddenReadWithheldAt k J := by
  constructor
  · rintro ⟨o, q, k, hp, hw⟩; exact ⟨k, o, q, hp, hw⟩
  · rintro ⟨k, o, q, hp, hw⟩; exact ⟨o, q, k, hp, hw⟩

theorem entries_map_inr (xs : List (Aux Q A)) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (xs.map Sum.inr) = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

end Events
end ManySpend.RplHiddenW
end
