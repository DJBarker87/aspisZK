import F2AverageBrowserCache

set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Average.Browser
open Classical F2Night F2Morning WitnessHardnessN1
open Aeneas.Std
open IdealKeyRecovery ExtractorCost F2CountExt
open F2WitnessIdeal (run_bind qs_bind)
open R0P (poseidonPermutation)
open AspisV8R15.ExactTowerBase (M31Exact)
attribute [local irreducible] R0P.poseidonPermutation

def transfer (a : Account) (input : Note) (pay fee : Nat) (m : Cache) (s : State) : Prepared :=
  let z := runBrowserNotes (generate a) input.value.val pay fee s
  let result := match z.result with
    | .error e => .error e
    | .ok [recipient,_,change] => .ok (Choice.mk input (some recipient) change)
    | .ok _ => .error .total
  ⟨result,z.state,m⟩

theorem keep (a : Account) (input : Note) (pay fee : Nat) (m : Cache) (s : State) :
    let z := transfer a input pay fee m s
    z.cache = m ∧ tape z.state = tape s ∧
      z.state.log.map Attempt.call = s.log.map Attempt.call ++
        (runBrowserNotes (generate a) input.value.val pay fee s).attempted := by
  simp only [transfer,runBrowserNotes]
  split
  · simp
  · exact ⟨trivial,plan_conserved a _ s⟩

theorem discarded (a : Account) (input : Note) (pay fee : Nat)
    (m : Cache) (s : State) (y : Choice) (h : (transfer a input pay fee m s).result = .ok y) :
    let z := transfer a input pay fee m s
    let value := input.value.val
    y.input = input ∧ z.state.log.map Attempt.call =
      s.log.map Attempt.call ++ browserNotesPlan value pay fee ∧
    ∃ recipient draft t u,
      y.recipient = some recipient ∧
      generate a ⟨.recipient,.suppliedOwner,pay⟩ s = (.ok recipient,t) ∧
      generate a (browserSelfNote .draftInput value) t = (.ok draft,u) ∧
      generate a (browserSelfNote .change (value-pay-fee)) u = (.ok y.change,z.state) ∧
      u.raw.length + 8 ≤ t.raw.length ∧
      z.state.raw.length + (if value-pay-fee = 0 then 32 else 24) ≤ s.raw.length := by
  intro z value
  have hk := (keep a input pay fee m s).2.2
  unfold transfer at h
  by_cases hv : value < pay + fee
  · rw [browserNotes_bad_total _ _ _ _ _ hv] at h
    contradiction
  have hlo : ¬ input.value.val < pay + fee := hv
  simp only [value,z,transfer,runBrowserNotes,ite_eq_right hlo,browserNotesPlan] at h hk ⊢
  cases hr : generate a ⟨.recipient,.suppliedOwner,pay⟩ s with
  | mk r t =>
    cases r with
    | error => simp [runCallerNotes,hr,Except.mapError] at h
    | ok recipient =>
      cases hd : generate a (browserSelfNote .draftInput input.value.val) t with
      | mk d u =>
        cases d with
        | error => simp [runCallerNotes,hr,hd,Except.map,Except.mapError] at h
        | ok draft =>
          cases hc : generate a (browserSelfNote .change (input.value.val-pay-fee)) u with
          | mk c w =>
            cases c with
            | error => simp [runCallerNotes,hr,hd,hc,Except.map,Except.mapError] at h
            | ok change =>
              simp only [runCallerNotes,hr,hd,hc,Except.map,Except.mapError] at h hk ⊢
              cases h
              refine ⟨rfl,hk,recipient,draft,t,u,rfl,rfl,hd,hc,?_,?_⟩
              · have hd' := (cost _ _ _ _ _ hd).2.2
                split at hd' <;> omega
              · have hr' : t.raw.length + 8 ≤ s.raw.length := (cost _ _ _ _ _ hr).2.2
                have hd' := (cost _ _ _ _ _ hd).2.2
                have hc' := (cost _ _ _ _ _ hc).2.2
                have hu : u.raw.length + 8 ≤ t.raw.length := by split at hd' <;> omega
                simp only [browserSelfNote] at hc'
                by_cases hzero : input.value.val-pay-fee = 0
                · simp only [hzero,ite_true] at hc' ⊢
                  omega
                · simp only [ite_eq_right hzero,reduceCtorEq,ite_false] at hc' ⊢
                  omega

#print axioms keep
#print axioms discarded
end AspisE2E.F2Average.Browser
