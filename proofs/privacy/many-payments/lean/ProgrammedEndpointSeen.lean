import ProgrammedSeen
import ProgrammedSuffixInclusion
set_option autoImplicit false
namespace ManySpend.CallSeen
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold ManySpend.CampaignSplice
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q] [DecidableEq A]

 theorem prepend_observation (j : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (z : PRun Public Request Publication Q A Ctx (Bool × Store × SimStore)) :
    pobservation (prepend j z) = ((pobservation z).1,visible (entries j) ++ (pobservation z).2) := by
  simp only [pobservation,prepend,entries_append,visible_append]

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Full endpoint observation, retaining prefix queries, request, withholding,
public failure and the complete simulated continuation. No no-bad premise. -/
theorem endpoint_visible (mode : Nat → World) (k : Nat)
    (before : ∀ i, i < k → mode i = .real)
    (after : ∀ i, k < i → mode i = .simulated) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c c' : Ctx)
    (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected c' r deliver next st ss k j o) :
    let front := (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty
    let call := (pcheckedCall RP (mode k) d k c' r st ss).runFrom d.oracle front.final
    let tail := (pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some call.result.1 else none)) c' call.result.2.1 call.result.2.2
      (k+1) j o).runFrom d.oracle call.final
    pobservation (canonicalExecution RP E mode c C d) =
      (tail.result.1,visible (entries front.journal) ++ [.called r] ++
        (if deliver then [.reply call.result.1] else []) ++ visible (entries tail.journal)) := by
  rw [canonical_observation,execution_splice RP E mode k d C c,
    seek_congr RP E mode (fun _ => .real) k d before C c RP.base.initial RP.base.simInitial 0 0 0 (Nat.zero_le _)]
  dsimp only
  rw [prepend_observation,reached]
  change ((pobservation ((pscheduled RP E mode d (.call r deliver next) c' st ss k j o).runFrom d.oracle _)).1,
    visible (entries _) ++ (pobservation ((pscheduled RP E mode d (.call r deliver next) c' st ss k j o).runFrom d.oracle _)).2) = _
  rw [call_visible RP E mode d r deliver next c' st ss k j o d.oracle _]
  rw [scheduled_tail_congr RP E mode (fun _ => .simulated) d _ _ _ _ (k+1) j o
    (by intro a ha; exact after a (by omega))]
  simp only [List.append_assoc]
end ManySpend.CallSeen
#print axioms ManySpend.CallSeen.endpoint_visible
