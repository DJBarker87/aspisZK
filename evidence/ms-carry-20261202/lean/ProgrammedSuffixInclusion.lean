import ProgrammedPrefixInclusion
import ProgrammedTrivialCut
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q] [DecidableEq A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- The actual post-selected simulated suffix supplies its request entries to
the unchanged canonical endpoint event. No arbitrary log inclusion remains. -/
theorem suffix_entries_in_canonical (mode : Nat → World) (k : Nat)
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
    ∀ e ∈ entries ((pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some call.result.1 else none)) c' call.result.2.1 call.result.2.2
        (k+1) j o).runFrom d.oracle call.final).journal,
      e ∈ entries (canonicalExecution RP E mode c C d).journal := by
  dsimp only
  intro e he
  rw [canonical_entries,execution_splice RP E mode k d C c,
    seek_congr RP E mode (fun _ => .real) k d before C c RP.base.initial RP.base.simInitial 0 0 0 (Nat.zero_le _)]
  dsimp only [prepend]
  rw [entries_append]
  apply List.mem_append_right
  rw [reached]
  simp only [resume,runFrom_bind,PTrace.runFrom,entries_append,entries_inl]
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  rw [scheduled_tail_congr RP E mode (fun _ => .simulated) d _ _ _ _ (k+1) j o
    (by intro a ha; exact after a (by omega))]
  exact he
end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.suffix_entries_in_canonical
