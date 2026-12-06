import ProgrammedCampaignSplice
import ProgrammedCoalesceTransport

set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2 HonestCall.RevPublic ManySpend.TraceFold
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- The all-real prefix journal is literally a prefix of the endpoint entries
for any schedule real below the cut. No reach or query budget premise. -/
theorem prefix_entries_in_endpoint (mode : Nat → World) (k : Nat)
    (before : ∀ i, i < k → mode i = .real) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    ∀ e ∈ entries ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).journal,
    e ∈ entries (pscheduledExecution RP E mode c C d).journal := by
  intro e he
  rw [execution_splice]
  rw [seek_congr RP E mode (fun _ => .real) k d before C c RP.base.initial RP.base.simInitial
    0 0 0 (Nat.zero_le _)]
  dsimp only [prepend]
  rw [entries_append]
  exact List.mem_append_left _ he

/-- Coalescing diagnostics preserves those same reached request entries. -/
theorem prefix_entries_in_canonical [DecidableEq A] (mode : Nat → World) (k : Nat)
    (before : ∀ i, i < k → mode i = .real) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    ∀ e ∈ entries ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).journal,
    e ∈ entries (canonicalExecution RP E mode c C d).journal := by
  rw [canonical_entries]
  exact prefix_entries_in_endpoint RP E mode k before d C c

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.prefix_entries_in_endpoint
#print axioms ManySpend.CampaignSplice.prefix_entries_in_canonical
