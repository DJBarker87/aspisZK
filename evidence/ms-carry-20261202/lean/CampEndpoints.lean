import CampCampaignBudget

set_option autoImplicit false
namespace ManySpend.Camp
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound
variable {Public Witness Request Publication Q A Ctx Secrets Store SimStore Seed Sample SimSample : Type}

def budget (q k n : Nat) : Budget := ⟨q, k, n, q+k+n, rfl⟩

theorem metric_counts (log : List (Entry Public Request Publication Q A Ctx)) :
    WorkMonitor.used (rc .work) (ec .work) log =
      readsFrom log (fun | .requester | .ownProver _ => true | _ => false) ∧
    WorkMonitor.used (rc .submissions) (ec .submissions) log =
      (positions log (fun | .submitted _ _ _ => true | _ => false)).length ∧
    WorkMonitor.used (rc .calls) (ec .calls) log =
      (positions log (fun | .request _ _ _ => true | _ => false)).length ∧
    WorkMonitor.used (rc .proves) (ec .proves) log =
      (positions log (fun | .ownReply _ _ => true | _ => false)).length := by
  simp only [← WorkMonitor.count_positions]
  induction log with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons e log ih =>
    cases e with
    | read origin addr answer =>
      cases origin <;> simp_all [WorkMonitor.used, WorkMonitor.eventCount, readsFrom, rc, ec, unitCost, Nat.add_comm]
    | event ev =>
      cases ev <;> simp_all [WorkMonitor.used, WorkMonitor.eventCount, readsFrom, rc, ec, unitCost, Nat.add_comm]

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable [DecidableEq Q]

/-- Both endpoint budgets and the own-reply bound, under ANY law. No support,
probabilistic, simulator-coherence or acceptance assumption is needed. -/
theorem endpoint_budgets (ctx : Ctx) (law : Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (q k n : Nat)
    (h : Class C q k n) :
    CampaignBudget RP.base E ctx law (budget q k n) .real C ∧
    PCampaignBudget RP E ctx law (budget q k n) .simulated C ∧
    (∀ world d, (positions (entries (pexecution RP E world ctx C d).journal)
      (fun | .ownReply _ _ => true | _ => false)).length ≤ 0) := by
  have each (world : World) (d : Draw Secrets Q A Seed) (m : Metric) :=
    fuel_run (rc m) (ec m) d.oracle _ (limit m q k n)
      (campaign_fuel RP E m (fun _ => world) d C q k n h ctx
        RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty
  have all (world : World) (d : Draw Secrets Q A Seed) :
      Budgeted (budget q k n) (entries (pexecution RP E world ctx C d).journal) := by
    have ids := metric_counts (entries (pexecution RP E world ctx C d).journal)
    exact ⟨ids.1 ▸ each world d .work, ids.2.1 ▸ each world d .submissions,
      ids.2.2.1 ▸ each world d .calls⟩
  refine ⟨(pcampaignBudget_real_iff RP E ctx law _ C).mp (fun d _ => all .real d),
    (fun d _ => all .simulated d), ?_⟩
  intro world d
  exact (metric_counts _).2.2.2 ▸ each world d .proves

/-- An actual call followed by a submission chosen from the delivered reply;
the verifier's verdict controls the output bit. This is not a stop campaign. -/
def callSubmit (r : Request) (fallback : Publication) :
    Campaign Public Witness Request Publication Q A Ctx :=
  .call r true (fun reply =>
    .submit (.done ((reply.bind id).getD fallback)) (fun verdict => .stop verdict))

theorem callSubmit_class (r : Request) (fallback : Publication) :
    Class (callSubmit (Public := Public) (Witness := Witness) (Q := Q) (A := A) (Ctx := Ctx)
      r fallback) 0 1 1 := by
  constructor
  · intro reply
    exact ⟨⟨_, rfl⟩, fun _ => trivial⟩
  · refine ⟨le_rfl, fun reply => ?_⟩
    exact ⟨le_rfl, 0, le_rfl, fun _ => le_rfl, fun _ => trivial⟩

end ManySpend.Camp
#print axioms ManySpend.Camp.metric_counts
#print axioms ManySpend.Camp.endpoint_budgets
#print axioms ManySpend.Camp.callSubmit_class
