import CampEndpoints

/-! Endpoint budgets (realBudget, simBudget, proveBudget) from campaign syntax
`CBounded C q k n p` with up to `p` own-prover calls, each making at most `Pw`
oracle reads. Does not require `Inlined C`. -/
set_option autoImplicit false
namespace ManySpend.CampOwn
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound ManySpend.Camp
variable {Public Witness Request Publication Q A Ctx Secrets Store SimStore Seed Sample SimSample : Type}

def budget (Pw q k n p : Nat) : Budget :=
  ⟨q + p * Pw, k, n, (q + p * Pw) + k + n, rfl⟩

def limit (Pw : Nat) (m : Metric) (q k n p : Nat) : Nat :=
  match m with
  | .work => q + p * Pw
  | .submissions => k
  | .calls => n
  | .proves => p

/-- Syntactic campaign class with `q` requester reads, `k` submissions,
`n` honest calls, and `p` own-prover calls. -/
def Class (C : Campaign Public Witness Request Publication Q A Ctx) (q k n p : Nat) : Prop :=
  CBounded C q k n p

theorem used_append (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat)
    (l1 l2 : List (Entry Public Request Publication Q A Ctx)) :
    WorkMonitor.used rc ec (l1 ++ l2) = WorkMonitor.used rc ec l1 + WorkMonitor.used rc ec l2 := by
  induction l1 with
  | nil => simp [WorkMonitor.used]
  | cons e es ih =>
    cases e with
    | read o q a => simp [WorkMonitor.used, ih, Nat.add_assoc]
    | event ev => simp [WorkMonitor.used, ih, Nat.add_assoc]

theorem external_used [DecidableEq Q] (rc : Origin → Nat)
    (ec : Event Public Request Publication Ctx → Nat)
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (H : Q → A) {R : Type} (prog : Program Q A R) :
    ∀ st ss state,
      WorkMonitor.used rc ec (entries ((embed (external P o prog st ss)).runFrom H state).journal) =
        rc o * ManySpend.FiniteTree.queries (effective state.patches H) prog := by
  induction prog with
  | done r =>
    intro st ss state
    simp [external, embed, PTrace.runFrom, entries, WorkMonitor.used, ManySpend.FiniteTree.queries]
  | ask q next ih =>
    intro st ss state
    simp only [external, embed]
    rw [entries_read_run]
    change rc o + WorkMonitor.used rc ec
      (entries ((embed (external P o (next (effective state.patches H q))
        (P.observeRead q (effective state.patches H q) st)
        (P.simObserveRead q (effective state.patches H q) ss))).runFrom H
        {state with reads := (q, o) :: state.reads}).journal) =
      rc o * (1 + ManySpend.FiniteTree.queries (effective state.patches H)
        (next (effective state.patches H q)))
    rw [ih]
    rw [Nat.mul_add, Nat.mul_one]

variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem campaign_used [DecidableEq Q] (m : Metric) (Pw : Nat)
    (hOwn : ∀ c pub w seed H, ManySpend.FiniteTree.queries H (E.ownProve c pub w seed) ≤ Pw)
    (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ q k n p, Class C q k n p → ∀ x st ss i j o state,
      WorkMonitor.used (rc m) (ec m)
        (entries ((pscheduled RP E mode d C x st ss i j o).runFrom d.oracle state).journal) ≤
        limit Pw m q k n p := by
  induction C with
  | stop b =>
    intro q k n p _ x st ss i j o state
    exact Nat.zero_le _
  | ask addr next ih =>
    intro q k n p h x st ss i j o state
    obtain ⟨hq, hnext⟩ := h
    simp only [pscheduled]
    rw [entries_read_run]
    change rc m .requester + WorkMonitor.used (rc m) (ec m) _ ≤ limit Pw m q k n p
    have t := ih (effective state.patches d.oracle addr) (q - 1) k n p (hnext _) x
      (RP.base.observeRead addr (effective state.patches d.oracle addr) st)
      (RP.base.simObserveRead addr (effective state.patches d.oracle addr) ss) i j o
      {state with reads := (addr, .requester) :: state.reads}
    refine Nat.le_trans (Nat.add_le_add (Nat.le_refl (rc m .requester)) t) ?_
    cases m <;> simp [rc, unitCost, limit] <;> omega
  | call req del next ih =>
    intro q k n p h x st ss i j o state
    obtain ⟨hn, hnext⟩ := h
    simp only [pscheduled]
    rw [entries_bind_run, used_append, entries_mark_run]
    change WorkMonitor.used (rc m) (ec m) _ + (ec m (.replyReturned i _ del) + WorkMonitor.used (rc m) (ec m) _) ≤
      limit Pw m q k n p
    let r1 := (pcheckedCall RP (mode i) d i x req st ss).runFrom d.oracle state
    have hc := fuel_run (rc m) (ec m) d.oracle _ (unitCost m .calls)
      (checked_fuel RP m (mode i) d i x req st ss) state
    have t := ih (if del then some r1.result.1 else none) q k (n - 1) p (hnext _) x
      r1.result.2.1 r1.result.2.2 (i + 1) j o r1.final
    refine Nat.le_trans (Nat.add_le_add hc (Nat.add_le_add (Nat.le_refl _) t)) ?_
    cases m <;> simp [ec, unitCost, limit] <;> omega
  | prove pub w next ih =>
    intro q k n p h x st ss i j o state
    obtain ⟨hp, hnext⟩ := h
    simp only [pscheduled]
    rw [entries_bind_run, used_append, entries_mark_run, external_used]
    change rc m (.ownProver o) * ManySpend.FiniteTree.queries (effective state.patches d.oracle) _ +
      (ec m (.ownReply pub _) + WorkMonitor.used (rc m) (ec m) _) ≤ limit Pw m q k n p
    have hu : ManySpend.FiniteTree.queries (effective state.patches d.oracle)
        (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w)
          then E.ownProve x pub w (d.ownCoins o) else .done none) ≤ Pw := by
      split
      · exact hOwn _ _ _ _ _
      · exact Nat.zero_le _
    have hm := Nat.mul_le_mul_left (rc m (.ownProver o)) hu
    let r1 := (embed (external RP.base (.ownProver o)
      (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w)
        then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom d.oracle state
    have t := ih r1.result.1 q k n (p - 1) (hnext _) x r1.result.2.1 r1.result.2.2 i j (o + 1) r1.final
    refine Nat.le_trans (Nat.add_le_add hm (Nat.add_le_add (Nat.le_refl _) t)) ?_
    obtain ⟨p', rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    cases m <;> simp [rc, ec, unitCost, limit, Nat.succ_mul] <;> omega
  | submit code next ih =>
    intro q k n p h x st ss i j o state
    obtain ⟨hk, prep, hprep, hq, hnext⟩ := h
    simp only [pscheduled]
    rw [entries_bind_run, used_append, entries_bind_run, used_append, entries_mark_run,
      external_used, external_used]
    change rc m .requester * ManySpend.FiniteTree.queries (effective state.patches d.oracle) code +
      (rc m (.verifier j) * ManySpend.FiniteTree.queries _ (E.verify _) +
        (ec m (.submitted j _ _) + WorkMonitor.used (rc m) (ec m) _)) ≤ limit Pw m q k n p
    have hc := hq (effective state.patches d.oracle)
    have hcm := Nat.mul_le_mul_left (rc m .requester) hc
    let r1 := (embed (external RP.base .requester code st ss)).runFrom d.oracle state
    let r2 := (embed (external RP.base (.verifier j) (E.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final
    have t := ih r2.result.1 (q - prep) (k - 1) n p (hnext _) x r2.result.2.1 r2.result.2.2 i (j + 1) o r2.final
    refine Nat.le_trans (Nat.add_le_add hcm (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (Nat.le_refl _) t))) ?_
    cases m <;> simp [rc, ec, unitCost, limit] <;> omega
  | advance proposed next ih =>
    intro q k n p h x st ss i j o state
    simp only [pscheduled]
    rw [entries_mark_run]
    change ec m (.contextChanged _) + WorkMonitor.used (rc m) (ec m) _ ≤ limit Pw m q k n p
    have t := ih q k n p h (E.contextStep x proposed) st ss i j o state
    refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) t) ?_
    cases m <;> simp [ec, limit]

/-- Real budget, simulated budget, and own-prove count bound for every campaign
in `Class C q k n p`, under ANY law. -/
theorem endpoint_budgets [DecidableEq Q] (Pw : Nat)
    (hOwn : ∀ c pub w seed H, ManySpend.FiniteTree.queries H (E.ownProve c pub w seed) ≤ Pw)
    (ctx : Ctx) (law : Law (Draw Secrets Q A Seed))
    (C : Campaign Public Witness Request Publication Q A Ctx) (q k n p : Nat)
    (h : Class C q k n p) :
    CampaignBudget RP.base E ctx law (budget Pw q k n p) .real C ∧
    PCampaignBudget RP E ctx law (budget Pw q k n p) .simulated C ∧
    (∀ world d, (positions (entries (pexecution RP E world ctx C d).journal)
      (fun | .ownReply _ _ => true | _ => false)).length ≤ p) := by
  have each (world : World) (d : Draw Secrets Q A Seed) (m : Metric) :=
    campaign_used RP E m Pw hOwn (fun _ => world) d C q k n p h ctx
      RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  have all (world : World) (d : Draw Secrets Q A Seed) :
      Budgeted (budget Pw q k n p) (entries (pexecution RP E world ctx C d).journal) := by
    have ids := metric_counts (entries (pexecution RP E world ctx C d).journal)
    exact ⟨ids.1 ▸ each world d .work, ids.2.1 ▸ each world d .submissions,
      ids.2.2.1 ▸ each world d .calls⟩
  refine ⟨(pcampaignBudget_real_iff RP E ctx law _ C).mp (fun d _ => all .real d),
    (fun d _ => all .simulated d), ?_⟩
  intro world d
  exact (metric_counts _).2.2.2 ▸ each world d .proves

end ManySpend.CampOwn
#print axioms ManySpend.CampOwn.used_append
#print axioms ManySpend.CampOwn.external_used
#print axioms ManySpend.CampOwn.campaign_used
#print axioms ManySpend.CampOwn.endpoint_budgets
