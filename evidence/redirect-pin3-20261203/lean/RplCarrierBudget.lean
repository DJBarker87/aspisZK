import CampaignBound

/-! Structural campaign-class bounds for `ManySpend.RplCarrier`:
1. `FuelBounded` / `ProgFuelBounded`: local all-path fuel-bounded campaign
   predicates with the same recursion as the soundness lane's structural class
   (zero own-proving, bounded requester reads, submissions, and honest calls),
   proved to imply `ManySpend.CampaignBound.CBounded C q k n 0`.
2. `CBounded C q k n 0` directly discharges `CampaignBudget` (`.real`),
   `PCampaignBudget` (`.simulated`), and zero own-prover replies (`Np = 0`)
   for EVERY provider, environment, law, and draw.
3. Exact equality `ManySpend.FiniteTree.queries H p = (progRun H p).2.length`
   connecting the privacy lane's `verifyReads` premise to the soundness lane's
   verifier read count (`1111`). -/

set_option autoImplicit false
noncomputable section
open Classical

namespace ManySpend.RplCarrier
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound ManySpend.FiniteTree ManySpend.WorkMonitor

/-! ## 1. Local all-path fuel-bounded predicates and implication to `CBounded` -/

section FuelClass

/-- Local all-path read fuel bound on a standalone oracle program
(same recursion as the soundness lane's program read bound). -/
def ProgFuelBounded {Q A R : Type} : Nat → Program Q A R → Prop
  | _, .done _ => True
  | 0, .ask _ _ => False
  | q + 1, .ask _ next => ∀ a, ProgFuelBounded q (next a)

theorem progFuelBounded_queries {Q A R : Type} [DecidableEq Q] (H : Q → A) :
    ∀ (q : Nat) (p : Program Q A R), ProgFuelBounded q p → queries H p ≤ q
  | _, .done _, _ => Nat.zero_le _
  | 0, .ask _ _, h => False.elim h
  | q + 1, .ask q0 next, h => by
    simp only [queries]
    have ih := progFuelBounded_queries H q (next (H q0)) (h (H q0))
    omega

/-- Local all-path fuel bound on campaigns with zero own-proving
(same recursion as the soundness lane's campaign class predicate). -/
def FuelBounded {Public Witness Request Publication Q A Ctx : Type} :
    Nat → Nat → Nat → Campaign Public Witness Request Publication Q A Ctx → Prop
  | _, _, _, .stop _ => True
  | 0, _, _, .ask _ _ => False
  | q + 1, k, n, .ask _ next => ∀ a, FuelBounded q k n (next a)
  | _, _, 0, .call _ _ _ => False
  | q, k, n + 1, .call _ _ next => ∀ y, FuelBounded q k n (next y)
  | _, _, _, .prove _ _ _ => False
  | _, 0, _, .submit _ _ => False
  | q, k + 1, n, .submit code next =>
      ∃ q1 q2, q1 + q2 ≤ q ∧ ProgFuelBounded q1 code ∧ ∀ v, FuelBounded q2 k n (next v)
  | q, k, n, .advance _ next => FuelBounded q k n next

theorem fuelBounded_implies_cbounded
    {Public Witness Request Publication Q A Ctx : Type} [DecidableEq Q]
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (q k n : Nat), FuelBounded q k n C → CBounded C q k n 0 := by
  induction C with
  | stop _ =>
    intro q k n _
    trivial
  | ask q0 next ih =>
    intro q k n h
    cases q with
    | zero => exact False.elim h
    | succ q =>
      simp only [CBounded]
      exact ⟨Nat.succ_pos q, fun a => ih a q k n (h a)⟩
  | call req del next ih =>
    intro q k n h
    cases n with
    | zero => exact False.elim h
    | succ n =>
      simp only [CBounded]
      exact ⟨Nat.succ_pos n, fun y => ih y q k n (h y)⟩
  | prove _ _ _ =>
    intro q k n h
    exact False.elim h
  | submit code next ih =>
    intro q k n h
    cases k with
    | zero => exact False.elim h
    | succ k =>
      obtain ⟨q1, q2, hq, hprog, hnext⟩ := h
      simp only [CBounded]
      refine ⟨Nat.succ_pos k, q1, by omega, fun H => progFuelBounded_queries H q1 code hprog, ?_⟩
      intro v
      exact cbounded_mono (next v) q2 k n 0 (q - q1) k n 0
        (ih v q2 k n (hnext v)) (by omega) (Nat.le_refl k) (Nat.le_refl n) (Nat.le_refl 0)
  | advance _ next ih =>
    intro q k n h
    exact ih q k n h

end FuelClass

/-! ## 2. Exact counting for `CBounded C q k n 0` -/

section Counts
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

def fObs : Entry Public Request Publication Q A Ctx → Nat
  | .read o _ _ => if observerRead o then 1 else 0
  | .event _ => 0

theorem cnt_fObs_eq_readsFrom (log : List (Entry Public Request Publication Q A Ctx)) :
    cnt fObs log = readsFrom log observerRead := by
  induction log with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | read o q a =>
      cases o <;> simp [cnt_cons, fObs, readsFrom, observerRead, ih] <;> omega
    | event e =>
      simpa [cnt_cons, fObs, readsFrom] using ih

theorem cnt_external_run [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (f : Entry Public Request Publication Q A Ctx → Nat) (c : Nat)
    (hf : ∀ q a, f (.read o q a) = c)
    (H' : Q → A) {R : Type} (prog : Program Q A R) :
    ∀ st ss, cnt f ((external P o prog st ss).run H').2 = c * queries H' prog := by
  induction prog with
  | done r =>
    intro st ss
    simp [external, Trace.run, cnt, queries]
  | ask q next ih =>
    intro st ss
    simp only [external, Trace.run, cnt_cons, hf, queries, ih, Nat.mul_add, Nat.mul_one]

theorem cnt_embed_external [DecidableEq Q]
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (f : Entry Public Request Publication Q A Ctx → Nat) (c : Nat)
    (hf : ∀ q a, f (.read o q a) = c)
    (H : Q → A) {R : Type} (prog : Program Q A R) (st : Store) (ss : SimStore)
    (s : OracleState Q A) :
    cnt f (entries ((embed (external P o prog st ss)).runFrom H s).journal) =
      c * queries (effective s.patches H) prog := by
  rw [embed_effective_run, cnt_external_run P o f c hf]

theorem cnt_lift_run (o : Origin) (f : Entry Public Request Publication Q A Ctx → Nat)
    (hf : ∀ q a, f (.read o q a) = 0)
    (H' : Q → A) {R : Type} (prog : Program Q A R) :
    cnt f ((lift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o prog).run H').2 = 0 := by
  induction prog with
  | done r => rfl
  | ask q next ih =>
    simp only [lift, Trace.run, cnt_cons, hf, Nat.zero_add]
    exact ih (H' q)

theorem cnt_plift [DecidableEq Q] (o : Origin) (f : Entry Public Request Publication Q A Ctx → Nat)
    (hf : ∀ q a, f (.read o q a) = 0)
    (H : Q → A) {R : Type} (prog : Program Q A R) (s : OracleState Q A) :
    cnt f (entries ((plift (Public := Public) (Request := Request) (Publication := Publication)
      (Ctx := Ctx) o prog).runFrom H s).journal) = 0 := by
  rw [plift, embed_effective_run]
  exact cnt_lift_run o f hf (effective s.patches H) prog

private theorem cnt_trace_bind {R S : Type}
    (f : Entry Public Request Publication Q A Ctx → Nat)
    (T : Trace Public Request Publication Q A Ctx R)
    (K : R → Trace Public Request Publication Q A Ctx S) (H' : Q → A) :
    cnt f ((T.bind K).run H').2 =
      cnt f (T.run H').2 + cnt f ((K (T.run H').1).run H').2 := by
  induction T with
  | done r =>
    simp [Trace.bind, Trace.run, cnt]
  | read o q next ih =>
    simp only [Trace.bind, Trace.run, cnt_cons, ih (H' q), Nat.add_assoc]
  | mark e next ih =>
    simp only [Trace.bind, Trace.run, cnt_cons, ih, Nat.add_assoc]

private theorem cnt_checkedCall_real_aux [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H' : Q → A) :
    let L := ((checkedCall RP.base .real d i x r st ss).run H').2
    cnt fObs L = 0 ∧ cnt fSub L = 0 ∧ cnt fCall L = 1 ∧ cnt fProve L = 0 := by
  unfold checkedCall
  dsimp only
  split
  · unfold phaseCall
    simp only [Trace.run, cnt_trace_bind, cnt_cons, fObs, fSub, fCall, fProve,
      eSub, eCall, eProve,
      cnt_lift_run (.sampler i) fObs (fun _ _ => rfl),
      cnt_lift_run (.code i) fObs (fun _ _ => rfl),
      cnt_lift_run (.sampler i) fSub (fun _ _ => rfl),
      cnt_lift_run (.code i) fSub (fun _ _ => rfl),
      cnt_lift_run (.sampler i) fCall (fun _ _ => rfl),
      cnt_lift_run (.code i) fCall (fun _ _ => rfl),
      cnt_lift_run (.sampler i) fProve (fun _ _ => rfl),
      cnt_lift_run (.code i) fProve (fun _ _ => rfl), cnt_nil,
      Nat.zero_add, Nat.add_zero, and_self]
  · simp [Trace.run, cnt_cons, fObs, fSub, fCall, fProve, eSub, eCall, eProve, cnt_nil]

private theorem cnt_simPhaseCall_aux [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (x : Ctx) (r : Request) (pub : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) :
    let L := entries ((simPhaseCall RP i x r pub ss sc cc).runFrom H s).journal
    cnt fObs L = 0 ∧ cnt fSub L = 0 ∧ cnt fCall L = 0 ∧ cnt fProve L = 0 := by
  unfold simPhaseCall
  simp only [entries_bind_run, PTrace.runFrom, entries_inl, entries_append,
    entries_map_inr, entries_nil, List.append_nil, cnt_append, cnt_cons, cnt_nil,
    fObs, fSub, fCall, fProve, eSub, eCall, eProve,
    cnt_plift (.simulator i .sampler) fObs (fun _ _ => rfl),
    cnt_plift (.simulator i .code) fObs (fun _ _ => rfl),
    cnt_plift (.simulator i .sampler) fSub (fun _ _ => rfl),
    cnt_plift (.simulator i .code) fSub (fun _ _ => rfl),
    cnt_plift (.simulator i .sampler) fCall (fun _ _ => rfl),
    cnt_plift (.simulator i .code) fCall (fun _ _ => rfl),
    cnt_plift (.simulator i .sampler) fProve (fun _ _ => rfl),
    cnt_plift (.simulator i .code) fProve (fun _ _ => rfl),
    Nat.zero_add, Nat.add_zero, and_self]

theorem cnt_pcheckedCall [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    let L := entries ((pcheckedCall RP world d i x r st ss).runFrom H s).journal
    cnt fObs L = 0 ∧ cnt fSub L = 0 ∧ cnt fCall L = 1 ∧ cnt fProve L = 0 := by
  cases world with
  | real =>
    simp only [pcheckedCall]
    rw [embed_effective_run]
    exact cnt_checkedCall_real_aux RP d i x r st ss (effective s.patches H)
  | simulated =>
    unfold pcheckedCall
    dsimp only
    split
    · have hsp := cnt_simPhaseCall_aux RP i x r (RP.base.publicOf d.family x r) ss
        (d.simSamplerCoins i) (d.simCodeCoins i) H s
      dsimp only at hsp
      simp only [entries_bind_run, PTrace.runFrom, entries_inl, entries_nil,
        cnt_append, cnt_cons, cnt_nil, fObs, fSub, fCall, fProve, eSub, eCall, eProve]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · simp [PTrace.runFrom, entries_inl, entries_nil, cnt_cons, cnt_nil,
        fObs, fSub, fCall, fProve, eSub, eCall, eProve]

/-- Under `CBounded C q k n 0`, EVERY scheduled execution (any mode schedule,
draw, oracle, and initial state) satisfies the exact budget counts and emits
zero own-prover replies. -/
theorem cbounded_zero_prove_counts [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (mode : Nat → World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (q k n : Nat), CBounded C q k n 0 → ∀ x st ss i j o (state : OracleState Q A),
      let L := entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal
      cnt fObs L ≤ q ∧ cnt fSub L ≤ k ∧ cnt fCall L ≤ n ∧ cnt fProve L = 0 := by
  induction C with
  | stop _ =>
    intro q k n _ x st ss i j o state
    simp [pscheduled, PTrace.runFrom, entries_nil, cnt_nil]
  | ask q0 next ih =>
    intro q k n hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled, entries_read_run, cnt_cons, fObs, fSub, fCall, fProve, observerRead, ↓reduceIte]
    have hcont := ih (effective state.patches H q0) (q - 1) k n (hB.2 _) x
      (RP.base.observeRead q0 (effective state.patches H q0) st)
      (RP.base.simObserveRead q0 (effective state.patches H q0) ss) i j o
      { state with reads := (q0, .requester) :: state.reads }
    dsimp only at hcont
    exact ⟨by omega, by omega, by omega, by omega⟩
  | call req del next ih =>
    intro q k n hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled, entries_bind_run, entries_mark_run, cnt_append, cnt_cons,
      fObs, fSub, fCall, fProve, eSub, eCall, eProve]
    have hpc := cnt_pcheckedCall RP (mode i) d i x req st ss H state
    dsimp only at hpc
    set pc := (pcheckedCall RP (mode i) d i x req st ss).runFrom H state
    have hcont := ih (if del then some pc.result.1 else none) q k (n - 1) (hB.2 _) x
      pc.result.2.1 pc.result.2.2 (i + 1) j o pc.final
    dsimp only at hcont
    exact ⟨by omega, by omega, by omega, by omega⟩
  | prove _ _ _ =>
    intro q k n hB
    simp only [CBounded] at hB
    omega
  | submit code next ih =>
    intro q k n hB x st ss i j o state
    simp only [CBounded] at hB
    obtain ⟨hk, q1, hq1, hqcode, hnext⟩ := hB
    simp only [pscheduled, entries_bind_run, entries_mark_run, cnt_append, cnt_cons,
      fObs, fSub, fCall, fProve, eSub, eCall, eProve]
    have hcodeObs := cnt_embed_external RP.base .requester fObs 1 (fun _ _ => rfl) H code st ss state
    have hcodeSub := cnt_embed_external RP.base .requester fSub 0 (fun _ _ => rfl) H code st ss state
    have hcodeCall := cnt_embed_external RP.base .requester fCall 0 (fun _ _ => rfl) H code st ss state
    have hcodeProve := cnt_embed_external RP.base .requester fProve 0 (fun _ _ => rfl) H code st ss state
    set rc := (embed (external RP.base .requester code st ss)).runFrom H state
    have hverObs := cnt_embed_external RP.base (.verifier j) fObs 0 (fun _ _ => rfl) H
      (E.verify rc.result.1) rc.result.2.1 rc.result.2.2 rc.final
    have hverSub := cnt_embed_external RP.base (.verifier j) fSub 0 (fun _ _ => rfl) H
      (E.verify rc.result.1) rc.result.2.1 rc.result.2.2 rc.final
    have hverCall := cnt_embed_external RP.base (.verifier j) fCall 0 (fun _ _ => rfl) H
      (E.verify rc.result.1) rc.result.2.1 rc.result.2.2 rc.final
    have hverProve := cnt_embed_external RP.base (.verifier j) fProve 0 (fun _ _ => rfl) H
      (E.verify rc.result.1) rc.result.2.1 rc.result.2.2 rc.final
    set rv := (embed (external RP.base (.verifier j) (E.verify rc.result.1)
      rc.result.2.1 rc.result.2.2)).runFrom H rc.final
    have hcont := ih rv.result.1 (q - q1) (k - 1) n (hnext rv.result.1) x
      rv.result.2.1 rv.result.2.2 i (j + 1) o rv.final
    dsimp only at hcont
    have hq := hqcode (effective state.patches H)
    exact ⟨by omega, by omega, by omega, by omega⟩
  | advance y next ih =>
    intro q k n hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled, entries_mark_run, cnt_cons, fObs, fSub, fCall, fProve, eSub, eCall, eProve]
    have hcont := ih q k n hB (E.contextStep x y) st ss i j o state
    dsimp only at hcont
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem cbounded_budgeted_pexecution [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (world : World) (c : Ctx) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hB : CBounded C b.work b.submissions b.calls 0)
    (d : Draw Secrets Q A Seed) :
    Budgeted b (entries (pexecution RP E world c C d).journal) ∧
    cnt fProve (entries (pexecution RP E world c C d).journal) = 0 := by
  have h := cbounded_zero_prove_counts RP E (fun _ => world) d d.oracle C
    b.work b.submissions b.calls hB c RP.base.initial RP.base.simInitial 0 0 0 OracleState.empty
  dsimp only at h
  refine ⟨⟨?_, ?_, ?_⟩, h.2.2.2⟩
  · change readsFrom (entries (pexecution RP E world c C d).journal) observerRead ≤ b.work
    rw [← cnt_fObs_eq_readsFrom]
    exact h.1
  · have hsub := cnt_event fSub eSub (fun | .submitted _ _ _ => true | _ => false)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun e => by cases e <;> rfl)
      (entries (pexecution RP E world c C d).journal)
    change (positions (entries (pexecution RP E world c C d).journal)
      (fun | .submitted _ _ _ => true | _ => false)).length ≤ b.submissions
    rw [← hsub]
    exact h.2.1
  · have hcall := cnt_event fCall eCall (fun | .request _ _ _ => true | _ => false)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun e => by cases e <;> rfl)
      (entries (pexecution RP E world c C d).journal)
    change (positions (entries (pexecution RP E world c C d).journal)
      (fun | .request _ _ _ => true | _ => false)).length ≤ b.calls
    rw [← hcall]
    exact h.2.2.1

theorem cbounded_realBudget [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (law : Law (Draw Secrets Q A Seed)) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hB : CBounded C b.work b.submissions b.calls 0) :
    CampaignBudget RP.base E c law b .real C := by
  intro d _
  rw [← (pexecution_real RP E c C d).2.1]
  exact (cbounded_budgeted_pexecution RP E .real c b C hB d).1

theorem cbounded_simBudget [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (law : Law (Draw Secrets Q A Seed)) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hB : CBounded C b.work b.submissions b.calls 0) :
    PCampaignBudget RP E c law b .simulated C := by
  intro d _
  exact (cbounded_budgeted_pexecution RP E .simulated c b C hB d).1

theorem cbounded_proveCount_zero [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hB : CBounded C b.work b.submissions b.calls 0)
    (world : World) (d : Draw Secrets Q A Seed) :
    cnt fProve (entries (pexecution RP E world c C d).journal) = 0 :=
  (cbounded_budgeted_pexecution RP E world c b C hB d).2

theorem fuelBounded_realBudget [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (law : Law (Draw Secrets Q A Seed)) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hF : FuelBounded b.work b.submissions b.calls C) :
    CampaignBudget RP.base E c law b .real C :=
  cbounded_realBudget RP E c law b C (fuelBounded_implies_cbounded C b.work b.submissions b.calls hF)

theorem fuelBounded_simBudget [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (law : Law (Draw Secrets Q A Seed)) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hF : FuelBounded b.work b.submissions b.calls C) :
    PCampaignBudget RP E c law b .simulated C :=
  cbounded_simBudget RP E c law b C (fuelBounded_implies_cbounded C b.work b.submissions b.calls hF)

theorem fuelBounded_proveCount_zero [DecidableEq Q]
    (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed)
    (c : Ctx) (b : Budget)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (hF : FuelBounded b.work b.submissions b.calls C)
    (world : World) (d : Draw Secrets Q A Seed) :
    cnt fProve (entries (pexecution RP E world c C d).journal) = 0 :=
  cbounded_proveCount_zero RP E c b C (fuelBounded_implies_cbounded C b.work b.submissions b.calls hF) world d

end Counts

end ManySpend.RplCarrier
end

#print axioms ManySpend.RplCarrier.progFuelBounded_queries
#print axioms ManySpend.RplCarrier.fuelBounded_implies_cbounded
#print axioms ManySpend.RplCarrier.cbounded_zero_prove_counts
#print axioms ManySpend.RplCarrier.cbounded_realBudget
#print axioms ManySpend.RplCarrier.cbounded_simBudget
#print axioms ManySpend.RplCarrier.cbounded_proveCount_zero
#print axioms ManySpend.RplCarrier.fuelBounded_realBudget
#print axioms ManySpend.RplCarrier.fuelBounded_simBudget
#print axioms ManySpend.RplCarrier.fuelBounded_proveCount_zero
