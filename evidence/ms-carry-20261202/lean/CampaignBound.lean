import ProgrammedCutObserver
import ProgramFoldBudget
import ProgrammedObservableBudget

/-! Item D, generic part. A campaign-level work bound and monitor.

`CBounded C r s c p`: on EVERY answer path of the campaign tree (any oracle,
any mode schedule, any coins), at most r requester reads (asks and
submission-code reads), s submissions, c honest calls and p own proofs.
It is a syntactic property of the campaign; it is used under arbitrary
hybrid schedules and arbitrary oracle tables.

`inline` turns every submission's preparation program into requester asks
(trace-identical: `pscheduled_inline`). `monitorC` stops (with result false)
when a counter would be exceeded. It is CBounded for every inlined campaign
(`monitor_bounded`) and leaves every run whose own counts fit unchanged
(`monitor_exact`), in particular every Budgeted endpoint run.

Read bounds: with a verifier envelope V (reads per submission), an own-prover
envelope Pw (reads per own proof) and a provider envelope N (reads per honest
call, both worlds), every run of a CBounded campaign reads at most
r + s*V + p*Pw + c*N, the all-real seek prefix too, and every continuation
after the cut is again CBounded. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.CampaignBound
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.CampaignSplice ManySpend.FiniteTree

variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}

/-! ## Syntactic bound, inlining and the monitor -/

def CBounded : Campaign Public Witness Request Publication Q A Ctx → Nat → Nat → Nat → Nat → Prop
  | .stop _, _, _, _, _ => True
  | .ask _ next, r, s, c, p => 1 ≤ r ∧ ∀ a, CBounded (next a) (r-1) s c p
  | .call _ _ next, r, s, c, p => 1 ≤ c ∧ ∀ x, CBounded (next x) r s (c-1) p
  | .prove _ _ next, r, s, c, p => 1 ≤ p ∧ ∀ y, CBounded (next y) r s c (p-1)
  | .submit code next, r, s, c, p => 1 ≤ s ∧ ∃ k, k ≤ r ∧ (∀ H : Q → A, queries H code ≤ k) ∧
      ∀ v, CBounded (next v) (r-k) (s-1) c p
  | .advance _ next, r, s, c, p => CBounded next r s c p

theorem cbounded_mono (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ (r s c p r' s' c' p' : Nat), CBounded C r s c p → r ≤ r' → s ≤ s' → c ≤ c' → p ≤ p' →
      CBounded C r' s' c' p' := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro r s c p r' s' c' p' h hr hs hc hp
    simp only [CBounded] at h ⊢
    exact ⟨by omega, fun a => ih a _ _ _ _ _ _ _ _ (h.2 a) (by omega) hs hc hp⟩
  | call req del next ih =>
    intro r s c p r' s' c' p' h hr hs hc hp
    simp only [CBounded] at h ⊢
    exact ⟨by omega, fun x => ih x _ _ _ _ _ _ _ _ (h.2 x) hr hs (by omega) hp⟩
  | prove x w next ih =>
    intro r s c p r' s' c' p' h hr hs hc hp
    simp only [CBounded] at h ⊢
    exact ⟨by omega, fun y => ih y _ _ _ _ _ _ _ _ (h.2 y) hr hs hc (by omega)⟩
  | submit code next ih =>
    intro r s c p r' s' c' p' h hr hs hc hp
    simp only [CBounded] at h ⊢
    obtain ⟨hs1, k, hk, hq, hn⟩ := h
    exact ⟨by omega, k, by omega, hq, fun v => ih v _ _ _ _ _ _ _ _ (hn v) (by omega) (by omega) hc hp⟩
  | advance x next ih =>
    intro r s c p r' s' c' p' h hr hs hc hp
    simp only [CBounded] at h ⊢
    exact ih _ _ _ _ _ _ _ _ h hr hs hc hp

def unrollI {R : Type} (K : R → Campaign Public Witness Request Publication Q A Ctx) :
    Program Q A R → Campaign Public Witness Request Publication Q A Ctx
  | .done x => K x
  | .ask q next => .ask q (fun a => unrollI K (next a))

def inline : Campaign Public Witness Request Publication Q A Ctx →
    Campaign Public Witness Request Publication Q A Ctx
  | .stop b => .stop b
  | .ask q next => .ask q (fun a => inline (next a))
  | .call r del next => .call r del (fun x => inline (next x))
  | .prove x w next => .prove x w (fun y => inline (next y))
  | .submit code next => unrollI (fun pub => .submit (.done pub) (fun v => inline (next v))) code
  | .advance x next => .advance x (inline next)

def Inlined : Campaign Public Witness Request Publication Q A Ctx → Prop
  | .stop _ => True
  | .ask _ next => ∀ a, Inlined (next a)
  | .call _ _ next => ∀ x, Inlined (next x)
  | .prove _ _ next => ∀ y, Inlined (next y)
  | .submit code next => (∃ pub, code = .done pub) ∧ ∀ v, Inlined (next v)
  | .advance _ next => Inlined next

theorem unrollI_inlined (K : Publication → Campaign Public Witness Request Publication Q A Ctx)
    (hK : ∀ x, Inlined (K x)) (code : Program Q A Publication) : Inlined (unrollI K code) := by
  induction code with
  | done x => exact hK x
  | ask q next ih => simp only [unrollI, Inlined]; exact ih

theorem inline_inlined (C : Campaign Public Witness Request Publication Q A Ctx) : Inlined (inline C) := by
  induction C with
  | stop b => trivial
  | ask q next ih => simp only [inline, Inlined]; exact ih
  | call r del next ih => simp only [inline, Inlined]; exact ih
  | prove x w next ih => simp only [inline, Inlined]; exact ih
  | submit code next ih =>
    simp only [inline]
    apply unrollI_inlined
    intro pub
    simp only [Inlined]
    exact ⟨⟨pub, rfl⟩, ih⟩
  | advance x next ih => simp only [inline, Inlined]; exact ih

def monitorC : Nat → Nat → Nat → Nat → Campaign Public Witness Request Publication Q A Ctx →
    Campaign Public Witness Request Publication Q A Ctx
  | _, _, _, _, .stop b => .stop b
  | r, s, c, p, .ask q next =>
      if 1 ≤ r then .ask q (fun a => monitorC (r-1) s c p (next a)) else .stop false
  | r, s, c, p, .call req del next =>
      if 1 ≤ c then .call req del (fun x => monitorC r s (c-1) p (next x)) else .stop false
  | r, s, c, p, .prove x w next =>
      if 1 ≤ p then .prove x w (fun y => monitorC r s c (p-1) (next y)) else .stop false
  | r, s, c, p, .submit code next =>
      if 1 ≤ s then .submit code (fun v => monitorC r (s-1) c p (next v)) else .stop false
  | r, s, c, p, .advance x next => .advance x (monitorC r s c p next)

theorem monitor_bounded (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, Inlined C → CBounded (monitorC r s c p C) r s c p := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro r s c p hI
    simp only [Inlined] at hI
    by_cases hr : 1 ≤ r
    · rw [monitorC, if_pos hr]
      simp only [CBounded]
      exact ⟨hr, fun a => ih a _ _ _ _ (hI a)⟩
    · rw [monitorC, if_neg hr]; trivial
  | call req del next ih =>
    intro r s c p hI
    simp only [Inlined] at hI
    by_cases hc : 1 ≤ c
    · rw [monitorC, if_pos hc]
      simp only [CBounded]
      exact ⟨hc, fun x => ih x _ _ _ _ (hI x)⟩
    · rw [monitorC, if_neg hc]; trivial
  | prove x w next ih =>
    intro r s c p hI
    simp only [Inlined] at hI
    by_cases hp : 1 ≤ p
    · rw [monitorC, if_pos hp]
      simp only [CBounded]
      exact ⟨hp, fun y => ih y _ _ _ _ (hI y)⟩
    · rw [monitorC, if_neg hp]; trivial
  | submit code next ih =>
    intro r s c p hI
    simp only [Inlined] at hI
    obtain ⟨⟨pub, hcode⟩, hn⟩ := hI
    by_cases hs : 1 ≤ s
    · rw [monitorC, if_pos hs]
      simp only [CBounded]
      refine ⟨hs, 0, Nat.zero_le _, fun H => ?_, fun v => ?_⟩
      · subst hcode; exact Nat.le_refl 0
      · rw [Nat.sub_zero]; exact ih v _ _ _ _ (hn v)
    · rw [monitorC, if_neg hs]; trivial
  | advance x next ih =>
    intro r s c p hI
    simp only [Inlined] at hI
    rw [monitorC]
    simp only [CBounded]
    exact ih _ _ _ _ hI

/-! ## Inlining is trace-identical -/

section Trace
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem unroll_trace (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (K : Publication → Campaign Public Witness Request Publication Q A Ctx) (x : Ctx) (i j o : Nat)
    (code : Program Q A Publication) :
    ∀ st ss, pscheduled RP E mode d (unrollI K code) x st ss i j o =
      (embed (external RP.base .requester code st ss)).bind
        (fun z => pscheduled RP E mode d (K z.1) x z.2.1 z.2.2 i j o) := by
  induction code with
  | done pub => intro st ss; rfl
  | ask q next ih =>
    intro st ss
    simp only [unrollI, pscheduled, external, embed, PTrace.bind, ih]

theorem pscheduled_inline (mode : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ x st ss i j o, pscheduled RP E mode d (inline C) x st ss i j o =
      pscheduled RP E mode d C x st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [inline, pscheduled, ih]
  | call r del next ih => intros; simp only [inline, pscheduled, ih]
  | prove x w next ih => intros; simp only [inline, pscheduled, ih]
  | submit code next ih =>
    intro x st ss i j o
    simp only [inline]
    rw [unroll_trace]
    simp only [pscheduled, external, embed, PTrace.bind, ih]
  | advance x next ih => intros; simp only [inline, pscheduled, ih]

end Trace

/-! ## Journal algebra -/

section Algebra
variable {R S : Type} {dq : DecidableEq Q} (H : Q → A)

def cnt (f : Entry Public Request Publication Q A Ctx → Nat)
    (l : List (Entry Public Request Publication Q A Ctx)) : Nat := (l.map f).sum

theorem cnt_nil (f : Entry Public Request Publication Q A Ctx → Nat) : cnt f [] = 0 := rfl

theorem cnt_cons (f : Entry Public Request Publication Q A Ctx → Nat) (e : Entry Public Request Publication Q A Ctx)
    (l : List (Entry Public Request Publication Q A Ctx)) : cnt f (e :: l) = f e + cnt f l := by
  simp only [cnt, List.map_cons, List.sum_cons]

theorem cnt_append (f : Entry Public Request Publication Q A Ctx → Nat)
    (l l' : List (Entry Public Request Publication Q A Ctx)) : cnt f (l ++ l') = cnt f l + cnt f l' := by
  simp only [cnt, List.map_append, List.sum_append]

theorem entries_read_run (o : Origin) (q : Q) (f : A → PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) :
    entries ((PTrace.read o q f).runFrom H s).journal =
      Entry.read o q (effective s.patches H q) ::
        entries ((f (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads}).journal := by
  cases hp : findPatch s.patches q <;> simp [PTrace.runFrom, hp]

theorem result_read_run (o : Origin) (q : Q) (f : A → PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) :
    ((PTrace.read o q f).runFrom H s).result =
      ((f (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads}).result := by
  simp only [PTrace.runFrom]

theorem entries_mark_run (e : Event Public Request Publication Ctx) (Y : PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) :
    entries ((PTrace.mark e Y).runFrom H s).journal = Entry.event e :: entries (Y.runFrom H s).journal := by
  simp only [PTrace.runFrom, entries_inl]

theorem result_mark_run (e : Event Public Request Publication Ctx) (Y : PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) : ((PTrace.mark e Y).runFrom H s).result = (Y.runFrom H s).result := rfl

theorem entries_bind_run (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A) :
    entries ((T.bind f).runFrom H s).journal =
      entries (T.runFrom H s).journal ++ entries ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).journal := by
  simp only [runFrom_bind, entries_append]

theorem result_bind_run (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A) :
    ((T.bind f).runFrom H s).result = ((f (T.runFrom H s).result).runFrom H (T.runFrom H s).final).result := by
  simp only [runFrom_bind]

theorem bind_congr_run (T : PTrace Public Request Publication Q A Ctx R)
    (f g : R → PTrace Public Request Publication Q A Ctx S) (s : OracleState Q A)
    (h : (f (T.runFrom H s).result).runFrom H (T.runFrom H s).final =
      (g (T.runFrom H s).result).runFrom H (T.runFrom H s).final) :
    (T.bind f).runFrom H s = (T.bind g).runFrom H s := by
  simp only [runFrom_bind, h]

theorem mark_congr_run (e : Event Public Request Publication Ctx)
    (Y Y' : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A)
    (h : Y.runFrom H s = Y'.runFrom H s) :
    (PTrace.mark e Y).runFrom H s = (PTrace.mark e Y').runFrom H s := by
  simp only [PTrace.runFrom, h]

theorem read_congr_run (o : Origin) (q : Q) (f g : A → PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A)
    (h : (f (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads} =
      (g (effective s.patches H q)).runFrom H {s with reads := (q,o) :: s.reads}) :
    (PTrace.read o q f).runFrom H s = (PTrace.read o q g).runFrom H s := by
  simp only [PTrace.runFrom, h]

theorem readCount_cons_read (o : Origin) (q : Q) (a : A) (l : List (Entry Public Request Publication Q A Ctx)) :
    readCount (Entry.read o q a :: l) = 1 + readCount l := rfl

theorem readCount_app (xs ys : List (Entry Public Request Publication Q A Ctx)) :
    readCount (xs ++ ys) = readCount xs + readCount ys := by
  induction xs with
  | nil => simp only [List.nil_append,readCount,Nat.zero_add]
  | cons e es ih => cases e <;> simp only [List.cons_append,readCount,ih,Nat.add_assoc]

theorem readCount_cons_event (e : Event Public Request Publication Ctx) (l : List (Entry Public Request Publication Q A Ctx)) :
    readCount (Entry.event e :: l) = readCount l := rfl

/-- Embedded original programs keep the patch table fixed (local copy of
`runFrom_embed_effective`, to keep this file's imports generic). -/
theorem embed_effective_run (T : Trace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A,
      entries ((embed T).runFrom H s).journal = (T.run (effective s.patches H)).2 := by
  induction T with
  | done r => intro s; rfl
  | read o q next ih =>
    intro s
    have h2 := ih (effective s.patches H q) {s with reads := (q,o)::s.reads}
    cases hp : findPatch s.patches q <;>
      simp only [embed,PTrace.runFrom,Trace.run,entries_inl,entries_append,hp,
        entries_inr,entries_nil,List.nil_append,h2]
  | mark e next ih =>
    intro s
    simp only [embed,PTrace.runFrom,Trace.run,entries_inl,ih s]

theorem external_run_reads (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (H' : Q → A) (prog : Program Q A R) :
    ∀ st ss, readCount ((external P o prog st ss).run H').2 = queries H' prog := by
  induction prog with
  | done r => intro st ss; rfl
  | ask q next ih =>
    intro st ss
    simp only [external, Trace.run, readCount, queries, ih]

theorem external_reads (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (prog : Program Q A R) (st : Store) (ss : SimStore) (s : OracleState Q A) :
    readCount (entries ((embed (external P o prog st ss)).runFrom H s).journal) =
      queries (effective s.patches H) prog := by
  rw [embed_effective_run, external_run_reads]

end Algebra

/-! ## Read bounds for CBounded campaigns -/

def bnd (V Pw N r s c p : Nat) : Nat := r + s * V + p * Pw + c * N

theorem bnd_mono (V Pw N : Nat) {r s c p r' s' c' p' : Nat} (hr : r ≤ r') (hs : s ≤ s') (hc : c ≤ c') (hp : p ≤ p') :
    bnd V Pw N r s c p ≤ bnd V Pw N r' s' c' p' := by
  unfold bnd
  have h1 := Nat.mul_le_mul_right V hs
  have h2 := Nat.mul_le_mul_right Pw hp
  have h3 := Nat.mul_le_mul_right N hc
  omega

theorem bnd_ask (V Pw N r s c p : Nat) (h : 1 ≤ r) : 1 + bnd V Pw N (r-1) s c p = bnd V Pw N r s c p := by
  unfold bnd; omega

theorem bnd_call (V Pw N r s c p : Nat) (h : 1 ≤ c) : N + bnd V Pw N r s (c-1) p = bnd V Pw N r s c p := by
  obtain ⟨c', rfl⟩ : ∃ t, c = t + 1 := ⟨c-1, by omega⟩
  unfold bnd
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

theorem bnd_prove (V Pw N r s c p : Nat) (h : 1 ≤ p) : Pw + bnd V Pw N r s c (p-1) = bnd V Pw N r s c p := by
  obtain ⟨p', rfl⟩ : ∃ t, p = t + 1 := ⟨p-1, by omega⟩
  unfold bnd
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

theorem bnd_submit (V Pw N r s c p k : Nat) (hs : 1 ≤ s) (hk : k ≤ r) :
    k + V + bnd V Pw N (r-k) (s-1) c p = bnd V Pw N r s c p := by
  obtain ⟨s', rfl⟩ : ∃ t, s = t + 1 := ⟨s-1, by omega⟩
  unfold bnd
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

section Bounds
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable {dq : DecidableEq Q}
variable (V Pw N : Nat)
  (hV : ∀ (pub : Publication) (H' : Q → A), queries H' (E.verify pub) ≤ V)
  (hP : ∀ (x : Ctx) (pub : Public) (w : Witness) (seed : Seed) (H' : Q → A),
    queries H' (E.ownProve x pub w seed) ≤ Pw)
  (hCall : ∀ (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H' : Q → A) (s : OracleState Q A),
    readCount (entries ((pcheckedCall RP world d i x r st ss).runFrom H' s).journal) ≤ N)

include hV hP hCall in
/-- Every run of a CBounded campaign, under any mode schedule, draw, oracle,
oracle state, stores and counters, reads at most bnd. -/
theorem bounded_reads (mode : Nat → World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, CBounded C r s c p → ∀ x st ss i j o (state : OracleState Q A),
      readCount (entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal) ≤
        bnd V Pw N r s c p := by
  induction C with
  | stop b => intros; exact Nat.zero_le _
  | ask q next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled]
    rw [entries_read_run, readCount_cons_read]
    have t := ih (effective state.patches H q) (r-1) s c p (hB.2 _) x
      (RP.base.observeRead q (effective state.patches H q) st)
      (RP.base.simObserveRead q (effective state.patches H q) ss) i j o
      {state with reads := (q,.requester) :: state.reads}
    rw [← bnd_ask V Pw N r s c p hB.1]
    omega
  | call req del next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled]
    rw [entries_bind_run, readCount_app, entries_mark_run, readCount_cons_event]
    have t := ih (if del then some ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.1 else none)
      r s (c-1) p (hB.2 _) x ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.2.1
      ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.2.2 (i+1) j o
      ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).final
    have u := hCall (mode i) d i x req st ss H state
    rw [← bnd_call V Pw N r s c p hB.1]
    omega
  | prove pub w next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled]
    rw [entries_bind_run, readCount_app, entries_mark_run, readCount_cons_event, external_reads]
    have t := ih ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.1 r s c (p-1) (hB.2 _) x ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.2.1 ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.2.2 i j (o+1) ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).final
    have u : queries (effective state.patches H)
        (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w)
          then E.ownProve x pub w (d.ownCoins o) else .done none) ≤ Pw := by
      split
      · exact hP _ _ _ _ _
      · exact Nat.zero_le _
    rw [← bnd_prove V Pw N r s c p hB.1]
    omega
  | submit code next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    obtain ⟨hs, k, hk, hq, hn⟩ := hB
    simp only [pscheduled]
    rw [entries_bind_run, readCount_app, entries_bind_run, readCount_app, entries_mark_run,
      readCount_cons_event, external_reads, external_reads]
    have t := ih ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.1 (r-k) (s-1) c p (hn _) x ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.2.1 ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.2.2 i (j+1) o ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).final
    have u := hq (effective state.patches H)
    have w := hV ((embed (external RP.base .requester code st ss)).runFrom H state).result.1
      (effective ((embed (external RP.base .requester code st ss)).runFrom H state).final.patches H)
    rw [← bnd_submit V Pw N r s c p k hs hk]
    omega
  | advance y next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [pscheduled]
    rw [entries_mark_run, readCount_cons_event]
    exact ih r s c p hB _ _ _ _ _ _ _

include hV hP hCall in
/-- The same bound for the seek to any ordinal k (the all-real prefix and
every hybrid front). -/
theorem seek_reads (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, CBounded C r s c p → ∀ x st ss i j o (state : OracleState Q A),
      readCount (entries ((seek RP E mode k d C x st ss i j o).runFrom H state).journal) ≤
        bnd V Pw N r s c p := by
  induction C with
  | stop b => intros; exact Nat.zero_le _
  | ask q next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [entries_read_run, readCount_cons_read]
    have t := ih (effective state.patches H q) (r-1) s c p (hB.2 _) x
      (RP.base.observeRead q (effective state.patches H q) st)
      (RP.base.simObserveRead q (effective state.patches H q) ss) i j o
      {state with reads := (q,.requester) :: state.reads}
    rw [← bnd_ask V Pw N r s c p hB.1]
    omega
  | call req del next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    by_cases hik : i = k
    · simp only [seek, if_pos hik]
      exact Nat.zero_le _
    · simp only [seek, if_neg hik]
      rw [entries_bind_run, readCount_app, entries_mark_run, readCount_cons_event]
      have t := ih (if del then some ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.1 else none)
        r s (c-1) p (hB.2 _) x ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.2.1
        ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).result.2.2 (i+1) j o
        ((pcheckedCall RP (mode i) d i x req st ss).runFrom H state).final
      have u := hCall (mode i) d i x req st ss H state
      rw [← bnd_call V Pw N r s c p hB.1]
      omega
  | prove pub w next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [entries_bind_run, readCount_app, entries_mark_run, readCount_cons_event, external_reads]
    have t := ih ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.1 r s c (p-1) (hB.2 _) x ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.2.1 ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).result.2.2 i j (o+1) ((embed (external RP.base (.ownProver o) (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w) then E.ownProve x pub w (d.ownCoins o) else .done none) st ss)).runFrom H state).final
    have u : queries (effective state.patches H)
        (if @decide (RP.base.relation pub w) (RP.base.relationDecidable pub w)
          then E.ownProve x pub w (d.ownCoins o) else .done none) ≤ Pw := by
      split
      · exact hP _ _ _ _ _
      · exact Nat.zero_le _
    rw [← bnd_prove V Pw N r s c p hB.1]
    omega
  | submit code next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    obtain ⟨hs, k', hk, hq, hn⟩ := hB
    simp only [seek]
    rw [entries_bind_run, readCount_app, entries_bind_run, readCount_app, entries_mark_run,
      readCount_cons_event, external_reads, external_reads]
    have t := ih ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.1 (r-k') (s-1) c p (hn _) x ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.2.1 ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).result.2.2 i (j+1) o ((embed (external RP.base (.verifier j) (E.verify ((embed (external RP.base .requester code st ss)).runFrom H state).result.1) ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.1 ((embed (external RP.base .requester code st ss)).runFrom H state).result.2.2)).runFrom H ((embed (external RP.base .requester code st ss)).runFrom H state).final).final
    have u := hq (effective state.patches H)
    have w := hV ((embed (external RP.base .requester code st ss)).runFrom H state).result.1
      (effective ((embed (external RP.base .requester code st ss)).runFrom H state).final.patches H)
    rw [← bnd_submit V Pw N r s c p k' hs hk]
    omega
  | advance y next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [entries_mark_run, readCount_cons_event]
    exact ih r s c p hB _ _ _ _ _ _ _

end Bounds

/-! ## The cut continuation stays bounded -/

def CutOK (r s c p : Nat) :
    Cut Public Witness Request Publication Q A Ctx Store SimStore → Prop
  | .finished _ => True
  | .selected _ _ _ next _ _ _ _ _ => ∀ y, CBounded (next y) r s c p

theorem cutOK_mono {r s c p r' s' c' p' : Nat} (hr : r ≤ r') (hs : s ≤ s') (hc : c ≤ c') (hp : p ≤ p')
    (z : Cut Public Witness Request Publication Q A Ctx Store SimStore) (h : CutOK r s c p z) :
    CutOK r' s' c' p' z := by
  cases z with
  | finished w => trivial
  | selected x req del next st ss i j o =>
    exact fun y => cbounded_mono (next y) _ _ _ _ _ _ _ _ (h y) hr hs hc hp

section Cut
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable {dq : DecidableEq Q}

theorem seek_cut (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p, CBounded C r s c p → ∀ x st ss i j o (state : OracleState Q A),
      CutOK r s c p ((seek RP E mode k d C x st ss i j o).runFrom H state).result := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [result_read_run]
    exact cutOK_mono (by omega) (le_refl _) (le_refl _) (le_refl _) _ (ih _ (r-1) s c p (hB.2 _) _ _ _ _ _ _ _)
  | call req del next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    by_cases hik : i = k
    · simp only [seek, if_pos hik]
      exact fun y => cbounded_mono (next y) _ _ _ _ _ _ _ _ (hB.2 y) (le_refl _) (le_refl _) (by omega) (le_refl _)
    · simp only [seek, if_neg hik]
      rw [result_bind_run, result_mark_run]
      exact cutOK_mono (le_refl _) (le_refl _) (by omega) (le_refl _) _ (ih _ r s (c-1) p (hB.2 _) _ _ _ _ _ _ _)
  | prove pub w next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [result_bind_run, result_mark_run]
    exact cutOK_mono (le_refl _) (le_refl _) (le_refl _) (by omega) _ (ih _ r s c (p-1) (hB.2 _) _ _ _ _ _ _ _)
  | submit code next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    obtain ⟨hs, k', hk, hq, hn⟩ := hB
    simp only [seek]
    rw [result_bind_run, result_bind_run, result_mark_run]
    exact cutOK_mono (by omega) (by omega) (le_refl _) (le_refl _) _ (ih _ (r-k') (s-1) c p (hn _) _ _ _ _ _ _ _)
  | advance y next ih =>
    intro r s c p hB x st ss i j o state
    simp only [CBounded] at hB
    simp only [seek]
    rw [result_mark_run]
    exact ih r s c p hB _ _ _ _ _ _ _

end Cut

/-! ## Monitor exactness on runs whose counts fit -/

def eSub : Event Public Request Publication Ctx → Nat
  | .request _ _ _ => 0 | .checked _ _ _ => 0 | .samplerStarts _ => 0 | .codeStarts _ => 0
  | .replyReturned _ _ _ => 0 | .ownReply _ _ => 0 | .submitted _ _ _ => 1 | .contextChanged _ => 0

def eCall : Event Public Request Publication Ctx → Nat
  | .request _ _ _ => 1 | .checked _ _ _ => 0 | .samplerStarts _ => 0 | .codeStarts _ => 0
  | .replyReturned _ _ _ => 0 | .ownReply _ _ => 0 | .submitted _ _ _ => 0 | .contextChanged _ => 0

def eProve : Event Public Request Publication Ctx → Nat
  | .request _ _ _ => 0 | .checked _ _ _ => 0 | .samplerStarts _ => 0 | .codeStarts _ => 0
  | .replyReturned _ _ _ => 0 | .ownReply _ _ => 1 | .submitted _ _ _ => 0 | .contextChanged _ => 0

def oReq : Origin → Nat
  | .requester => 1 | .sampler _ => 0 | .code _ => 0 | .simulator _ _ => 0
  | .ownProver _ => 0 | .verifier _ => 0

def fReq : Entry Public Request Publication Q A Ctx → Nat
  | .read o _ _ => oReq o | .event _ => 0

def fSub : Entry Public Request Publication Q A Ctx → Nat
  | .read _ _ _ => 0 | .event e => eSub e

def fCall : Entry Public Request Publication Q A Ctx → Nat
  | .read _ _ _ => 0 | .event e => eCall e

def fProve : Entry Public Request Publication Q A Ctx → Nat
  | .read _ _ _ => 0 | .event e => eProve e

section Exact
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)
variable {dq : DecidableEq Q}

theorem checked_call_pos (world : World) (d : Draw Secrets Q A Seed) (i : Nat) (x : Ctx) (r : Request)
    (st : Store) (ss : SimStore) (H : Q → A) (s : OracleState Q A) :
    1 ≤ cnt fCall (entries ((pcheckedCall RP world d i x r st ss).runFrom H s).journal) := by
  cases world
  · simp only [pcheckedCall, checkedCall, embed, entries_mark_run, cnt_cons, fCall, eCall]
    omega
  · simp only [pcheckedCall, entries_mark_run, cnt_cons, fCall, eCall]
    omega

/-- The monitored campaign runs EXACTLY as the campaign (same result, journal
and final oracle state) whenever the campaign's own run fits the counters. -/
theorem monitor_exact (mode : Nat → World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s c p x st ss i j o (state : OracleState Q A),
      cnt fReq (entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal) ≤ r →
      cnt fSub (entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal) ≤ s →
      cnt fCall (entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal) ≤ c →
      cnt fProve (entries ((pscheduled RP E mode d C x st ss i j o).runFrom H state).journal) ≤ p →
      (pscheduled RP E mode d (monitorC r s c p C) x st ss i j o).runFrom H state =
        (pscheduled RP E mode d C x st ss i j o).runFrom H state := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro r s c p x st ss i j o state hR hS hC hP
    simp only [pscheduled] at hR hS hC hP
    rw [entries_read_run] at hR hS hC hP
    simp only [cnt_cons, fReq, fSub, fCall, fProve, oReq] at hR hS hC hP
    have hr : 1 ≤ r := by omega
    rw [monitorC, if_pos hr]
    simp only [pscheduled]
    apply read_congr_run
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  | call req del next ih =>
    intro r s c p x st ss i j o state hR hS hC hP
    have pos := checked_call_pos (dq := dq) RP (mode i) d i x req st ss H state
    simp only [pscheduled] at hR hS hC hP
    rw [entries_bind_run, entries_mark_run] at hR hS hC hP
    simp only [cnt_append, cnt_cons, fReq, fSub, fCall, fProve, eSub, eCall, eProve] at hR hS hC hP
    have hc : 1 ≤ c := by omega
    rw [monitorC, if_pos hc]
    simp only [pscheduled]
    apply bind_congr_run
    apply mark_congr_run
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  | prove pub w next ih =>
    intro r s c p x st ss i j o state hR hS hC hP
    simp only [pscheduled] at hR hS hC hP
    rw [entries_bind_run, entries_mark_run] at hR hS hC hP
    simp only [cnt_append, cnt_cons, fReq, fSub, fCall, fProve, eSub, eCall, eProve] at hR hS hC hP
    have hp : 1 ≤ p := by omega
    rw [monitorC, if_pos hp]
    simp only [pscheduled]
    apply bind_congr_run
    apply mark_congr_run
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  | submit code next ih =>
    intro r s c p x st ss i j o state hR hS hC hP
    simp only [pscheduled] at hR hS hC hP
    rw [entries_bind_run, entries_bind_run, entries_mark_run] at hR hS hC hP
    simp only [cnt_append, cnt_cons, fReq, fSub, fCall, fProve, eSub, eCall, eProve] at hR hS hC hP
    have hs : 1 ≤ s := by omega
    rw [monitorC, if_pos hs]
    simp only [pscheduled]
    apply bind_congr_run
    apply bind_congr_run
    apply mark_congr_run
    exact ih _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  | advance y next ih =>
    intro r s c p x st ss i j o state hR hS hC hP
    simp only [pscheduled] at hR hS hC hP
    rw [entries_mark_run] at hR hS hC hP
    simp only [cnt_cons, fReq, fSub, fCall, fProve, eSub, eCall, eProve] at hR hS hC hP
    rw [monitorC]
    simp only [pscheduled]
    apply mark_congr_run
    exact ih _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)

end Exact

/-! ## From the interface budget to the counters -/

section Budget
variable {Public Request Publication Q A Ctx : Type}

theorem cnt_req_le (log : List (Entry Public Request Publication Q A Ctx)) :
    cnt fReq log ≤ readsFrom log ManySpend.WorkMonitor.observerRead := by
  induction log with
  | nil => exact Nat.le_refl 0
  | cons e l ih =>
    cases e with
    | read o q a =>
      cases o <;> simp [cnt_cons, fReq, oReq, readsFrom, ManySpend.WorkMonitor.observerRead] at ih ⊢ <;> omega
    | event e => simpa [cnt_cons, fReq, readsFrom] using ih

theorem cnt_event (f : Entry Public Request Publication Q A Ctx → Nat) (g : Event Public Request Publication Ctx → Nat)
    (test : Event Public Request Publication Ctx → Bool)
    (hr : ∀ o q a, f (.read o q a) = 0) (he : ∀ e, f (.event e) = g e)
    (hg : ∀ e, g e = if test e then 1 else 0)
    (log : List (Entry Public Request Publication Q A Ctx)) :
    cnt f log = (positions log test).length := by
  rw [← ManySpend.WorkMonitor.count_positions]
  induction log with
  | nil => rfl
  | cons e l ih =>
    cases e with
    | read o q a => rw [cnt_cons, hr, ih]; simp [ManySpend.WorkMonitor.eventCount]
    | event e => rw [cnt_cons, he, hg, ih]; simp [ManySpend.WorkMonitor.eventCount]

theorem budgeted_counts (b : Budget) (log : List (Entry Public Request Publication Q A Ctx))
    (h : Budgeted b log) :
    cnt fReq log ≤ b.work ∧ cnt fSub log ≤ b.submissions ∧ cnt fCall log ≤ b.calls := by
  refine ⟨(cnt_req_le log).trans h.1, ?_, ?_⟩
  · rw [cnt_event fSub eSub (fun | .submitted _ _ _ => true | _ => false)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun e => by cases e <;> rfl)]
    exact h.2.1
  · rw [cnt_event fCall eCall (fun | .request _ _ _ => true | _ => false)
      (fun _ _ _ => rfl) (fun _ => rfl) (fun e => by cases e <;> rfl)]
    exact h.2.2

end Budget

end ManySpend.CampaignBound
end

#print axioms ManySpend.CampaignBound.cbounded_mono
#print axioms ManySpend.CampaignBound.inline_inlined
#print axioms ManySpend.CampaignBound.monitor_bounded
#print axioms ManySpend.CampaignBound.pscheduled_inline
#print axioms ManySpend.CampaignBound.bounded_reads
#print axioms ManySpend.CampaignBound.seek_reads
#print axioms ManySpend.CampaignBound.seek_cut
#print axioms ManySpend.CampaignBound.monitor_exact
#print axioms ManySpend.CampaignBound.budgeted_counts
