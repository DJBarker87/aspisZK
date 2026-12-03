import AspisRRSeamGeneric

/-! Generic oracle-causality and prefix-read-budget lemmas (`seam3`, Part 1) for ANY
`ProgProvider`:
- (a) Oracle causality: `runFrom_agree_raw`, `callPrefixRun_oracle_agree_raw` / `_agree`,
  `callPrefixRun_update_oracle_raw` / `_update_oracle`, `journalBeforeCall_oracle_agree_of_allowed`,
  `patchesBeforeCall_oracle_agree_of_allowed`, plus explicit characterization of patch-answered
  reads (`patchedRead_not_in_rawReadAddrs_step`, `callPrefixRawReads_subset_allReads`).
- (b) Prefix read count bound: `callPrefixRun_reads_length_le_simJournal`,
  `callPrefixRun_reads_length_le_budget`, `callPrefixRawReads_length_le_budget`
  (`≤ b.work + S + I ≤ b.work + S + I + b.submissions * 1111 = Nr`).
- (c) Joint coin + oracle causality: `callPrefixRun_setCoins_oracle_agree_raw` / `_agree`,
  `callPrefixRun_setCoins_update_oracle_raw` / `_update_oracle`,
  `journalBeforeCall_setCoins_oracle_agree_of_allowed`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisRR.Seam3.Generic
open HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap AspisRR.Seam.Generic
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1.OraclePortStoredExperimentC4

private abbrev Pub := AspisR1.RawCutProverCompiler.Public

section RawOracleCausality
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- Addresses actually queried to the raw oracle `H` during `T.runFrom H s`, excluding reads
answered from an installed patch (`findPatch s.patches q = some _`). Includes raw reads from
all origins (campaign requester, own prover, simulator, and verifier). -/
def rawReadAddrs {R : Type} (H : Q → A) :
    PTrace Public Request Publication Q A Ctx R → OracleState Q A → List Q
  | .done _, _ => []
  | .read o q next, s =>
      let a := effective s.patches H q
      let rest := rawReadAddrs H (next a) { s with reads := (q, o) :: s.reads }
      match findPatch s.patches q with
      | some _ => rest
      | none => q :: rest
  | .mark _ next, s => rawReadAddrs H next s
  | .program owner p next, s => rawReadAddrs H next (install owner p s).1

/-- A read answered from an installed patch does not add its address to `rawReadAddrs`
(it is served from `p.1` and does not depend on `H`), though it is still recorded in
`final.reads` and `journal`. -/
theorem patchedRead_not_in_rawReadAddrs_step {R : Type} (H : Q → A)
    (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) (p : A × Nat) (hp : findPatch s.patches q = some p) :
    rawReadAddrs H (.read o q next) s =
      rawReadAddrs H (next p.1) { s with reads := (q, o) :: s.reads } := by
  simp [rawReadAddrs, effective, hp]

/-- Every raw oracle read address is recorded in `(T.runFrom H s).final.reads`. -/
theorem rawReadAddrs_mem_reads {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (s : OracleState Q A) (q : Q),
      q ∈ rawReadAddrs H T s → ∃ o, (q, o) ∈ (T.runFrom H s).final.reads := by
  induction T with
  | done r =>
    intro s q hq; simp [rawReadAddrs] at hq
  | read o q' next ih =>
    intro s q hq
    dsimp only [rawReadAddrs] at hq
    cases hp : findPatch s.patches q' with
    | some p =>
      simp only [hp] at hq
      rw [runFrom_read_eq]
      exact ih _ _ q hq
    | none =>
      simp only [hp] at hq
      rw [runFrom_read_eq]
      rcases List.mem_cons.mp hq with rfl | hrest
      · exact ⟨o, reads_mono H _ _ q o (List.mem_cons_self ..)⟩
      · exact ih _ _ q hrest
  | mark e next ih =>
    intro s q hq
    exact ih s q hq
  | program owner p next ih =>
    intro s q hq
    exact ih _ q hq

private theorem readsFrom_append_local
    (l1 l2 : Log (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx)) (p : Origin → Bool) :
    readsFrom (l1 ++ l2) p = readsFrom l1 p + readsFrom l2 p := by
  simp [readsFrom, List.filter_append, List.length_append]

private theorem entries_hitList_local (s : OracleState Q A) (o : Origin) (q : Q) :
    entries (match findPatch s.patches q with
      | some p => [Sum.inr (Aux.patchedRead o q p.2)]
      | none => ([] : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))) = [] := by
  cases findPatch s.patches q <;> rfl

/-- The number of raw oracle reads never exceeds the total number of reads in the trace journal. -/
theorem rawReadAddrs_length_le_readsFrom {R : Type} (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ s : OracleState Q A,
      (rawReadAddrs H T s).length ≤ readsFrom (entries (T.runFrom H s).journal) (fun _ => true) := by
  induction T with
  | done r =>
    intro s; simp [rawReadAddrs, PTrace.runFrom, readsFrom]
  | read o q next ih =>
    intro s
    have hih := ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }
    have hj : entries ((PTrace.read o q next).runFrom H s).journal =
        Entry.read o q (effective s.patches H q) ::
          entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal := by
      simp only [PTrace.runFrom]
      cases findPatch s.patches q <;> simp [entries_inl, entries_append, entries_inr]
    rw [hj]
    have hstep :
        readsFrom (Entry.read o q (effective s.patches H q) ::
          entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal)
          (fun _ => true) =
        readsFrom (entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal)
          (fun _ => true) + 1 := by
      simp [readsFrom, List.filter_cons, List.length_cons]
    rw [hstep]
    dsimp only [rawReadAddrs]
    cases findPatch s.patches q with
    | some p => exact Nat.le_trans hih (Nat.le_succ _)
    | none => simpa [List.length_cons] using Nat.succ_le_succ hih
  | mark e next ih =>
    intro s
    have hstep :
        readsFrom (Entry.event e :: entries (next.runFrom H s).journal) (fun _ => true) =
        readsFrom (entries (next.runFrom H s).journal) (fun _ => true) := by
      simp [readsFrom, List.filter_cons]
    simpa [rawReadAddrs, PTrace.runFrom, entries_inl, hstep] using ih s
  | program owner p next ih =>
    intro s
    simpa [rawReadAddrs, PTrace.runFrom, entries_append, entries_map_inr, List.nil_append] using ih (install owner p s).1

/-- Exact raw-oracle agreement for `PTrace.runFrom`: if `H'` agrees with `H` on every address
actually queried to `H` (not served from a patch), then `T.runFrom H' s = T.runFrom H s` and
`rawReadAddrs H' T s = rawReadAddrs H T s`. -/
theorem runFrom_agree_raw {R : Type} (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (H H' : Q → A) (s : OracleState Q A),
      (∀ q ∈ rawReadAddrs H T s, H' q = H q) →
      T.runFrom H' s = T.runFrom H s ∧ rawReadAddrs H' T s = rawReadAddrs H T s := by
  induction T with
  | done r =>
    intro H H' s _; exact ⟨rfl, rfl⟩
  | read o q next ih =>
    intro H H' s hag
    dsimp only [rawReadAddrs] at hag ⊢
    cases hp : findPatch s.patches q with
    | some p =>
      simp only [hp] at hag ⊢
      have hq : effective s.patches H' q = effective s.patches H q := by
        simp [effective, hp]
      obtain ⟨hrun, hraw⟩ := ih (effective s.patches H q) H H' { s with reads := (q, o) :: s.reads } hag
      refine ⟨?_, ?_⟩
      · simp only [PTrace.runFrom, hq]; rw [hrun]
      · rw [hq, hraw]
    | none =>
      simp only [hp] at hag ⊢
      have hq0 : H' q = H q := hag q (List.mem_cons_self ..)
      have hq : effective s.patches H' q = effective s.patches H q := by
        simp [effective, hp, hq0]
      have hrest : ∀ q' ∈ rawReadAddrs H (next (effective s.patches H q)) { s with reads := (q, o) :: s.reads },
          H' q' = H q' := fun q' hq' => hag q' (List.mem_cons_of_mem _ hq')
      obtain ⟨hrun, hraw⟩ := ih (effective s.patches H q) H H' { s with reads := (q, o) :: s.reads } hrest
      refine ⟨?_, ?_⟩
      · simp only [PTrace.runFrom, hq]; rw [hrun]
      · rw [hq, hraw]
  | mark e next ih =>
    intro H H' s hag
    obtain ⟨hrun, hraw⟩ := ih H H' s hag
    exact ⟨by simp only [PTrace.runFrom]; rw [hrun], hraw⟩
  | program owner p next ih =>
    intro H H' s hag
    obtain ⟨hrun, hraw⟩ := ih H H' (install owner p s).1 hag
    exact ⟨by simp only [PTrace.runFrom]; rw [hrun], hraw⟩

/-- Raw oracle addresses read during the simulated prefix strictly before call `k`
(excluding patch-answered reads). -/
def callPrefixRawReads
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) : List Q :=
  rawReadAddrs d.oracle
    (pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0) OracleState.empty

/-- All oracle addresses read during the simulated prefix strictly before call `k`
(including both raw and patch-answered reads, from all origins). -/
def callPrefixAllReads
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) : List Q :=
  (callPrefixRun RPL E ctx C k d).final.reads.map Prod.fst

theorem callPrefixRawReads_subset_allReads
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) :
    ∀ q ∈ callPrefixRawReads RPL E ctx C k d, q ∈ callPrefixAllReads RPL E ctx C k d := by
  intro q hq
  obtain ⟨o, ho⟩ := rawReadAddrs_mem_reads d.oracle _ OracleState.empty q hq
  exact List.mem_map.mpr ⟨(q, o), ho, rfl⟩

theorem callPrefixRawReads_length_le_allReads
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) :
    (callPrefixRawReads RPL E ctx C k d).length ≤ (callPrefixAllReads RPL E ctx C k d).length := by
  unfold callPrefixRawReads callPrefixAllReads callPrefixRun
  rw [List.length_map, runFrom_reads_length]
  change _ ≤ 0 + _
  rw [Nat.zero_add]
  exact rawReadAddrs_length_le_readsFrom d.oracle _ OracleState.empty

/-- Part 1(a), exact raw-oracle causality: if `H'` agrees with `d.oracle` on every raw read
address of the prefix before call `k`, then the entire prefix run (result/halt state/view,
journal, final oracle state, patches, reads) and raw-read list at `{ d with oracle := H' }`
equal those at `d`. -/
theorem callPrefixRun_oracle_agree_raw
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (H' : Q → A)
    (hag : ∀ q ∈ callPrefixRawReads RPL E ctx C k d, H' q = d.oracle q) :
    callPrefixRun RPL E ctx C k { d with oracle := H' } = callPrefixRun RPL E ctx C k d ∧
    callPrefixRawReads RPL E ctx C k { d with oracle := H' } = callPrefixRawReads RPL E ctx C k d := by
  have ht := pre_congr RPL RPL rfl E { d with oracle := H' } d rfl rfl k
    (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) C ctx RPL.base.initial RPL.base.simInitial 0 0 0
  unfold callPrefixRun callPrefixRawReads
  rw [ht]
  exact runFrom_agree_raw _ d.oracle H' OracleState.empty hag

/-- Part 1(a), all-reads oracle causality: if `H'` agrees with `d.oracle` on every address
in `(callPrefixRun ... d).final.reads`, the prefix run is unchanged. -/
theorem callPrefixRun_oracle_agree
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (H' : Q → A)
    (hag : ∀ q ∈ callPrefixAllReads RPL E ctx C k d, H' q = d.oracle q) :
    callPrefixRun RPL E ctx C k { d with oracle := H' } = callPrefixRun RPL E ctx C k d :=
  (callPrefixRun_oracle_agree_raw RPL E ctx C k d H'
    (fun q hq => hag q (callPrefixRawReads_subset_allReads RPL E ctx C k d q hq))).1

/-- Part 1(a), point-update corollary (raw reads): updating `d.oracle` at any address `a` not
read from the raw oracle during the prefix leaves `callPrefixRun` unchanged. -/
theorem callPrefixRun_update_oracle_raw
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (a : Q) (w : A)
    (ha : a ∉ callPrefixRawReads RPL E ctx C k d) :
    callPrefixRun RPL E ctx C k { d with oracle := Function.update d.oracle a w } =
      callPrefixRun RPL E ctx C k d :=
  (callPrefixRun_oracle_agree_raw RPL E ctx C k d (Function.update d.oracle a w) (fun q hq => by
    have hne : q ≠ a := fun h => ha (h ▸ hq)
    simp [Function.update, hne])).1

/-- Part 1(a), point-update corollary (all reads): updating `d.oracle` at any address `a` not
in `callPrefixAllReads` leaves `callPrefixRun` unchanged. -/
theorem callPrefixRun_update_oracle
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (a : Q) (w : A)
    (ha : a ∉ callPrefixAllReads RPL E ctx C k d) :
    callPrefixRun RPL E ctx C k { d with oracle := Function.update d.oracle a w } =
      callPrefixRun RPL E ctx C k d :=
  callPrefixRun_update_oracle_raw RPL E ctx C k d a w
    (fun h => ha (callPrefixRawReads_subset_allReads RPL E ctx C k d a h))

/-- Part 1(c), joint coin + oracle causality (raw reads): replacing call `k`'s simulator coins
and modifying the oracle off `callPrefixRawReads` leaves `callPrefixRun` unchanged. -/
theorem callPrefixRun_setCoins_oracle_agree_raw
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (σ : Seed × Seed) (H' : Q → A)
    (hag : ∀ q ∈ callPrefixRawReads RPL E ctx C k d, H' q = d.oracle q) :
    callPrefixRun RPL E ctx C k { setCoins d k σ with oracle := H' } =
      callPrefixRun RPL E ctx C k d := by
  have h1 : callPrefixRun RPL E ctx C k { setCoins d k σ with oracle := H' } =
      callPrefixRun RPL E ctx C k { d with oracle := H' } :=
    callPrefixRun_setCoins RPL E ctx C k { d with oracle := H' } σ
  rw [h1]
  exact (callPrefixRun_oracle_agree_raw RPL E ctx C k d H' hag).1

/-- Part 1(c), joint coin + point-update oracle causality (raw reads). -/
theorem callPrefixRun_setCoins_update_oracle_raw
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (σ : Seed × Seed) (a : Q) (w : A)
    (ha : a ∉ callPrefixRawReads RPL E ctx C k d) :
    callPrefixRun RPL E ctx C k { setCoins d k σ with oracle := Function.update d.oracle a w } =
      callPrefixRun RPL E ctx C k d :=
  callPrefixRun_setCoins_oracle_agree_raw RPL E ctx C k d σ (Function.update d.oracle a w) (fun q hq => by
    have hne : q ≠ a := fun h => ha (h ▸ hq)
    simp [Function.update, hne])

/-- Part 1(c), joint coin + point-update oracle causality (all reads). -/
theorem callPrefixRun_setCoins_update_oracle
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (σ : Seed × Seed) (a : Q) (w : A)
    (ha : a ∉ callPrefixAllReads RPL E ctx C k d) :
    callPrefixRun RPL E ctx C k { setCoins d k σ with oracle := Function.update d.oracle a w } =
      callPrefixRun RPL E ctx C k d :=
  callPrefixRun_setCoins_update_oracle_raw RPL E ctx C k d σ a w
    (fun h => ha (callPrefixRawReads_subset_allReads RPL E ctx C k d a h))

/-- Part 1(b), trace-level read bound: the prefix read count is at most the total reads
of the full simulated journal `simJournal RPL E ctx C d`. -/
theorem callPrefixRun_reads_length_le_simJournal
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) :
    (callPrefixRun RPL E ctx C k d).final.reads.length ≤
      readsFrom (entries (simJournal RPL E ctx C d)) (fun _ => true) := by
  unfold callPrefixRun
  rw [runFrom_reads_length]
  change 0 + _ ≤ _
  rw [Nat.zero_add]
  have hsplit := exec_split RPL E ctx C d k
  have hj : simJournal RPL E ctx C d =
      ((pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom d.oracle
        OracleState.empty).journal ++
      ((cont RPL E d k
        ((pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom d.oracle
          OracleState.empty).result).runFrom d.oracle
        ((pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom d.oracle
          OracleState.empty).final).journal := by
    unfold simJournal
    exact congrArg PRun.journal hsplit
  rw [hj, entries_append, readsFrom_append_local]
  exact Nat.le_add_right _ _

/-- Part 1(b), budget bound: given the final theorem's budget and read-envelope premises
(`Budgeted b`, `simSide ≤ S`, `verOrigin ≤ I`), the prefix read list (both all reads and raw
reads) has length `≤ b.work + S + I ≤ b.work + S + I + b.submissions * 1111 = Nr`. -/
theorem callPrefixRun_reads_length_le_budget
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (b : HonestCall.Budget) (S I k : Nat) (d : Draw Secrets Q A Seed)
    (hBudget : Budgeted b (entries (simJournal RPL E ctx C d)))
    (hReads : readsFrom (entries (simJournal RPL E ctx C d)) simSide ≤ S ∧
              readsFrom (entries (simJournal RPL E ctx C d)) verOrigin ≤ I) :
    (callPrefixAllReads RPL E ctx C k d).length ≤ b.work + S + I ∧
    (callPrefixAllReads RPL E ctx C k d).length ≤ b.work + S + I + b.submissions * 1111 ∧
    (callPrefixRawReads RPL E ctx C k d).length ≤ b.work + S + I ∧
    (callPrefixRawReads RPL E ctx C k d).length ≤ b.work + S + I + b.submissions * 1111 := by
  have hall : (callPrefixAllReads RPL E ctx C k d).length ≤ b.work + S + I := by
    unfold callPrefixAllReads
    rw [List.length_map]
    exact Nat.le_trans (callPrefixRun_reads_length_le_simJournal RPL E ctx C k d)
      (Nat.le_trans (readsFrom_all_le_split (entries (simJournal RPL E ctx C d)))
        (Nat.add_le_add (Nat.add_le_add hBudget.1 hReads.1) hReads.2))
  have hallNr : (callPrefixAllReads RPL E ctx C k d).length ≤ b.work + S + I + b.submissions * 1111 :=
    Nat.le_trans hall (Nat.le_add_right _ _)
  have hraw : (callPrefixRawReads RPL E ctx C k d).length ≤ b.work + S + I :=
    Nat.le_trans (callPrefixRawReads_length_le_allReads RPL E ctx C k d) hall
  exact ⟨hall, hallNr, hraw, Nat.le_trans hraw (Nat.le_add_right _ _)⟩

end RawOracleCausality

section JournalOracleCausality
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- Oracle causality for `journalBeforeCall` and `patchesBeforeCall` when call `k` is reached
and allowed (note: when call `k` is reached and disallowed, `journalBeforeCall k` scans past
call `k` and may depend on post-call reads, whereas `callPrefixRun` is always invariant). -/
theorem journalBeforeCall_oracle_agree_of_allowed
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C k d).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true)
    (H' : Bytes → State)
    (hag : ∀ q ∈ callPrefixRawReads RPL E ctx C k d, H' q = d.oracle q) :
    journalBeforeCall k (simJournal RPL E ctx C { d with oracle := H' }) =
      journalBeforeCall k (simJournal RPL E ctx C d) ∧
    patchesBeforeCall (simJournal RPL E ctx C { d with oracle := H' }) k =
      patchesBeforeCall (simJournal RPL E ctx C d) k := by
  have hpre := (callPrefixRun_oracle_agree_raw RPL E ctx C k d H' hag).1
  have hres' : (callPrefixRun RPL E ctx C k { d with oracle := H' }).result = .inr h := by
    rw [hpre, hres]
  have h1 := patchesBeforeCall_at_call_allowed RPL E ctx C k { d with oracle := H' } h hres' hal
  have h2 := patchesBeforeCall_at_call_allowed RPL E ctx C k d h hres hal
  exact ⟨by rw [h1.1, h2.1, hpre], by rw [h1.2, h2.2, hpre]⟩

/-- Joint coin + oracle causality for `journalBeforeCall` and `patchesBeforeCall` when call `k`
is reached and allowed. -/
theorem journalBeforeCall_setCoins_oracle_agree_of_allowed
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed) (σ : Seed × Seed)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C k d).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true)
    (H' : Bytes → State)
    (hag : ∀ q ∈ callPrefixRawReads RPL E ctx C k d, H' q = d.oracle q) :
    journalBeforeCall k (simJournal RPL E ctx C { setCoins d k σ with oracle := H' }) =
      journalBeforeCall k (simJournal RPL E ctx C d) ∧
    patchesBeforeCall (simJournal RPL E ctx C { setCoins d k σ with oracle := H' }) k =
      patchesBeforeCall (simJournal RPL E ctx C d) k := by
  have hj := journalBeforeCall_oracle_agree_of_allowed RPL E ctx C k d h hres hal H' hag
  refine ⟨?_, ?_⟩
  · change journalBeforeCall k (simJournal RPL E ctx C (setCoins { d with oracle := H' } k σ)) = _
    rw [journalBeforeCall_setCoins, hj.1]
  · change patchesBeforeCall (simJournal RPL E ctx C (setCoins { d with oracle := H' } k σ)) k = _
    rw [patchesBeforeCall_setCoins, hj.2]

end JournalOracleCausality

end AspisRR.Seam3.Generic

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Generic.callPrefixRun_oracle_agree_raw
#print axioms AspisRR.Seam3.Generic.callPrefixRun_oracle_agree_raw

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Generic.callPrefixRun_update_oracle_raw
#print axioms AspisRR.Seam3.Generic.callPrefixRun_update_oracle_raw

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Generic.callPrefixRun_reads_length_le_budget
#print axioms AspisRR.Seam3.Generic.callPrefixRun_reads_length_le_budget

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Generic.callPrefixRun_setCoins_oracle_agree_raw
#print axioms AspisRR.Seam3.Generic.callPrefixRun_setCoins_oracle_agree_raw

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Generic.journalBeforeCall_setCoins_oracle_agree_of_allowed
#print axioms AspisRR.Seam3.Generic.journalBeforeCall_setCoins_oracle_agree_of_allowed
