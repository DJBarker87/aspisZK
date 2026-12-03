import AspisRRMergeARoot
import AspisRRFixCSwap

/-! Generic seam lemmas between the soundness-lane interpreter (`simJournal`,
`patchesBeforeCall`, `progOf`) and one simulated call of ANY `ProgProvider`:
- (a) Call-start causality (`callPrefixRun_setCoins`, `journalBeforeCall_setCoins`,
  `patchesBeforeCall_setCoins`, `simJournal_at_shownByD`) → discharges `hOwnerCausal`
  and the journal/patch matching half of `hCallMatch`.
- (b) Patch count (`callPrefixRun_patches_length_le`, `patchesBeforeCall_length_le_of_shownByD`)
  → discharges `hPatchLen` (at `calls * P`).
- (c) Raw log (`simCall_unpatched_read_in_coupled`, `simCall_unpatched_read_in_progOf`,
  `subEvents_beforeCall_lt_of_installed_before_sub`, `progOf_zero_log_nil`) →
  discharges `hRawLog` whenever call `owner` starts before the `kSub`-th submission
  (which holds automatically for every patch hit by a submission under `subEvents ≤ kSub`),
  and witnesses that unguarded `hRawLog` fails at `kSub = 0` (or after `kSub` submissions).
- (d) Call-ordinal bound (`callsBelow_of_shownByD`) → discharges `hCallsBelow`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisRR.Seam.Generic
open HonestCall HonestCall.Rev2
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.RealAssemble AspisRR.RealKSBridge
open AspisRR.BlitzB2aW3 AspisRR.BlitzAll4 AspisRR.BlitzAll5 AspisRR.BlitzAll7
open AspisRR.SplitA AspisRR.MergeA AspisRR.FixC.Swap
open AspisRR.BlitzBoundary (mapProg mapEntry run_map table_map sub_map)
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisR1.OraclePortStoredExperimentC4

private abbrev Pub := AspisR1.RawCutProverCompiler.Public

/-! ### 0. Generic `Program` evaluation, `plift`, `install`, and prefix-exclusion helpers -/

section Helpers
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- Pure evaluation of an `HonestCall.Program` against oracle `O`, returning its
ordered read log and return value. -/
def progEval {R : Type} (O : Q → A) : HonestCall.Program Q A R → List (Q × A) × R
  | .done r => ([], r)
  | .ask q next =>
      let z := progEval O (next (O q))
      ((q, O q) :: z.1, z.2)

private theorem subEvents_append_local
    (l₁ l₂ : List (Entry Public Request Publication Q A Ctx)) :
    subEvents (l₁ ++ l₂) = subEvents l₁ + subEvents l₂ := by
  induction l₁ with
  | nil => simp [subEvents]
  | cons e rest ih =>
    cases e with
    | read _ _ _ => exact ih
    | event ev => simp only [List.cons_append, subEvents, ih, Nat.add_assoc]

private theorem runFrom_plift_result {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).result =
      (progEval (effective s.patches H) p).2 := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simpa only [plift, lift, embed, PTrace.runFrom, progEval] using
      ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }

private theorem runFrom_plift_patches {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).final.patches =
      s.patches := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simpa only [plift, lift, embed, PTrace.runFrom] using
      ih (effective s.patches H q) { s with reads := (q, o) :: s.reads }

private theorem runFrom_plift_read_pfTable {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    ∀ q a, (q, a) ∈ (progEval (effective s.patches H) p).1 →
      a = effective s.patches H q ∧
      (findPatch s.patches q = none →
        (q, H q) ∈ pfTable (marked ((plift (Public := Public) (Request := Request)
          (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal)) := by
  induction p generalizing s with
  | done r => intro q a h; cases h
  | ask q0 next ih =>
    intro q a hmem
    simp only [progEval, List.mem_cons, Prod.mk.injEq] at hmem
    cases hf : findPatch s.patches q0 with
    | none =>
      have heff : effective s.patches H q0 = H q0 := by simp [effective, hf]
      have hmark :
          marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (.ask q0 next)).runFrom H s).journal =
          (Entry.read o q0 (H q0), none) ::
            marked ((plift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) o (next (H q0))).runFrom H
              { s with reads := (q0, o) :: s.reads }).journal := by
        simp only [plift, lift, embed, PTrace.runFrom, hf, heff, List.nil_append]
        show (Entry.read o q0 (H q0), hitOwner _) :: _ = _
        rw [hitOwner_runFrom]
      have hpf :
          pfTable (marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (.ask q0 next)).runFrom H s).journal) =
          (q0, H q0) :: pfTable (marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (next (H q0))).runFrom H
            { s with reads := (q0, o) :: s.reads }).journal) := by
        rw [hmark]; rfl
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · exact ⟨rfl, fun _ => by rw [hpf]; exact List.mem_cons_self⟩
      · have hrec := ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } q a htail
        refine ⟨hrec.1, fun hnone => ?_⟩
        rw [heff] at hrec
        rw [hpf]
        exact List.mem_cons_of_mem _ (hrec.2 hnone)
    | some v =>
      have hmark :
          marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (.ask q0 next)).runFrom H s).journal =
          (Entry.read o q0 (effective s.patches H q0), some v.2) ::
            marked ((plift (Public := Public) (Request := Request)
              (Publication := Publication) (Ctx := Ctx) o (next (effective s.patches H q0))).runFrom H
              { s with reads := (q0, o) :: s.reads }).journal := by
        simp only [plift, lift, embed, PTrace.runFrom, hf, List.cons_append, List.nil_append]
        rfl
      have hpf :
          pfTable (marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (.ask q0 next)).runFrom H s).journal) =
          pfTable (marked ((plift (Public := Public) (Request := Request)
            (Publication := Publication) (Ctx := Ctx) o (next (effective s.patches H q0))).runFrom H
            { s with reads := (q0, o) :: s.reads }).journal) := by
        rw [hmark]; rfl
      rcases hmem with ⟨rfl, rfl⟩ | htail
      · exact ⟨rfl, fun hnone => by rw [hnone] at hf; cases hf⟩
      · have hrec := ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } q a htail
        refine ⟨hrec.1, fun hnone => ?_⟩
        rw [hpf]
        exact hrec.2 hnone

private theorem runFrom_plift_subEvents {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) :
    subEvents (entries ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal) = 0 := by
  induction p generalizing s with
  | done r => rfl
  | ask q next ih =>
    simp only [plift, lift, embed, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, entries_inl, subEvents]
      exact ih _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, entries_inl, entries_inr, subEvents]
      exact ih _ _

private theorem runFrom_plift_no_event {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) (ev : Event Public Request Publication Ctx) :
    .inl (.event ev) ∉ ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal := by
  induction p generalizing s with
  | done r => simp [plift, lift, embed, PTrace.runFrom]
  | ask q next ih =>
    simp only [plift, lift, embed, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _

private theorem runFrom_plift_no_patch {R : Type} (o : Origin) (p : HonestCall.Program Q A R)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((plift (Public := Public) (Request := Request)
      (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal := by
  induction p generalizing s with
  | done r => simp [plift, lift, embed, PTrace.runFrom, auxOf]
  | ask q0 next ih =>
    simp only [plift, lift, embed, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none =>
      simp only [hf, List.nil_append, auxOf]
      exact ih _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _

private theorem runFrom_embed_external_no_event
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    {R : Type} (o : Origin) (p : HonestCall.Program Q A R) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (ev : Event Public Request Publication Ctx) :
    .inl (.event ev) ∉ ((embed (external P o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done r => simp [external, embed, PTrace.runFrom]
  | ask q next ih =>
    simp only [external, embed, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _

private theorem runFrom_embed_external_no_patch
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    {R : Type} (o : Origin) (p : HonestCall.Program Q A R) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((embed (external P o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done r => simp [external, embed, PTrace.runFrom, auxOf]
  | ask q0 next ih =>
    simp only [external, embed, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none => simpa only [hf, List.nil_append, auxOf] using ih _ _ _ _
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _ _ _

private theorem install_mem_aux (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (k : Nat) (q : Q) (a : A) (out : PatchOutcome)
    (hmem : Aux.patch k q a out ∈ (install owner p s).2) :
    k = owner ∧ (q, a) ∈ p := by
  induction p generalizing s with
  | nil => simp [install] at hmem
  | cons qa rest ih =>
    rcases qa with ⟨q0, a0⟩
    simp only [install, List.mem_cons, Aux.patch.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl, _⟩ | htail
    · exact ⟨rfl, List.mem_cons_self⟩
    · obtain ⟨hk, hm⟩ := ih _ htail
      exact ⟨hk, List.mem_cons_of_mem _ hm⟩

private theorem hitOwner_install_append_inl (owner : Nat) (p : Patch Q A) (s : OracleState Q A)
    (e : Entry Public Request Publication Q A Ctx)
    (rest : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    hitOwner ((install owner p s).2.map Sum.inr ++ .inl e :: rest) = none := by
  cases p with
  | nil => rfl
  | cons qa rest' =>
    rcases qa with ⟨q0, a0⟩
    simp only [install, List.map_cons, List.cons_append, hitOwner]

private theorem mem_entries_iff_inl (J : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A))
    (e : Entry Public Request Publication Q A Ctx) :
    e ∈ entries J ↔ .inl e ∈ J := by
  induction J with
  | nil => simp [entries]
  | cons x J ih =>
    cases x with
    | inl e' => simp [entries, ih]
    | inr a => simp [entries, ih]

private theorem auxOf_map_inr_local (l : List (Aux Q A)) :
    auxOf (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (l.map Sum.inr) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [auxOf, ih]

private theorem entries_map_inr_local (l : List (Aux Q A)) :
    entries (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (l.map Sum.inr) = [] := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [entries, ih]

private theorem runFrom_preTrace_no_event
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) (ev : Event Public Request Publication Ctx)
    (h1 : ev ≠ .samplerStarts i) (h2 : ev ≠ .codeStarts i) :
    .inl (.event ev) ∉ ((preTrace RPL i c r x ss sc cc).runFrom H s).journal := by
  simp only [preTrace, PTrace.runFrom, runFrom_bind, List.mem_cons, List.mem_append,
    Sum.inl.injEq, Entry.event.injEq, not_or]
  refine ⟨h1, runFrom_plift_no_event _ _ _ _ _, h2, runFrom_plift_no_event _ _ _ _ _⟩

private theorem runFrom_preTrace_no_patch
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) (k : Nat) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((preTrace RPL i c r x ss sc cc).runFrom H s).journal := by
  simp only [preTrace, PTrace.runFrom, runFrom_bind, auxOf, auxOf_append, List.mem_append, not_or]
  exact ⟨runFrom_plift_no_patch _ _ _ _ _ _ _ _, runFrom_plift_no_patch _ _ _ _ _ _ _ _⟩

private theorem runFrom_preTrace_subEvents
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore) (sc cc : Seed)
    (H : Q → A) (s : OracleState Q A) :
    subEvents (entries ((preTrace RPL i c r x ss sc cc).runFrom H s).journal) = 0 := by
  simp only [preTrace, PTrace.runFrom, runFrom_bind, entries_inl, entries_append,
    subEvents, isSub, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
    subEvents_append_local, runFrom_plift_subEvents]

private theorem runFrom_pchecked_no_event
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (ev : Event Public Request Publication Ctx)
    (hreq : ev ≠ .request i r (RPL.base.publicOf d.family c r))
    (hchkT : ev ≠ .checked i (RPL.base.publicOf d.family c r) true)
    (hchkF : ev ≠ .checked i (RPL.base.publicOf d.family c r) false)
    (hsam : ev ≠ .samplerStarts i) (hcod : ev ≠ .codeStarts i) :
    .inl (.event ev) ∉ ((pcheckedCall RPL .simulated d i c r st ss).runFrom H s).journal := by
  simp only [pcheckedCall]
  split_ifs
  · rw [simPhaseCall_eq]
    simp only [PTrace.runFrom, runFrom_bind, List.mem_cons, List.mem_append,
      Sum.inl.injEq, Entry.event.injEq, List.not_mem_nil, or_false, not_or]
    refine ⟨hreq, hchkT, runFrom_preTrace_no_event RPL i _ _ _ _ _ _ H s ev hsam hcod, ?_⟩
    intro hm
    obtain ⟨_, _, hne⟩ := List.mem_map.mp hm
    cases hne
  · simp only [PTrace.runFrom, List.mem_cons, Sum.inl.injEq, Entry.event.injEq,
      List.not_mem_nil, or_false, not_or]
    exact ⟨hreq, hchkF⟩

private theorem runFrom_pchecked_no_patch
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (d : Draw Secrets Q A Seed) (i k : Nat) (hik : i ≠ k) (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (q : Q) (a : A) (out : PatchOutcome) :
    Aux.patch k q a out ∉ auxOf ((pcheckedCall RPL .simulated d i c r st ss).runFrom H s).journal := by
  simp only [pcheckedCall]
  split_ifs
  · simp only [PTrace.runFrom, runFrom_bind, simPhaseCall_eq, auxOf, auxOf_append,
      auxOf_map_inr_local, List.mem_append, List.not_mem_nil, or_false, not_or]
    refine ⟨runFrom_preTrace_no_patch RPL i _ _ _ _ _ _ H s k q a out, ?_⟩
    intro hm
    exact hik (install_mem_aux i _ _ k q a out hm).1.symm
  · simp [PTrace.runFrom, auxOf]

private theorem not_mem_samplerStarts_pre
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), i ≤ k →
      .inl (.event (.samplerStarts k)) ∉ ((pre RPL E d k C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro c st ss i j o s _; simp [pre, PTrace.runFrom]
  | ask q next ih =>
    intro c st ss i j o s hi
    simp only [pre, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi
  | call r deliver next ih =>
    intro c st ss i j o s hi
    by_cases hik : i = k
    · simp [pre, hik, PTrace.runFrom]
    · have hlt : i + 1 ≤ k := by omega
      simp only [pre, if_neg hik, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
        Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
      refine ⟨runFrom_pchecked_no_event RPL d i c r st ss H s (.samplerStarts k)
        (by simp) (by simp) (by simp) (by intro h; exact hik (Event.samplerStarts.inj h).symm) (by simp),
        ih _ _ _ _ _ _ _ _ hlt⟩
  | prove x w next ih =>
    intro c st ss i j o s hi
    simp only [pre, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi⟩
  | submit code next ih =>
    intro c st ss i j o s hi
    simp only [pre, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _,
      runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi
    simp only [pre, PTrace.runFrom, List.mem_cons, Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or]
    exact ih _ _ _ _ _ _ _ hi

private theorem not_mem_replyReturned_pre
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), i ≤ k →
      ∀ rep del, .inl (.event (.replyReturned k rep del)) ∉ ((pre RPL E d k C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro c st ss i j o s _ _ _; simp [pre, PTrace.runFrom]
  | ask q next ih =>
    intro c st ss i j o s hi rep del
    simp only [pre, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi rep del
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi rep del
  | call r deliver next ih =>
    intro c st ss i j o s hi rep del
    by_cases hik : i = k
    · simp [pre, hik, PTrace.runFrom]
    · have hlt : i + 1 ≤ k := by omega
      simp only [pre, if_neg hik, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
        Sum.inl.injEq, Entry.event.injEq, not_or]
      refine ⟨runFrom_pchecked_no_event RPL d i c r st ss H s (.replyReturned k rep del)
        (by simp) (by simp) (by simp) (by simp) (by simp),
        fun h => hik (Event.replyReturned.inj h).1.symm,
        ih _ _ _ _ _ _ _ _ hlt rep del⟩
  | prove x w next ih =>
    intro c st ss i j o s hi rep del
    simp only [pre, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi rep del⟩
  | submit code next ih =>
    intro c st ss i j o s hi rep del
    simp only [pre, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _,
      runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi rep del⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi rep del
    simp only [pre, PTrace.runFrom, List.mem_cons, Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or]
    exact ih _ _ _ _ _ _ _ hi rep del

private theorem not_mem_replyReturned_psched
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), k < i →
      ∀ rep del, .inl (.event (.replyReturned k rep del)) ∉
        ((pscheduled RPL E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro c st ss i j o s _ _ _; simp [pscheduled, PTrace.runFrom]
  | ask q next ih =>
    intro c st ss i j o s hi rep del
    simp only [pscheduled, PTrace.runFrom]
    cases hf : findPatch s.patches q with
    | none =>
      simp only [hf, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi rep del
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi rep del
  | call r deliver next ih =>
    intro c st ss i j o s hi rep del
    have hik : i ≠ k := by omega
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, not_or]
    refine ⟨runFrom_pchecked_no_event RPL d i c r st ss H s (.replyReturned k rep del)
      (by simp) (by simp) (by simp) (by simp) (by simp),
      fun h => hik (Event.replyReturned.inj h).1.symm,
      ih _ _ _ _ _ _ _ _ (by omega) rep del⟩
  | prove x w next ih =>
    intro c st ss i j o s hi rep del
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi rep del⟩
  | submit code next ih =>
    intro c st ss i j o s hi rep del
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, List.mem_append, List.mem_cons,
      Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or, not_or]
    exact ⟨runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _,
      runFrom_embed_external_no_event RPL.base _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi rep del⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi rep del
    simp only [pscheduled, PTrace.runFrom, List.mem_cons, Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or]
    exact ih _ _ _ _ _ _ _ hi rep del

private theorem not_mem_patch_pre
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), i ≤ k →
      ∀ q a out, Aux.patch k q a out ∉ auxOf ((pre RPL E d k C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro c st ss i j o s _ _ _ _; simp [pre, PTrace.runFrom, auxOf]
  | ask q0 next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none => simpa only [hf, List.nil_append, auxOf] using ih _ _ _ _ _ _ _ _ hi q a out
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi q a out
  | call r deliver next ih =>
    intro c st ss i j o s hi q a out
    by_cases hik : i = k
    · simp [pre, hik, PTrace.runFrom, auxOf]
    · have hlt : i + 1 ≤ k := by omega
      simp only [pre, if_neg hik, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
      exact ⟨runFrom_pchecked_no_patch RPL d i k hik c r st ss H s q a out, ih _ _ _ _ _ _ _ _ hlt q a out⟩
  | prove x w next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
    exact ⟨runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi q a out⟩
  | submit code next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
    exact ⟨runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _,
      runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi q a out⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi q a out
    simp only [pre, PTrace.runFrom, auxOf]
    exact ih _ _ _ _ _ _ _ hi q a out

private theorem not_mem_patch_psched
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (d : Draw Secrets Q A Seed) (k : Nat)
    (C : Campaign Public Witness Request Publication Q A Ctx) (H : Q → A) :
    ∀ c st ss i j o (s : OracleState Q A), k < i →
      ∀ q a out, Aux.patch k q a out ∉
        auxOf ((pscheduled RPL E (fun _ => .simulated) d C c st ss i j o).runFrom H s).journal := by
  induction C with
  | stop b => intro c st ss i j o s _ _ _ _; simp [pscheduled, PTrace.runFrom, auxOf]
  | ask q0 next ih =>
    intro c st ss i j o s hi q a out
    simp only [pscheduled, PTrace.runFrom]
    cases hf : findPatch s.patches q0 with
    | none => simpa only [hf, List.nil_append, auxOf] using ih _ _ _ _ _ _ _ _ hi q a out
    | some v =>
      simp only [hf, List.cons_append, List.nil_append, auxOf, List.mem_cons, reduceCtorEq, false_or]
      exact ih _ _ _ _ _ _ _ _ hi q a out
  | call r deliver next ih =>
    intro c st ss i j o s hi q a out
    have hik : i ≠ k := by omega
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
    exact ⟨runFrom_pchecked_no_patch RPL d i k hik c r st ss H s q a out, ih _ _ _ _ _ _ _ _ (by omega) q a out⟩
  | prove x w next ih =>
    intro c st ss i j o s hi q a out
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
    exact ⟨runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi q a out⟩
  | submit code next ih =>
    intro c st ss i j o s hi q a out
    simp only [pscheduled, runFrom_bind, PTrace.runFrom, auxOf, auxOf_append, List.mem_append, not_or]
    exact ⟨runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _,
      runFrom_embed_external_no_patch RPL.base _ _ _ _ _ _ _ _ _ _, ih _ _ _ _ _ _ _ _ hi q a out⟩
  | advance proposed next ih =>
    intro c st ss i j o s hi q a out
    simp only [pscheduled, PTrace.runFrom, auxOf]
    exact ih _ _ _ _ _ _ _ hi q a out

end Helpers

/-! ### 1. PART 1(a): Call-start causality (discharges `hOwnerCausal` and journal/patch part of `hCallMatch`) -/

section Causality
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]

/-- Exact simulated execution prefix strictly before call `k`. -/
def callPrefixRun
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) :=
  (pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty

/-- Replacing call `k`'s simulator coins leaves the entire prefix run before call `k`
(journal, oracle state, and campaign halt state `h.c, h.r, h.ss`) unchanged. -/
theorem callPrefixRun_setCoins
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed) (σ : Seed × Seed) :
    callPrefixRun RPL E ctx C k (setCoins d k σ) = callPrefixRun RPL E ctx C k d := by
  have ht := pre_congr RPL RPL rfl E (setCoins d k σ) d rfl rfl k
    (fun m hm => ⟨rfl, rfl, by simp [setCoins, hm], by simp [setCoins, hm]⟩)
    C ctx RPL.base.initial RPL.base.simInitial 0 0 0
  unfold callPrefixRun
  rw [ht]
  rfl

/-- Exact journal decomposition when call `k` is reached and allowed. -/
theorem simJournal_at_call_allowed
    (RPL : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (k : Nat) (d : Draw Secrets Q A Seed)
    (h : Halt Public Witness Request Publication Q A Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C k d).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true) :
    let z := callPrefixRun RPL E ctx C k d
    let x := RPL.base.publicOf d.family h.c h.r
    let zPre := (preTrace RPL k h.c h.r x h.ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom d.oracle z.final
    let ins := install k zPre.result.1.2 zPre.final
    let post := (pscheduled RPL E (fun _ => .simulated) d
      (h.next (if h.deliver then some zPre.result.1.1 else none)) h.c h.st zPre.result.2 (k + 1) h.j h.o).runFrom d.oracle ins.1
    simJournal RPL E ctx C d =
      z.journal ++
        [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))] ++
        zPre.journal ++
        ins.2.map Sum.inr ++
        [.inl (.event (.replyReturned k zPre.result.1.1 h.deliver))] ++
        post.journal := by
  unfold simJournal
  rw [exec_split RPL E ctx C d k]
  change (callPrefixRun RPL E ctx C k d).journal ++
    ((cont RPL E d k (callPrefixRun RPL E ctx C k d).result).runFrom d.oracle
      (callPrefixRun RPL E ctx C k d).final).journal = _
  rw [hres]
  dsimp only [cont]
  rw [call_shape RPL E d k h.r h.deliver h.next h.c h.st h.ss h.j h.o hal]
  rw [simPhaseCall_eq]
  simp only [PTrace.runFrom, runFrom_bind, List.cons_append, List.nil_append, List.append_assoc]

end Causality

/-! ### 1b. Bytes/State causality, `journalBeforeCall`, `patchesBeforeCall`, and `ShownByD` decomposition -/

section CausalityBS
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- When call `k` is reached and allowed, `journalBeforeCall k J` is `z.journal` followed by
the request/checked marks, and `patchesBeforeCall J k` equals `z.final.patches`. -/
theorem patchesBeforeCall_at_call_allowed
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C k d).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true) :
    let z := callPrefixRun RPL E ctx C k d
    let x := RPL.base.publicOf d.family h.c h.r
    journalBeforeCall k (simJournal RPL E ctx C d) =
      z.journal ++ [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))] ∧
    patchesBeforeCall (simJournal RPL E ctx C d) k = z.final.patches := by
  have hJ := simJournal_at_call_allowed RPL E ctx C k d h hres hal
  dsimp only at hJ ⊢
  set z := callPrefixRun RPL E ctx C k d
  set x := RPL.base.publicOf d.family h.c h.r
  set zPre := (preTrace RPL k h.c h.r x h.ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom d.oracle z.final
  have hzPreHead : ∃ tail, zPre.journal = .inl (.event (.samplerStarts k)) :: tail :=
    ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hzPreHead
  have hno : .inl (.event (.samplerStarts k)) ∉
      z.journal ++ [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))] := by
    simp only [List.mem_append, List.mem_cons, Sum.inl.injEq, Entry.event.injEq,
      reduceCtorEq, List.not_mem_nil, or_false, not_or]
    exact not_mem_samplerStarts_pre RPL E d k C d.oracle ctx RPL.base.initial RPL.base.simInitial
      0 0 0 OracleState.empty (Nat.zero_le k)
  have hJB : journalBeforeCall k (simJournal RPL E ctx C d) =
      z.journal ++ [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))] := by
    have hJ' : simJournal RPL E ctx C d =
        (z.journal ++ [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))]) ++
        .inl (.event (.samplerStarts k)) ::
          (tail ++ (install k zPre.result.1.2 zPre.final).2.map Sum.inr ++
            [.inl (.event (.replyReturned k zPre.result.1.1 h.deliver))] ++
            ((pscheduled RPL E (fun _ => .simulated) d
              (h.next (if h.deliver then some zPre.result.1.1 else none)) h.c h.st zPre.result.2
              (k + 1) h.j h.o).runFrom d.oracle (install k zPre.result.1.2 zPre.final).1).journal) := by
      rw [hJ, htail]
      simp only [List.append_assoc, List.cons_append]
    rw [hJ']
    exact journalBeforeCall_append k
      (z.journal ++ [.inl (.event (.request k h.r x)), .inl (.event (.checked k x true))]) _ hno
  refine ⟨hJB, ?_⟩
  unfold patchesBeforeCall
  rw [hJB, auxOf_append]
  simp only [auxOf, List.append_nil]
  exact patchesOfAuxAcc_runFrom d.oracle
    (pre RPL E d k C ctx RPL.base.initial RPL.base.simInitial 0 0 0) OracleState.empty

/-- Unconditional call-start causality: replacing call `k`'s simulator coins leaves
`journalBeforeCall k (simJournal ...)` unchanged. -/
theorem journalBeforeCall_setCoins
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed) (σ : Seed × Seed) :
    journalBeforeCall k (simJournal RPL E ctx C (setCoins d k σ)) =
      journalBeforeCall k (simJournal RPL E ctx C d) := by
  have hpre := callPrefixRun_setCoins RPL E ctx C k d σ
  cases hres : (callPrefixRun RPL E ctx C k d).result with
  | inl b =>
    have hres' : (callPrefixRun RPL E ctx C k (setCoins d k σ)).result = .inl b := by
      rw [hpre, hres]
    have hJ : simJournal RPL E ctx C (setCoins d k σ) = simJournal RPL E ctx C d := by
      unfold simJournal
      rw [exec_split RPL E ctx C (setCoins d k σ) k, exec_split RPL E ctx C d k]
      change (callPrefixRun RPL E ctx C k (setCoins d k σ)).journal ++
        ((cont RPL E (setCoins d k σ) k (callPrefixRun RPL E ctx C k (setCoins d k σ)).result).runFrom
          (setCoins d k σ).oracle (callPrefixRun RPL E ctx C k (setCoins d k σ)).final).journal =
        (callPrefixRun RPL E ctx C k d).journal ++
        ((cont RPL E d k (callPrefixRun RPL E ctx C k d).result).runFrom d.oracle
          (callPrefixRun RPL E ctx C k d).final).journal
      rw [hpre, hres]
      rfl
    rw [hJ]
  | inr h =>
    have hres' : (callPrefixRun RPL E ctx C k (setCoins d k σ)).result = .inr h := by
      rw [hpre, hres]
    cases hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) with
    | true =>
      rw [(patchesBeforeCall_at_call_allowed RPL E ctx C k (setCoins d k σ) h hres' hal).1,
        (patchesBeforeCall_at_call_allowed RPL E ctx C k d h hres hal).1, hpre]
      rfl
    | false =>
      have hJ : simJournal RPL E ctx C (setCoins d k σ) = simJournal RPL E ctx C d := by
        unfold simJournal
        rw [exec_split RPL E ctx C (setCoins d k σ) k, exec_split RPL E ctx C d k]
        change (callPrefixRun RPL E ctx C k (setCoins d k σ)).journal ++
          ((cont RPL E (setCoins d k σ) k (callPrefixRun RPL E ctx C k (setCoins d k σ)).result).runFrom
            (setCoins d k σ).oracle (callPrefixRun RPL E ctx C k (setCoins d k σ)).final).journal =
          (callPrefixRun RPL E ctx C k d).journal ++
          ((cont RPL E d k (callPrefixRun RPL E ctx C k d).result).runFrom d.oracle
            (callPrefixRun RPL E ctx C k d).final).journal
        rw [hpre, hres]
        dsimp only [cont, pscheduled, pcheckedCall]
        simp only [hal, Bool.false_eq_true, ↓reduceIte, PTrace.runFrom, runFrom_bind]
        have hps := psched_setCoins RPL E d k σ (h.next (if h.deliver then some none else none))
          h.c h.st h.ss (k + 1) h.j h.o (Nat.lt_succ_self k)
        change _ = _
        simp only [setCoins] at hps ⊢
        rw [hps]
      rw [hJ]

/-- Unconditional call-start causality for patches: `patchesBeforeCall J k` does not depend
on call `k`'s simulator coins. -/
theorem patchesBeforeCall_setCoins
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed) (σ : Seed × Seed) :
    patchesBeforeCall (simJournal RPL E ctx C (setCoins d k σ)) k =
      patchesBeforeCall (simJournal RPL E ctx C d) k := by
  unfold patchesBeforeCall
  rw [journalBeforeCall_setCoins]

/-- Master call-start decomposition at any delivered successful call `k` (`ShownByD J k`):
recovers the unique prefix halt state `h` (which depends only on `callPrefixRun`), proves
`allowed h.c h.r` and `h.deliver = true`, identifies `patchesBeforeCall J k = z.final.patches`,
gives the `progEval` sampler/code outputs at `effective z.final.patches d.oracle`, shows the
returned reply is `some pub`, and shows any `InstalledBy J k addr` comes from the code phase's
returned patch list. -/
theorem simJournal_at_shownByD
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (k : Nat) (d : Draw Secrets Bytes State Seed)
    (hshown : ShownByD (simJournal RPL E ctx C d) k) :
    let z := callPrefixRun RPL E ctx C k d
    ∃ h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore,
      z.result = .inr h ∧
      @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true ∧
      h.deliver = true ∧
      patchesBeforeCall (simJournal RPL E ctx C d) k = z.final.patches ∧
      let x := RPL.base.publicOf d.family h.c h.r
      let O := effective z.final.patches d.oracle
      let zS := progEval O (RPL.simulateP.sampler k h.c h.r x h.ss (d.simSamplerCoins k))
      let zC := progEval O (RPL.simulateP.code k h.c h.r x zS.2.1 zS.2.2 (d.simCodeCoins k))
      (∃ pub, zC.2.1.1 = some pub) ∧
      (∀ addr, InstalledBy (simJournal RPL E ctx C d) k addr → ∃ a, (addr, a) ∈ zC.2.1.2) := by
  obtain ⟨pub, hmemE⟩ := hshown
  have hmem : .inl (.event (.replyReturned k (some pub) true)) ∈ simJournal RPL E ctx C d :=
    (mem_entries_iff_inl _ _).mp hmemE
  have hnoPre := not_mem_replyReturned_pre RPL E d k C d.oracle ctx RPL.base.initial RPL.base.simInitial
    0 0 0 OracleState.empty (Nat.zero_le k) (some pub) true
  cases hres : (callPrefixRun RPL E ctx C k d).result with
  | inl b =>
    exfalso
    unfold simJournal at hmem
    rw [exec_split RPL E ctx C d k] at hmem
    change _ ∈ (callPrefixRun RPL E ctx C k d).journal ++
      ((cont RPL E d k (callPrefixRun RPL E ctx C k d).result).runFrom d.oracle
        (callPrefixRun RPL E ctx C k d).final).journal at hmem
    rw [hres] at hmem
    simp only [cont, PTrace.runFrom, List.append_nil] at hmem
    exact hnoPre hmem
  | inr h =>
    cases hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) with
    | false =>
      exfalso
      unfold simJournal at hmem
      rw [exec_split RPL E ctx C d k] at hmem
      change _ ∈ (callPrefixRun RPL E ctx C k d).journal ++
        ((cont RPL E d k (callPrefixRun RPL E ctx C k d).result).runFrom d.oracle
          (callPrefixRun RPL E ctx C k d).final).journal at hmem
      rw [hres] at hmem
      dsimp only [cont, pscheduled, pcheckedCall] at hmem
      simp only [hal, Bool.false_eq_true, ↓reduceIte, PTrace.runFrom, runFrom_bind,
        List.mem_append, List.mem_cons, Sum.inl.injEq, Entry.event.injEq, Event.replyReturned.injEq,
        reduceCtorEq, List.not_mem_nil, or_false, false_or, and_false, false_and] at hmem
      rcases hmem with h1 | h2
      · exact hnoPre h1
      · exact not_mem_replyReturned_psched RPL E d k _ d.oracle h.c h.st h.ss (k + 1) h.j h.o
          (callPrefixRun RPL E ctx C k d).final (Nat.lt_succ_self k) (some pub) true h2
    | true =>
      have hJ := simJournal_at_call_allowed RPL E ctx C k d h hres hal
      have hPB := (patchesBeforeCall_at_call_allowed RPL E ctx C k d h hres hal).2
      dsimp only at hJ hPB
      let z := callPrefixRun RPL E ctx C k d
      let x := RPL.base.publicOf d.family h.c h.r
      let zPre := (preTrace RPL k h.c h.r x h.ss (d.simSamplerCoins k) (d.simCodeCoins k)).runFrom d.oracle z.final
      have hPreRes :
          zPre.result =
            (progEval (effective z.final.patches d.oracle)
              (RPL.simulateP.code k h.c h.r x
                (progEval (effective z.final.patches d.oracle)
                  (RPL.simulateP.sampler k h.c h.r x h.ss (d.simSamplerCoins k))).2.1
                (progEval (effective z.final.patches d.oracle)
                  (RPL.simulateP.sampler k h.c h.r x h.ss (d.simSamplerCoins k))).2.2
                (d.simCodeCoins k))).2 := by
        simp only [zPre, preTrace, PTrace.runFrom, runFrom_bind]
        rw [runFrom_plift_result, runFrom_plift_patches, runFrom_plift_result]
      have hrep : zPre.result.1.1 = some pub ∧ h.deliver = true := by
        rw [hJ] at hmem
        simp only [List.mem_append, List.mem_cons, Sum.inl.injEq, Entry.event.injEq,
          reduceCtorEq, List.not_mem_nil, or_false, false_or] at hmem
        rcases hmem with ((((h1 | h2) | h3) | h4) | h5)
        · exact (hnoPre h1).elim
        · exact (runFrom_preTrace_no_event RPL k h.c h.r x h.ss _ _ d.oracle z.final
            (.replyReturned k (some pub) true) (by simp) (by simp) h2).elim
        · obtain ⟨_, _, hne⟩ := List.mem_map.mp h3
          cases hne
        · have hinj := Event.replyReturned.inj h4
          exact ⟨hinj.2.1.symm, hinj.2.2.symm⟩
        · exact (not_mem_replyReturned_psched RPL E d k _ d.oracle h.c h.st zPre.result.2
            (k + 1) h.j h.o (install k zPre.result.1.2 zPre.final).1
            (Nat.lt_succ_self k) (some pub) true h5).elim
      refine ⟨h, hres, hal, hrep.2, hPB, ⟨pub, (congrArg (fun u => u.1.1) hPreRes).symm.trans hrep.1⟩, ?_⟩
      intro addr ⟨a, haux⟩
      rw [hJ] at haux
      simp only [auxOf_append, auxOf, auxOf_map_inr_local, List.mem_append, List.not_mem_nil,
        or_false] at haux
      rcases haux with (((h1 | h2) | h3) | h4)
      · exact (not_mem_patch_pre RPL E d k C d.oracle ctx RPL.base.initial RPL.base.simInitial
          0 0 0 OracleState.empty (Nat.zero_le k) addr a .installed h1).elim
      · exact (runFrom_preTrace_no_patch RPL k h.c h.r x h.ss _ _ d.oracle z.final
          k addr a .installed h2).elim
      · refine ⟨a, ?_⟩
        have h2 := congrArg (fun u => u.1.2) hPreRes
        exact h2 ▸ (install_mem_aux k _ _ k addr a .installed h3).2
      · exact (not_mem_patch_psched RPL E d k _ d.oracle h.c h.st zPre.result.2
          (k + 1) h.j h.o (install k zPre.result.1.2 zPre.final).1
          (Nat.lt_succ_self k) addr a .installed h4).elim

end CausalityBS

/-! ### 2. PART 1(b): Patch count at the start of call `owner` (discharges `hPatchLen` at `calls * P`) -/

section PatchCount
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- Unconditional prefix patch bound: at the start of call `k ≤ calls`, the oracle state has
at most `k * P` (and hence at most `calls * P`) installed patches. -/
theorem callPrefixRun_patches_length_le
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (calls k P : Nat) (hk : k ≤ calls)
    (hcap : ProviderPatchCapBelow RPL calls P)
    (d : Draw Secrets Bytes State Seed) :
    (callPrefixRun RPL E ctx C k d).final.patches.length ≤ k * P ∧
    (callPrefixRun RPL E ctx C k d).final.patches.length ≤ calls * P := by
  have h1 : (callPrefixRun RPL E ctx C k d).final.patches.length ≤ k * P := by
    have haux := pre_patches_le_aux RPL E d calls k P hk hcap C d.oracle
      ctx RPL.base.initial RPL.base.simInitial 0 0 0 OracleState.empty (Nat.zero_le k)
    simpa [callPrefixRun, OracleState.empty] using haux
  exact ⟨h1, le_trans h1 (Nat.mul_le_mul_right P hk)⟩

/-- For any delivered successful call `owner` under `CallsBelow calls C` and
`ProviderPatchCapBelow RPL calls P`, `patchesBeforeCall J owner` has length `≤ owner * P ≤ calls * P`. -/
theorem patchesBeforeCall_length_le_of_shownByD
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (calls P : Nat) (hCalls : CallsBelow calls C)
    (hcap : ProviderPatchCapBelow RPL calls P)
    (d : Draw Secrets Bytes State Seed) (owner : Nat)
    (hshown : ShownByD (simJournal RPL E ctx C d) owner) :
    (patchesBeforeCall (simJournal RPL E ctx C d) owner).length ≤ owner * P ∧
    (patchesBeforeCall (simJournal RPL E ctx C d) owner).length ≤ calls * P := by
  have hlt : owner < calls := shownByD_lt_of_callsBelow RPL E ctx calls C hCalls d owner hshown
  obtain ⟨_, _, _, _, hPB, _, _⟩ := simJournal_at_shownByD RPL E ctx C owner d hshown
  rw [hPB]
  exact callPrefixRun_patches_length_le RPL E ctx C calls owner P (Nat.le_of_lt hlt) hcap d

end PatchCount

/-! ### 3. PART 1(c): Raw log embedding for simulator reads (discharges `hRawLog` under `< kSub`) -/

section RawLog
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

private theorem simCall_unpatched_read_pfTable
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (owner : Nat) (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C owner { d with oracle := H }).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true) :
    let dH := { d with oracle := H }
    let J := simJournal RPL E ctx C dH
    let z := callPrefixRun RPL E ctx C owner dH
    let x := RPL.base.publicOf d.family h.c h.r
    let zPre := (preTrace RPL owner h.c h.r x h.ss (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom H z.final
    let posEnd := (entries (journalBeforeCall owner J)).length + (entries zPre.journal).length
    let O := effective (patchesBeforeCall J owner) H
    let zS := progEval O (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))
    let zC := progEval O (RPL.simulateP.code owner h.c h.r x zS.2.1 zS.2.2 (d.simCodeCoins owner))
    (marked J).take posEnd = marked (journalBeforeCall owner J ++ zPre.journal) ∧
    subEvM ((marked J).take posEnd) = subEvents (entries (journalBeforeCall owner J)) ∧
    ∀ a v, ((a, v) ∈ zS.1 ∨ (a, v) ∈ zC.1) →
      findPatch (patchesBeforeCall J owner) a = none →
      v = H a ∧ (a, H a) ∈ pfTable ((marked J).take posEnd) := by
  dsimp only
  let dH : Draw Secrets Bytes State Seed := { d with oracle := H }
  let J := simJournal RPL E ctx C dH
  let z := callPrefixRun RPL E ctx C owner dH
  let x := RPL.base.publicOf d.family h.c h.r
  let zPre := (preTrace RPL owner h.c h.r x h.ss (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom H z.final
  have hJ := simJournal_at_call_allowed RPL E ctx C owner dH h hres hal
  have hPBpair := patchesBeforeCall_at_call_allowed RPL E ctx C owner dH h hres hal
  dsimp only at hJ hPBpair
  obtain ⟨hJB, hPB⟩ := hPBpair
  let ins := install owner zPre.result.1.2 zPre.final
  let post := (pscheduled RPL E (fun _ => .simulated) dH
    (h.next (if h.deliver then some zPre.result.1.1 else none)) h.c h.st zPre.result.2 (owner + 1) h.j h.o).runFrom H ins.1
  have hJeq : J = (journalBeforeCall owner J ++ zPre.journal) ++
      (ins.2.map Sum.inr ++ .inl (.event (.replyReturned owner zPre.result.1.1 h.deliver)) :: post.journal) := by
    change simJournal RPL E ctx C dH = _
    rw [hJ, hJB]
    dsimp only [dH, z, x, zPre, ins, post]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hhitTail : hitOwner (ins.2.map Sum.inr ++
      .inl (.event (.replyReturned owner zPre.result.1.1 h.deliver)) :: post.journal) = none :=
    hitOwner_install_append_inl owner zPre.result.1.2 zPre.final _ _
  have hM : marked J = marked (journalBeforeCall owner J ++ zPre.journal) ++
      marked (ins.2.map Sum.inr ++ .inl (.event (.replyReturned owner zPre.result.1.1 h.deliver)) :: post.journal) := by
    conv_lhs => rw [hJeq]
    exact marked_append _ _ hhitTail
  have hlen : (marked (journalBeforeCall owner J ++ zPre.journal)).length =
      (entries (journalBeforeCall owner J)).length + (entries zPre.journal).length := by
    have hf := congrArg List.length (marked_fst (journalBeforeCall owner J ++ zPre.journal))
    simp only [List.length_map, entries_append, List.length_append] at hf
    exact hf
  have htake : (marked J).take ((entries (journalBeforeCall owner J)).length + (entries zPre.journal).length) =
      marked (journalBeforeCall owner J ++ zPre.journal) := by
    rw [hM, ← hlen, List.take_left]
  have hsubEq : subEvM ((marked J).take ((entries (journalBeforeCall owner J)).length + (entries zPre.journal).length)) =
      subEvents (entries (journalBeforeCall owner J)) := by
    rw [htake, subEvM_eq, marked_fst, entries_append, subEvents_append_local,
      runFrom_preTrace_subEvents, Nat.add_zero]
  refine ⟨htake, hsubEq, ?_⟩
  intro a v hmem hnone
  have hnone' : findPatch z.final.patches a = none := by rw [← hPB]; exact hnone
  have hMsplit : marked (journalBeforeCall owner J ++ zPre.journal) =
      marked (journalBeforeCall owner J) ++ marked zPre.journal :=
    marked_append_run H (journalBeforeCall owner J) _ z.final
  let rS := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator owner .sampler)
    (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))).runFrom H z.final
  let rC := (plift (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
    (.simulator owner .code)
    (RPL.simulateP.code owner h.c h.r x rS.result.1 rS.result.2 (d.simCodeCoins owner))).runFrom H rS.final
  have hzPrePF :
      pfTable (marked zPre.journal) = pfTable (marked rS.journal) ++ pfTable (marked rC.journal) := by
    have hzEq : zPre.journal =
        .inl (.event (.samplerStarts owner)) :: (rS.journal ++ .inl (.event (.codeStarts owner)) :: rC.journal) := by
      simp only [zPre, rS, rC, preTrace, PTrace.runFrom, runFrom_bind]
    rw [hzEq]
    change pfTable ((Entry.event (.samplerStarts owner), _) :: marked (rS.journal ++ .inl (.event (.codeStarts owner)) :: rC.journal)) = _
    have hdrop1 : pfTable ((Entry.event (.samplerStarts owner), hitOwner (rS.journal ++ .inl (.event (.codeStarts owner)) :: rC.journal)) ::
        marked (rS.journal ++ .inl (.event (.codeStarts owner)) :: rC.journal)) =
        pfTable (marked (rS.journal ++ .inl (.event (.codeStarts owner)) :: rC.journal)) := rfl
    rw [hdrop1, marked_append_inl, pfTable_append]
    rfl
  rw [htake, hMsplit, pfTable_append, hzPrePF]
  rcases hmem with hS | hC
  · rw [hPB] at hS
    have hr := runFrom_plift_read_pfTable (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.simulator owner .sampler)
      (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner)) H z.final a v hS
    refine ⟨by rw [hr.1, effective, hnone'], List.mem_append_right _ (List.mem_append_left _ (hr.2 hnone'))⟩
  · rw [hPB] at hC
    have hrSres : rS.result =
        (progEval (effective z.final.patches H)
          (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))).2 :=
      runFrom_plift_result _ _ H z.final
    have hrSpat : rS.final.patches = z.final.patches :=
      runFrom_plift_patches _ _ H z.final
    have hC' : (a, v) ∈ (progEval (effective rS.final.patches H)
        (RPL.simulateP.code owner h.c h.r x rS.result.1 rS.result.2 (d.simCodeCoins owner))).1 := by
      rw [hrSpat, hrSres]; exact hC
    have hr := runFrom_plift_read_pfTable (Public := Pub) (Request := Request) (Publication := Publication) (Ctx := Ctx)
      (.simulator owner .code)
      (RPL.simulateP.code owner h.c h.r x rS.result.1 rS.result.2 (d.simCodeCoins owner)) H rS.final a v hC'
    have hnone'' : findPatch rS.final.patches a = none := by rw [hrSpat]; exact hnone'
    refine ⟨by rw [hr.1, effective, hnone''], List.mem_append_right _ (List.mem_append_right _ (hr.2 hnone''))⟩

/-- Unconditional raw-log embedding into the full coupled program log (no submission-cap
truncation): every unpatched simulator read `(a, H a)` of call `owner` lies in
`ctable ((coupledOf RPL E ctx C d).run E.verify H)`. -/
theorem simCall_unpatched_read_in_coupled
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (owner : Nat) (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C owner { d with oracle := H }).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true) :
    let dH := { d with oracle := H }
    let J := simJournal RPL E ctx C dH
    let x := RPL.base.publicOf d.family h.c h.r
    let O := effective (patchesBeforeCall J owner) H
    let zS := progEval O (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))
    let zC := progEval O (RPL.simulateP.code owner h.c h.r x zS.2.1 zS.2.2 (d.simCodeCoins owner))
    ∀ a v, ((a, v) ∈ zS.1 ∨ (a, v) ∈ zC.1) →
      findPatch (patchesBeforeCall J owner) a = none →
      v = H a ∧ (a, H a) ∈ ctable ((coupledOf RPL E ctx C d).run E.verify H) := by
  dsimp only
  have hpfAll := simCall_unpatched_read_pfTable RPL E ctx C owner d H h hres hal
  dsimp only at hpfAll
  obtain ⟨_, _, hpf⟩ := hpfAll
  intro a v hmem hnone
  obtain ⟨hv, ha⟩ := hpf a v hmem hnone
  refine ⟨hv, ?_⟩
  let dH : Draw Secrets Bytes State Seed := { d with oracle := H }
  let z := callPrefixRun RPL E ctx C owner dH
  let zPre := (preTrace RPL owner h.c h.r (RPL.base.publicOf d.family h.c h.r) h.ss
    (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom H z.final
  let posEnd := (entries (journalBeforeCall owner (simJournal RPL E ctx C dH))).length + (entries zPre.journal).length
  have hprefix : (cjour emitC ((marked (simJournal RPL E ctx C dH)).take posEnd) [] []).1.IsPrefix
      ((coupledOf RPL E ctx C dH).run E.verify H) := by
    change _ <+: ((coupledOf RPL E ctx C dH).run E.verify dH.oracle)
    rw [coupled_log]
    exact cjour_take_prefix (marked (simJournal RPL E ctx C dH)) posEnd [] []
  rw [coupledOf_oracle] at hprefix
  have hsub : (pfTable ((marked (simJournal RPL E ctx C dH)).take posEnd)).Sublist
      (ctable ((coupledOf RPL E ctx C d).run E.verify H)) :=
    (raw_cjour_sublist _ [] []).trans (by
      obtain ⟨tail, ht⟩ := hprefix
      rw [← ht, ctable_append]
      exact List.sublist_append_left _ _)
  exact hsub.subset ha

/-- Raw-log embedding into the `kSub`-truncated KS lane log `(eval H (progOf ...)).1`:
holds whenever call `owner` starts before the `kSub`-th submission
(`subEvents (entries (journalBeforeCall owner J)) < kSub`). -/
theorem simCall_unpatched_read_in_progOf
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (toIn : Publication → Input) (hver : ∀ p, E.verify p = verifyI D (toIn p))
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (pad : Input) (kSub owner : Nat) (d : Draw Secrets Bytes State Seed) (H : Bytes → State)
    (h : Halt Pub Witness Request Publication Bytes State Ctx Store SimStore)
    (hres : (callPrefixRun RPL E ctx C owner { d with oracle := H }).result = .inr h)
    (hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) = true)
    (hsub : subEvents (entries (journalBeforeCall owner (simJournal RPL E ctx C { d with oracle := H }))) < kSub) :
    let dH := { d with oracle := H }
    let J := simJournal RPL E ctx C dH
    let x := RPL.base.publicOf d.family h.c h.r
    let O := effective (patchesBeforeCall J owner) H
    let zS := progEval O (RPL.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))
    let zC := progEval O (RPL.simulateP.code owner h.c h.r x zS.2.1 zS.2.2 (d.simCodeCoins owner))
    ∀ a v, ((a, v) ∈ zS.1 ∨ (a, v) ∈ zC.1) →
      findPatch (patchesBeforeCall J owner) a = none →
      v = H a ∧ (a, H a) ∈ (eval H (progOf RPL E ctx D toIn C pad kSub d)).1 := by
  dsimp only
  have hpfAll := simCall_unpatched_read_pfTable RPL E ctx C owner d H h hres hal
  dsimp only at hpfAll
  obtain ⟨_, hsubEq, hpf⟩ := hpfAll
  intro a v hmem hnone
  obtain ⟨hv, ha⟩ := hpf a v hmem hnone
  refine ⟨hv, ?_⟩
  let dH : Draw Secrets Bytes State Seed := { d with oracle := H }
  let z := callPrefixRun RPL E ctx C owner dH
  let zPre := (preTrace RPL owner h.c h.r (RPL.base.publicOf d.family h.c h.r) h.ss
    (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom H z.final
  let posEnd := (entries (journalBeforeCall owner (simJournal RPL E ctx C dH))).length + (entries zPre.journal).length
  let M := marked (simJournal RPL E ctx C dH)
  have hprefix : (cjour emitC (M.take posEnd) [] []).1.IsPrefix
      ((coupledOf RPL E ctx C dH).run E.verify H) := by
    change _ <+: ((coupledOf RPL E ctx C dH).run E.verify dH.oracle)
    rw [coupled_log]
    exact cjour_take_prefix M posEnd [] []
  have hmap := run_map toIn E.verify (verifyI D) hver H (coupledOf RPL E ctx C dH)
  have hprefix' : ((cjour emitC (M.take posEnd) [] []).1.map (mapEntry toIn)).IsPrefix
      ((mapProg toIn (coupledOf RPL E ctx C dH)).run (verifyI D) H) := by
    rw [hmap]
    exact hprefix.map _
  have hsmall : subCount (cjour emitC (M.take posEnd) [] []).1 < kSub :=
    lt_of_le_of_lt (cjour_sub _ [] []) (by rw [hsubEq]; exact hsub)
  have hsmall' : subCount ((cjour emitC (M.take posEnd) [] []).1.map (mapEntry toIn)) < kSub := by
    rw [sub_map]; exact hsmall
  have htr := (ks_prefix_transport D pad _ H kSub _ hprefix' hsmall').sublist
  rw [table_map, coupledOf_oracle] at htr
  exact ((raw_cjour_sublist _ [] []).trans htr).subset ha

private theorem journalBeforeCall_append_mem
    (owner : Nat) (pre post : JLogP Publication Request Ctx)
    (hmem : .inl (.event (.samplerStarts owner)) ∈ pre) :
    journalBeforeCall owner (pre ++ post) = journalBeforeCall owner pre := by
  induction pre with
  | nil => cases hmem
  | cons x rest ih =>
    cases x with
    | inr a =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
      simp only [List.cons_append, journalBeforeCall, ih hmem]
    | inl e =>
      cases e with
      | read o q a =>
        simp only [List.mem_cons, Sum.inl.injEq, reduceCtorEq, false_or] at hmem
        simp only [List.cons_append, journalBeforeCall, ih hmem]
      | event ev =>
        cases ev with
        | samplerStarts k =>
          by_cases hk : k = owner
          · simp [List.cons_append, journalBeforeCall, hk]
          · simp only [List.mem_cons, Sum.inl.injEq, Entry.event.injEq,
              Event.samplerStarts.injEq] at hmem
            have hrest : .inl (.event (.samplerStarts owner)) ∈ rest :=
              hmem.resolve_left (Ne.symm hk)
            simp only [List.cons_append, journalBeforeCall, if_neg hk, ih hrest]
        | _ =>
          simp only [List.mem_cons, Sum.inl.injEq, Entry.event.injEq, reduceCtorEq, false_or] at hmem
          simp only [List.cons_append, journalBeforeCall, ih hmem]

private theorem subEvents_journalBeforeCall_le
    (owner : Nat) (J : JLogP Publication Request Ctx) :
    subEvents (entries (journalBeforeCall owner J)) ≤ subEvents (entries J) := by
  induction J with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    cases x with
    | inr a => simpa [journalBeforeCall, entries] using ih
    | inl e =>
      cases e with
      | read o q a => simpa [journalBeforeCall, entries, subEvents] using ih
      | event ev =>
        cases ev with
        | samplerStarts k =>
          by_cases hk : k = owner
          · simp [journalBeforeCall, hk, entries, subEvents]
          · simp only [journalBeforeCall, if_neg hk, entries, subEvents]
            exact Nat.add_le_add_left ih _
        | _ =>
          simp only [journalBeforeCall, entries, subEvents]
          exact Nat.add_le_add_left ih _

/-- Whenever `subEvents (entries J) ≤ kSub` and call `owner` installed a patch in the
prefix `pre` strictly before a `.submitted` event, call `owner` automatically satisfies
`subEvents (entries (journalBeforeCall owner J)) < kSub`. -/
theorem subEvents_beforeCall_lt_of_installed_before_sub
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (kSub owner : Nat) (d : Draw Secrets Bytes State Seed)
    (pre post : JLogP Publication Request Ctx) (j : Nat) (pub : Publication) (v : Bool)
    (hJeq : simJournal RPL E ctx C d = pre ++ .inl (.event (.submitted j pub v)) :: post)
    (hbud : subEvents (entries (simJournal RPL E ctx C d)) ≤ kSub)
    (q : Bytes) (a : State) (hinst : Aux.patch owner q a .installed ∈ auxOf pre) :
    subEvents (entries (journalBeforeCall owner (simJournal RPL E ctx C d))) < kSub := by
  have hnoPre : Aux.patch owner q a .installed ∉ auxOf (callPrefixRun RPL E ctx C owner d).journal :=
    not_mem_patch_pre RPL E d owner C d.oracle ctx RPL.base.initial RPL.base.simInitial
      0 0 0 OracleState.empty (Nat.zero_le owner) q a .installed
  have hmemAuxJ : Aux.patch owner q a .installed ∈ auxOf (simJournal RPL E ctx C d) := by
    rw [hJeq, auxOf_append]
    exact List.mem_append_left _ hinst
  -- Since `Aux.patch owner q a .installed ∈ auxOf J`, call `owner` must be reached and allowed.
  have hsplit : ∃ before after,
      simJournal RPL E ctx C d = before ++ .inl (.event (.samplerStarts owner)) :: after ∧
      Aux.patch owner q a .installed ∉ auxOf before := by
    cases hres : (callPrefixRun RPL E ctx C owner d).result with
    | inl b =>
      exfalso
      unfold simJournal at hmemAuxJ
      rw [exec_split RPL E ctx C d owner] at hmemAuxJ
      change _ ∈ auxOf ((callPrefixRun RPL E ctx C owner d).journal ++
        ((cont RPL E d owner (callPrefixRun RPL E ctx C owner d).result).runFrom d.oracle
          (callPrefixRun RPL E ctx C owner d).final).journal) at hmemAuxJ
      rw [hres] at hmemAuxJ
      simp only [cont, PTrace.runFrom, List.append_nil] at hmemAuxJ
      exact hnoPre hmemAuxJ
    | inr h =>
      cases hal : @decide (RPL.base.allowed h.c h.r) (RPL.base.allowedDecidable h.c h.r) with
      | false =>
        exfalso
        unfold simJournal at hmemAuxJ
        rw [exec_split RPL E ctx C d owner] at hmemAuxJ
        change _ ∈ auxOf ((callPrefixRun RPL E ctx C owner d).journal ++
          ((cont RPL E d owner (callPrefixRun RPL E ctx C owner d).result).runFrom d.oracle
            (callPrefixRun RPL E ctx C owner d).final).journal) at hmemAuxJ
        rw [hres] at hmemAuxJ
        dsimp only [cont, pscheduled, pcheckedCall] at hmemAuxJ
        simp only [hal, Bool.false_eq_true, ↓reduceIte, PTrace.runFrom, runFrom_bind,
          auxOf_append, auxOf, List.mem_append, List.not_mem_nil, or_false, false_or] at hmemAuxJ
        rcases hmemAuxJ with h1 | h2
        · exact hnoPre h1
        · exact not_mem_patch_psched RPL E d owner _ d.oracle h.c h.st h.ss (owner + 1) h.j h.o
            (callPrefixRun RPL E ctx C owner d).final (Nat.lt_succ_self owner) q a .installed h2
      | true =>
        have hJ := simJournal_at_call_allowed RPL E ctx C owner d h hres hal
        dsimp only at hJ
        let z := callPrefixRun RPL E ctx C owner d
        let x := RPL.base.publicOf d.family h.c h.r
        let zPre := (preTrace RPL owner h.c h.r x h.ss (d.simSamplerCoins owner) (d.simCodeCoins owner)).runFrom d.oracle z.final
        have hzPreHead : ∃ tail, zPre.journal = .inl (.event (.samplerStarts owner)) :: tail := ⟨_, rfl⟩
        obtain ⟨tail, htail⟩ := hzPreHead
        refine ⟨z.journal ++ [.inl (.event (.request owner h.r x)), .inl (.event (.checked owner x true))],
          tail ++ (install owner zPre.result.1.2 zPre.final).2.map Sum.inr ++
            [.inl (.event (.replyReturned owner zPre.result.1.1 h.deliver))] ++
            ((pscheduled RPL E (fun _ => .simulated) d
              (h.next (if h.deliver then some zPre.result.1.1 else none)) h.c h.st zPre.result.2
              (owner + 1) h.j h.o).runFrom d.oracle (install owner zPre.result.1.2 zPre.final).1).journal,
          ?_, ?_⟩
        · dsimp only [z, x, zPre] at htail ⊢
          rw [hJ, htail]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        · simpa [auxOf_append, auxOf] using hnoPre
  obtain ⟨before, after, hJbefore, hnoBefore⟩ := hsplit
  have hsamPre : .inl (.event (.samplerStarts owner)) ∈ pre := by
    have heq : pre ++ .inl (.event (.submitted j pub v)) :: post =
        before ++ .inl (.event (.samplerStarts owner)) :: after := hJeq.symm.trans hJbefore
    rcases List.append_eq_append_iff.mp heq with ⟨u, hbefEq, _⟩ | ⟨u, hpreEq, htail⟩
    · rw [hbefEq, auxOf_append] at hnoBefore
      exact (hnoBefore (List.mem_append_left _ hinst)).elim
    · cases u with
      | nil =>
        rw [List.append_nil] at hpreEq
        rw [hpreEq] at hinst
        exact (hnoBefore hinst).elim
      | cons y u' =>
        simp only [List.cons_append, List.cons.injEq] at htail
        rw [hpreEq, htail.1]
        exact List.mem_append_right _ List.mem_cons_self
  have hJB : journalBeforeCall owner (simJournal RPL E ctx C d) = journalBeforeCall owner pre := by
    rw [hJeq]
    exact journalBeforeCall_append_mem owner pre _ hsamPre
  have hsubPre : subEvents (entries pre) + 1 ≤ kSub := by
    rw [hJeq, entries_append, entries_inl, subEvents_append_local, subEvents] at hbud
    simp only [isSub, ↓reduceIte] at hbud
    omega
  have hle := subEvents_journalBeforeCall_le owner pre
  rw [hJB]
  omega

/-- Exact counterexample witness to unguarded `hRawLog`: at `kSub = 0`, `progOf` emits the
empty raw log `[]` (even if a delivered call `0` executes and reads the oracle). -/
theorem progOf_zero_log_nil
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (D : Decoder) (toIn : Publication → Input)
    (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (pad : Input) (d : Draw Secrets Bytes State Seed) (H : Bytes → State) :
    (eval H (progOf RPL E ctx D toIn C pad 0 d)).1 = [] := by
  rfl

end RawLog

/-! ### 4. PART 1(d): `CallsBelow` gives `owner < calls` (discharges `hCallsBelow`) -/

section CallsBelowSec
variable {Publication Secrets Witness Request Ctx Store SimStore Seed Sample SimSample : Type}

/-- Every delivered successful call ordinal in `simJournal` lies strictly below `calls`. -/
theorem callsBelow_of_shownByD
    (RPL : ProgProvider Secrets Pub Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
    (E : Environment Pub Witness Publication Bytes State Ctx Seed) (ctx : Ctx)
    (calls : Nat) (C : Campaign Pub Witness Request Publication Bytes State Ctx)
    (hCalls : CallsBelow calls C) :
    ∀ d owner, ShownByD (simJournal RPL E ctx C d) owner → owner < calls :=
  fun d owner hshown => shownByD_lt_of_callsBelow RPL E ctx calls C hCalls d owner hshown

end CallsBelowSec

end AspisRR.Seam.Generic

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.callPrefixRun_setCoins
#print axioms AspisRR.Seam.Generic.callPrefixRun_setCoins

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.journalBeforeCall_setCoins
#print axioms AspisRR.Seam.Generic.journalBeforeCall_setCoins

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.patchesBeforeCall_setCoins
#print axioms AspisRR.Seam.Generic.patchesBeforeCall_setCoins

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.simJournal_at_shownByD
#print axioms AspisRR.Seam.Generic.simJournal_at_shownByD

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.callPrefixRun_patches_length_le
#print axioms AspisRR.Seam.Generic.callPrefixRun_patches_length_le

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.patchesBeforeCall_length_le_of_shownByD
#print axioms AspisRR.Seam.Generic.patchesBeforeCall_length_le_of_shownByD

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.simCall_unpatched_read_in_coupled
#print axioms AspisRR.Seam.Generic.simCall_unpatched_read_in_coupled

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.simCall_unpatched_read_in_progOf
#print axioms AspisRR.Seam.Generic.simCall_unpatched_read_in_progOf

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.subEvents_beforeCall_lt_of_installed_before_sub
#print axioms AspisRR.Seam.Generic.subEvents_beforeCall_lt_of_installed_before_sub

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.progOf_zero_log_nil
#print axioms AspisRR.Seam.Generic.progOf_zero_log_nil

set_option pp.maxSteps 20 in
#check @AspisRR.Seam.Generic.callsBelow_of_shownByD
#print axioms AspisRR.Seam.Generic.callsBelow_of_shownByD
