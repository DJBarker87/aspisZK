import RplHiddenWLockstep

/-! Prefix lockstep and call-`k` bridge for withheld calls of `ManySpend.Rpl.provider` (JOB gm-hidden2):
Connects `HiddenReadWithheldAt k` (at `i = 0`) through the prefix `i < k` and call `k` itself
to `suffix_lockstep` (`i > k`), proving `hiddenReadWithheldAt_implies_cleanHit`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
namespace ManySpend.RplHiddenW
open Classical
open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.RplCoupling
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

/-! ### 1. Generic helpers for `runCleanCap`, `install`, `replyReturned`, and `patchedRead` -/

theorem runCleanCap_callKInfo_props (cap : Nat) (H : Bytes → State)
    (t : CleanTrace) (s : OracleState Bytes State) (prevPatched : List Bytes)
    (hprev : ∀ e ∈ s.patches, e.1 ∈ prevPatched)
    {x : AspisRR.Public} {ss_k : WalletStore} {s_k : OracleState Bytes State} {dig_k : State}
    (hinfo : (runCleanCap cap H t s).callKInfo = some (x, ss_k, s_k, dig_k)) :
    (∀ e ∈ s_k.patches, e.1 ∈ prevPatched ∨ e.1 ∈ (runCleanCap cap H t s).patched) ∧
    x.pubBytes ∈ (runCleanCap cap H t s).reads ∧
    dig_k = effective s_k.patches H x.pubBytes := by
  induction t generalizing cap s prevPatched with
  | done => cases cap <;> simp [runCleanCap] at hinfo
  | read o q next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      obtain ⟨hp, hr, hd⟩ := ih (effective s.patches H q) cap { s with reads := (q, o) :: s.reads } prevPatched hprev hinfo
      exact ⟨hp, List.mem_cons_of_mem q hr, hd⟩
  | program owner p next ih =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap] at hinfo ⊢
      have hprev' : ∀ e ∈ (install owner p s).1.patches, e.1 ∈ p.map Prod.fst ++ prevPatched := by
        intro e he
        rcases install_patches_subset owner p s e he with h1 | h2
        · exact List.mem_append_right _ (hprev e h1)
        · exact List.mem_append_left _ h2
      obtain ⟨hp, hr, hd⟩ := ih (cap + 1) (install owner p s).1 (p.map Prod.fst ++ prevPatched) hprev' hinfo
      refine ⟨fun e he => ?_, hr, hd⟩
      rcases hp e he with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact Or.inr (List.mem_append_left _ h1a)
        · exact Or.inl h1b
      · exact Or.inr (List.mem_append_right _ h2)
  | withheldCall x0 ss0 next _ =>
    cases cap with
    | zero => simp [runCleanCap] at hinfo
    | succ cap =>
      simp only [runCleanCap, Option.some.injEq, Prod.mk.injEq] at hinfo ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinfo
      exact ⟨fun e he => Or.inl (hprev e he), List.mem_cons_self, rfl⟩

theorem install_reads_eq {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) :
    (install owner p s).1.reads = s.reads := by
  induction p generalizing s with
  | nil => rfl
  | cons hd rest ih =>
    simp only [install]
    rw [ih]
    cases classify s hd.1 <;> rfl

theorem findPatch_install_of_not_mem {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) (q : Q)
    (hnot : ∀ e ∈ p, e.1 ≠ q) :
    findPatch (install owner p s).1.patches q = findPatch s.patches q := by
  induction p generalizing s with
  | nil => rfl
  | cons hd rest ih =>
    simp only [install]
    rw [ih _ (fun e he => hnot e (List.mem_cons_of_mem hd he))]
    have hne : hd.1 ≠ q := hnot hd List.mem_cons_self
    cases classify s hd.1 <;> simp [findPatch, hne]

theorem install_patches_owner {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) (e : Q × A × Nat) :
    e ∈ (install owner p s).1.patches → e ∈ s.patches ∨ e.2.2 = owner := by
  induction p generalizing s with
  | nil => intro he; exact Or.inl he
  | cons hd rest ih =>
    intro he
    simp only [install] at he
    rcases ih _ he with hA | hB
    · cases hc : classify s hd.1 <;> simp only [hc] at hA
      · rcases List.mem_cons.mp hA with rfl | hs0
        · exact Or.inr rfl
        · exact Or.inl hs0
      · exact Or.inl hA
      · exact Or.inl hA
    · exact Or.inr hB

theorem plift_no_replyReturned {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (s : OracleState Bytes State)
    (k : Nat) (r : Option Publication) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal := by
  induction p generalizing s with
  | done v => simp [plift, lift, embed, PTrace.runFrom, entries_nil]
  | ask q0 next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1, entries_runFrom_read, List.mem_cons]
    rintro (h | h)
    · cases h
    · exact ih _ _ h

theorem findPatch_mem_patches {Q A : Type} [DecidableEq Q]
    (ps : List (Q × A × Nat)) (q : Q) (pt : A × Nat)
    (hfp : findPatch ps q = some pt) : (q, pt.1, pt.2) ∈ ps := by
  induction ps with
  | nil => simp [findPatch] at hfp
  | cons hd tl ih =>
    simp only [findPatch] at hfp
    by_cases heq : hd.1 = q
    · simp only [heq, ite_true, Option.some.injEq] at hfp
      rcases hd with ⟨hq, ha, ho⟩
      subst heq; cases hfp; exact List.mem_cons_self
    · simp only [heq, ite_false] at hfp
      exact List.mem_cons_of_mem hd (ih hfp)

theorem plift_no_patchedRead_of_ne {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (s : OracleState Bytes State)
    (k : Nat) (hs : ∀ e ∈ s.patches, e.2.2 ≠ k) :
    ∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal := by
  induction p generalizing s with
  | done v => intro _ _ hm; simp [plift, lift, embed, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    intro o' q hm
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1] at hm
    simp only [PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact hs (q0, pt.1, pt.2) (findPatch_mem_patches s.patches q0 pt hfp) rfl
    · exact ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } hs o' q hrest

theorem plift_clean_exact {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R)
    (cont : R → CleanTrace) (s : OracleState Bytes State) (cap : Nat)
    (hcap : totalReads (entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal) ≤ cap) :
    let r := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s
    ∃ cap',
      cap' + totalReads (entries r.journal) = cap ∧
      (runCleanCap cap H (liftProgClean o p cont) s).callKInfo =
        (runCleanCap cap' H (cont r.result) r.final).callKInfo ∧
      ∀ q ∈ forbiddenList (runCleanCap cap' H (cont r.result) r.final),
        q ∈ forbiddenList (runCleanCap cap H (liftProgClean o p cont) s) := by
  induction p generalizing s cap with
  | done v =>
    simp only [plift, lift, embed, PTrace.runFrom, entries_nil, totalReads, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨cap, rfl, rfl, fun _ h => h⟩
  | ask q0 next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1] at hcap ⊢
    rw [entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      have hcap' : totalReads (entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
          o (next (effective s.patches H q0))).runFrom H { s with reads := (q0, o) :: s.reads }).journal) ≤ cap := by
        omega
      obtain ⟨cap', hsum, hinfo, hsub⟩ := ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } cap hcap'
      refine ⟨cap', ?_, ?_, ?_⟩
      · rw [entries_runFrom_read, totalReads_cons_read]; omega
      · simp only [liftProgClean, runCleanCap, PTrace.runFrom]
        exact hinfo
      · intro q hq
        simp only [liftProgClean, runCleanCap, PTrace.runFrom, forbiddenList]
        rw [List.cons_append]
        exact List.mem_cons_of_mem q0 (hsub q hq)

section PrefixLockstep

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (ready : AspisRR.Public → Nat → Fin 16 → Bool)
    (family : Nat → Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)

set_option hygiene false in
local notation "RPL_inst" =>
  ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant
    (fun x _ => ready x) family policy familyTyped familyValid allocation initial simInitial cost charges exposed

theorem ext_no_replyReturned {R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (st ss : WalletStore)
    (s : OracleState Bytes State) (k : Nat) (r : Option Wire) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((embed (external (RPL_inst).base o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done v => simp [external, embed, PTrace.runFrom, entries_nil]
  | ask q0 next ih =>
    have h1 : embed (external (RPL_inst).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_inst).base o (next a)
          (observeRead q0 a st) (observeRead q0 a ss))) := rfl
    rw [h1, entries_runFrom_read, List.mem_cons]
    rintro (h | h)
    · cases h
    · exact ih _ _ _ _ h

theorem ext_no_patchedRead_of_ne {R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (st ss : WalletStore)
    (s : OracleState Bytes State) (k : Nat) (hs : ∀ e ∈ s.patches, e.2.2 ≠ k) :
    (∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((embed (external (RPL_inst).base o p st ss)).runFrom H s).journal) ∧
    (∀ e ∈ ((embed (external (RPL_inst).base o p st ss)).runFrom H s).final.patches, e.2.2 ≠ k) := by
  induction p generalizing st ss s with
  | done v =>
    simp only [external, embed, PTrace.runFrom, auxOf]
    exact ⟨fun _ _ hm => by simp at hm, hs⟩
  | ask q0 next ih =>
    have h1 : embed (external (RPL_inst).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_inst).base o (next a)
          (observeRead q0 a st) (observeRead q0 a ss))) := rfl
    rw [h1]
    obtain ⟨hno, hpat⟩ := ih (effective s.patches H q0)
      (observeRead q0 (effective s.patches H q0) st)
      (observeRead q0 (effective s.patches H q0) ss)
      { s with reads := (q0, o) :: s.reads } hs
    refine ⟨fun o' q hm => ?_, hpat⟩
    simp only [PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact hs (q0, pt.1, pt.2) (findPatch_mem_patches s.patches q0 pt hfp) rfl
    · exact hno o' q hrest

theorem ext_clean_exact {R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R)
    (st ss : WalletStore) (cont : R × WalletStore × WalletStore → CleanTrace)
    (s : OracleState Bytes State) (cap : Nat)
    (hcap : totalReads (entries ((embed (external (RPL_inst).base o p st ss)).runFrom H s).journal) ≤ cap) :
    let r := (embed (external (RPL_inst).base o p st ss)).runFrom H s
    ∃ cap',
      cap' + totalReads (entries r.journal) = cap ∧
      (runCleanCap cap H (extClean o p st ss cont) s).callKInfo =
        (runCleanCap cap' H (cont r.result) r.final).callKInfo ∧
      ∀ q ∈ forbiddenList (runCleanCap cap' H (cont r.result) r.final),
        q ∈ forbiddenList (runCleanCap cap H (extClean o p st ss cont) s) := by
  induction p generalizing st ss s cap with
  | done v =>
    simp only [external, embed, PTrace.runFrom, entries_nil, totalReads, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨cap, rfl, rfl, fun _ h => h⟩
  | ask q0 next ih =>
    have h1 : embed (external (RPL_inst).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_inst).base o (next a)
          (observeRead q0 a st) (observeRead q0 a ss))) := rfl
    rw [h1] at hcap ⊢
    rw [entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      have hcap' : totalReads (entries ((embed (external (RPL_inst).base o (next (effective s.patches H q0))
          (observeRead q0 (effective s.patches H q0) st) (observeRead q0 (effective s.patches H q0) ss))).runFrom H { s with reads := (q0, o) :: s.reads }).journal) ≤ cap := by
        omega
      obtain ⟨cap', hsum, hinfo, hsub⟩ := ih (effective s.patches H q0)
        (observeRead q0 (effective s.patches H q0) st) (observeRead q0 (effective s.patches H q0) ss)
        { s with reads := (q0, o) :: s.reads } cap hcap'
      refine ⟨cap', ?_, ?_, ?_⟩
      · rw [entries_runFrom_read, totalReads_cons_read]; omega
      · simp only [extClean, runCleanCap, PTrace.runFrom]
        exact hinfo
      · intro q hq
        simp only [extClean, runCleanCap, PTrace.runFrom, forbiddenList]
        rw [List.cons_append]
        exact List.mem_cons_of_mem q0 (hsub q hq)

theorem no_replyReturned_lt
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State)
    (k : Nat) (hki : k < i) (r : Option Wire) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal := by
  induction C generalizing c st ss i j o s with
  | stop b => simp [pscheduled, PTrace.runFrom, entries_inl]
  | ask q0 next ih =>
    simp only [pscheduled, entries_runFrom_read, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih _ c _ _ i j o _ hki⟩
  | prove x w next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, List.mem_append, List.mem_cons, not_or]
    refine ⟨ext_no_replyReturned pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle (.ownProver o) _ st ss s k r del,
      fun h => (by cases h), ih _ c _ _ i j (o + 1) _ hki⟩
  | submit code next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, List.mem_append, List.mem_cons, not_or]
    refine ⟨ext_no_replyReturned pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle .requester code st ss s k r del,
      ext_no_replyReturned pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle (.verifier j) _ _ _ _ k r del,
      fun h => (by cases h), ih _ c _ _ i (j + 1) o _ hki⟩
  | advance proposed next ih =>
    simp only [pscheduled, runFrom_mark, entries_inl, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih (Env.contextStep c proposed) st ss i j o s hki⟩
  | call req deliver next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, List.mem_append, List.mem_cons, not_or]
    refine ⟨?_, fun h => (by cases h; omega), ih _ c _ _ (i + 1) j o _ (by omega)⟩
    intro hm
    simp only [pcheckedCall, runFrom_mark, entries_inl, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hm
    cases hdec : @decide ((RPL_inst).base.allowed c req) ((RPL_inst).base.allowedDecidable c req)
    · simp [hdec, runFrom_mark, PTrace.runFrom, entries_inl, entries_nil] at hm
    · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
        HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
        List.append_nil, List.cons_append, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact plift_no_replyReturned d.oracle (.simulator i .code) _ s k r del h1
      · simp [PTrace.runFrom, entries_nil] at h2

theorem no_patchedRead_of_ne_k
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State)
    (k : Nat) (hki : k < i) (hs : ∀ e ∈ s.patches, e.2.2 ≠ k) :
    ∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal := by
  induction C generalizing c st ss i j o s with
  | stop b => intro _ _ hm; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    intro o' q hm
    simp only [pscheduled, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact hs (q0, pt.1, pt.2) (findPatch_mem_patches s.patches q0 pt hfp) rfl
    · exact ih _ c _ _ i j o { s with reads := (q0, .requester) :: s.reads } hki hs o' q hrest
  | prove x w next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := ext_no_patchedRead_of_ne pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle (.ownProver o) _ st ss s k hs
    rcases hm with ha | hb
    · exact h1 o' q ha
    · exact ih _ c _ _ i j (o + 1) _ hki h2 o' q hb
  | submit code next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := ext_no_patchedRead_of_ne pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle .requester code st ss s k hs
    obtain ⟨h3, h4⟩ := ext_no_patchedRead_of_ne pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle (.verifier j) _ _ _ _ k h2
    rcases hm with ha | (hb | hc)
    · exact h1 o' q ha
    · exact h3 o' q hb
    · exact ih _ c _ _ i (j + 1) o _ hki h4 o' q hc
  | advance proposed next ih =>
    intro o' q hm
    simp only [pscheduled, runFrom_mark, auxOf_cons_inl] at hm
    exact ih (Env.contextStep c proposed) st ss i j o s hki hs o' q hm
  | call req deliver next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    have hpatches : ∀ e ∈ ((pcheckedCall (RPL_inst) .simulated d i c req st ss).runFrom d.oracle s).final.patches, e.2.2 ≠ k := by
      simp only [pcheckedCall, PTrace.runFrom]
      cases hdec : @decide ((RPL_inst).base.allowed c req) ((RPL_inst).base.allowedDecidable c req)
      · exact hs
      · simp only [ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom]
        intro e he
        rcases install_patches_owner i _ _ e he with h1 | h2
        · have hp2 := (plift_runFrom_result_eq (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
            d.oracle (.simulator i .code)
            ((RPL_inst).simulateP.code i c req ((RPL_inst).base.publicOf d.family c req)
              ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).publicTape) ss (d.simCodeCoins i)) s).2.1
          rw [hp2] at h1
          exact hs e h1
        · omega
    rcases hm with hcall | hrest
    · simp only [pcheckedCall, runFrom_mark, auxOf_cons_inl] at hcall
      cases hdec : @decide ((RPL_inst).base.allowed c req) ((RPL_inst).base.allowedDecidable c req)
      · simp only [hdec, Bool.false_eq_true, ite_false, runFrom_mark, PTrace.runFrom,
          auxOf_cons_inl, auxOf, List.not_mem_nil] at hcall
      · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, auxOf_map_inr, List.append_nil, List.mem_append] at hcall
        rcases hcall with (h2 | h3) | h4
        · exact plift_no_patchedRead_of_ne d.oracle (.simulator i .code) _ s k hs o' q h2
        · exact install_aux_no_patchedRead i _ _ o' q k h3
        · simp [PTrace.runFrom, auxOf] at h4
    · exact ih _ c _ _ (i + 1) j o _ (by omega) hpatches o' q hrest


end PrefixLockstep
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.runCleanCap_callKInfo_props
#print axioms ManySpend.RplHiddenW.no_replyReturned_lt
#print axioms ManySpend.RplHiddenW.no_patchedRead_of_ne_k
