import RplHiddenWCleanRun

/-! Lockstep reduction for withheld calls of `ManySpend.Rpl.provider` (JOB gm-hidden2):
If `HiddenReadWithheldAt k (simJournal ... d)` holds and `¬ KeyClashWith k b.calls sim`
(with `CallsBelow b.calls C` and total reads ≤ `cap`), then the truncated clean run
`cr := runCleanCap cap d.oracle (cleanCampaign k ... C ...) OracleState.empty` reaches
call `k` with `deliver = false`, `callDraw` succeeds at some attempt `j`, and some
query in `forbiddenList cr` hits either call `k`'s installed patch `patch_k` or call `k`'s
`readTasks` queries `treeReads_k`. -/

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

/-! ### 1. Generic `auxOf` / `entries` / `totalReads` helpers for `PTrace` -/

theorem auxOf_map_inr {Public Request Publication Q A Ctx : Type} (xs : List (Aux Q A)) :
    auxOf (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) (xs.map Sum.inr) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [auxOf, ih]

theorem auxOf_cons_inl {Public Request Publication Q A Ctx : Type}
    (e : Entry Public Request Publication Q A Ctx) (rest : List (Entry Public Request Publication Q A Ctx ⊕ Aux Q A)) :
    auxOf (Sum.inl e :: rest) = auxOf rest := rfl

theorem runFrom_mark {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (e : Event Public Request Publication Ctx)
    (next : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A) :
    ((PTrace.mark e next).runFrom H s).journal = Sum.inl (.event e) :: (next.runFrom H s).journal := rfl

theorem entries_runFrom_read {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
    (H : Q → A) (o : Origin) (q : Q) (next : A → PTrace Public Request Publication Q A Ctx R)
    (s : OracleState Q A) :
    entries ((PTrace.read o q next).runFrom H s).journal =
      .read o q (effective s.patches H q) ::
        entries ((next (effective s.patches H q)).runFrom H { s with reads := (q, o) :: s.reads }).journal := by
  simp only [PTrace.runFrom, entries_inl, HonestCall.Rev2.entries_append]
  cases findPatch s.patches q <;> rfl

theorem totalReads_cons_read {Public Request Publication Q A Ctx : Type}
    (o : Origin) (q : Q) (a : A) (L : List (Entry Public Request Publication Q A Ctx)) :
    totalReads (.read o q a :: L) = totalReads L + 1 := by
  simp [totalReads]

theorem totalReads_cons_event {Public Request Publication Q A Ctx : Type}
    (e : Event Public Request Publication Ctx) (L : List (Entry Public Request Publication Q A Ctx)) :
    totalReads (.event e :: L) = totalReads L := by
  simp [totalReads]

theorem install_aux_no_patchedRead {Q A : Type} [DecidableEq Q]
    (owner : Nat) (p : Patch Q A) (s : OracleState Q A) (o : Origin) (q : Q) (k : Nat) :
    Aux.patchedRead o q k ∉ (install owner p s).2 := by
  induction p generalizing s with
  | nil => simp [install]
  | cons hd rest ih =>
    simp only [install, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih _⟩

theorem findPatch_owner_lt_of_all {Q A : Type} [DecidableEq Q]
    (ps : List (Q × A × Nat)) (m : Nat) (h : ∀ e ∈ ps, e.2.2 < m)
    (q : Q) (p : A × Nat) (hfp : findPatch ps q = some p) : p.2 < m := by
  induction ps with
  | nil => simp [findPatch] at hfp
  | cons hd rest ih =>
    simp only [findPatch] at hfp
    by_cases heq : hd.1 = q
    · simp only [heq, ite_true, Option.some.injEq] at hfp
      subst hfp
      exact h hd List.mem_cons_self
    · simp only [heq, ite_false] at hfp
      exact ih (fun e he => h e (List.mem_cons_of_mem hd he)) hfp

theorem plift_no_patchedRead_of_owner_lt {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (s : OracleState Bytes State)
    (m : Nat) (hs : ∀ e ∈ s.patches, e.2.2 < m) :
    ∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal → k < m := by
  induction p generalizing s with
  | done r => intro o' q k hm; simp [plift, lift, embed, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1]
    simp only [PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append]
    intro o' q k hm
    rw [List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact findPatch_owner_lt_of_all s.patches m hs q0 pt hfp
    · exact ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } hs o' q k hrest

theorem plift_no_real_reads {Public Request Publication Ctx R : Type}
    (H : Bytes → State) (o : Origin) (ho : match o with | .sampler _ | .code _ => False | _ => True)
    (p : Program Bytes State R) (s : OracleState Bytes State) :
    ∀ o' q a, Entry.read o' q a ∈ entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s).journal →
      (match o' with | .sampler _ | .code _ => False | _ => True) := by
  induction p generalizing s with
  | done r => intro o' q a hm; simp [plift, lift, embed, PTrace.runFrom] at hm
  | ask q0 next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1, entries_runFrom_read]
    simp only [List.mem_cons]
    intro o' q a hm
    rcases hm with hhd | hrest
    · cases hhd; exact ho
    · exact ih (effective s.patches H q0) { s with reads := (q0, o) :: s.reads } o' q a hrest

section Lockstep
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
local notation "RPL_inst" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant (fun x _ => ready x)
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

theorem simPhaseCall_rpl_runFrom (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public)
    (ss : WalletStore)
    (sc cc : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (s : OracleState Bytes State) :
    (simPhaseCall (RPL_inst) i c r x ss sc cc).runFrom H s =
    let r1 := (plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
      (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss cc)).runFrom H s
    let inst := install i r1.result.1.2 r1.final
    ⟨(r1.result.1.1, r1.result.2),
      .inl (.event (.samplerStarts i)) :: .inl (.event (.codeStarts i)) :: (r1.journal ++ inst.2.map Sum.inr),
      inst.1⟩ := by
  simp only [simPhaseCall, ptrace_bind_runFrom, PTrace.runFrom, ManySpend.Rpl.provider,
    ManySpend.Rpl.provider, ManySpend.Rpl.phases, plift, lift, embed, List.nil_append, List.append_nil]

theorem external_no_patchedRead_of_owner_lt {R : Type}
    (H : Bytes → State) (o : Origin) (p : Program Bytes State R) (st ss : WalletStore)
    (s : OracleState Bytes State) (m : Nat) (hs : ∀ e ∈ s.patches, e.2.2 < m) :
    (∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((embed (external (RPL_inst).base o p st ss)).runFrom H s).journal → k < m) ∧
    ((embed (external (RPL_inst).base o p st ss)).runFrom H s).final.patches = s.patches := by
  induction p generalizing st ss s with
  | done r =>
    exact ⟨fun _ _ _ hm => by simp [external, embed, PTrace.runFrom, auxOf] at hm, rfl⟩
  | ask q0 next ih =>
    have h1 : embed (external (RPL_inst).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_inst).base o (next a)
          ((RPL_inst).base.observeRead q0 a st) ((RPL_inst).base.simObserveRead q0 a ss))) := rfl
    rw [h1]
    simp only [PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append]
    obtain ⟨ih1, ih2⟩ := ih (effective s.patches H q0)
      ((RPL_inst).base.observeRead q0 (effective s.patches H q0) st)
      ((RPL_inst).base.simObserveRead q0 (effective s.patches H q0) ss)
      { s with reads := (q0, o) :: s.reads } hs
    refine ⟨fun o' q k hm => ?_, ih2⟩
    rw [List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact findPatch_owner_lt_of_all s.patches m hs q0 pt hfp
    · exact ih1 o' q k hrest

theorem external_no_real_reads {R : Type}
    (H : Bytes → State) (o : Origin) (ho : match o with | .sampler _ | .code _ => False | _ => True)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State) :
    ∀ o' q a, Entry.read o' q a ∈ entries ((embed (external (RPL_inst).base o p st ss)).runFrom H s).journal →
      (match o' with | .sampler _ | .code _ => False | _ => True) := by
  induction p generalizing st ss s with
  | done r => intro o' q a hm; simp [external, embed, PTrace.runFrom] at hm
  | ask q0 next ih =>
    have h1 : embed (external (RPL_inst).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_inst).base o (next a)
          ((RPL_inst).base.observeRead q0 a st) ((RPL_inst).base.simObserveRead q0 a ss))) := rfl
    rw [h1, entries_runFrom_read]
    simp only [List.mem_cons]
    intro o' q a hm
    rcases hm with hhd | hrest
    · cases hhd; exact ho
    · exact ih (effective s.patches H q0) _ _ { s with reads := (q0, o) :: s.reads } o' q a hrest

theorem simJournal_no_real_reads
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    ∀ o q a, Entry.read o q a ∈ entries (simJournal (RPL_inst) Env () C d) →
      (match o with | .sampler _ | .code _ => False | _ => True) := by
  suffices h : ∀ (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
      (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State),
      ∀ o' q a, Entry.read o' q a ∈ entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal →
        (match o' with | .sampler _ | .code _ => False | _ => True) from
    h C () initial simInitial 0 0 0 OracleState.empty
  intro C
  induction C with
  | stop b => intro _ _ _ _ _ _ _ o' q a hm; simp [pscheduled, PTrace.runFrom] at hm
  | ask q0 next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, entries_runFrom_read, List.mem_cons] at hm
    rcases hm with hhd | hrest
    · cases hhd; trivial
    · exact ih (effective s.patches d.oracle q0) c _ _ i j o _ o' q a hrest
  | prove x w next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, ptrace_bind_runFrom, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with h1 | h3
    · exact external_no_real_reads pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle (.ownProver o) trivial _ st ss s o' q a h1
    · exact ih _ c _ _ i j (o + 1) _ o' q a h3
  | submit code next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, ptrace_bind_runFrom, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with h1 | (h2 | h4)
    · exact external_no_real_reads pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle .requester trivial code st ss s o' q a h1
    · exact external_no_real_reads pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        d.oracle (.verifier j) trivial _ _ _ _ o' q a h2
    · exact ih _ c _ _ i (j + 1) o _ o' q a h4
  | advance proposed next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, PTrace.runFrom, entries_inl, List.mem_cons, reduceCtorEq, false_or] at hm
    exact ih (Env.contextStep c proposed) st ss i j o s o' q a hm
  | call r deliver next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, ptrace_bind_runFrom, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with hcall | hrest
    · simp only [pcheckedCall, runFrom_mark, entries_inl, List.mem_cons, reduceCtorEq, false_or] at hcall
      cases hdec : @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
      · simp only [hdec, Bool.false_eq_true, ite_false, runFrom_mark, PTrace.runFrom,
          entries_inl, entries_nil, List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or] at hcall
      · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
          List.append_nil, List.cons_append, List.mem_cons, reduceCtorEq, false_or] at hcall
        rcases List.mem_append.mp hcall with h1 | h2
        · exact plift_no_real_reads d.oracle (.simulator i .code) trivial _ s o' q a h1
        · simp [PTrace.runFrom, entries_nil] at h2
    · exact ih _ c _ _ (i + 1) j o _ o' q a hrest

theorem simJournal_patchedRead_owner_lt
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (b_calls : Nat) (hC : CallsBelow b_calls C)
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (simJournal (RPL_inst) Env () C d) → k < b_calls := by
  suffices h : ∀ (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
      (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State),
      CallsOK (fun m => m < b_calls) C i →
      (∀ e ∈ s.patches, e.2.2 < b_calls) →
      ∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal →
        k < b_calls from
    h C () initial simInitial 0 0 0 OracleState.empty hC (fun _ hm => by simp [OracleState.empty] at hm)
  intro C
  induction C with
  | stop b => intro _ _ _ _ _ _ _ _ _ _ _ _ hm; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact findPatch_owner_lt_of_all s.patches b_calls hs q0 pt hfp
    · exact ih (effective s.patches d.oracle q0) c _ _ i j o { s with reads := (q0, .requester) :: s.reads } (hC _) hs o' q k hrest
  | prove x w next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := external_no_patchedRead_of_owner_lt pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle (.ownProver o) _ st ss s b_calls hs
    rcases hm with ha | hb
    · exact h1 o' q k ha
    · exact ih _ c _ _ i j (o + 1) _ (hC _) (h2 ▸ hs) o' q k hb
  | submit code next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := external_no_patchedRead_of_owner_lt pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle .requester code st ss s b_calls hs
    obtain ⟨h3, h4⟩ := external_no_patchedRead_of_owner_lt pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      d.oracle (.verifier j) _ _ _ _ b_calls (h2 ▸ hs)
    rcases hm with ha | (hb | hc)
    · exact h1 o' q k ha
    · exact h3 o' q k hb
    · exact ih _ c _ _ i (j + 1) o _ (hC _) (by rw [h4, h2]; exact hs) o' q k hc
  | advance proposed next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, PTrace.runFrom, auxOf] at hm
    exact ih (Env.contextStep c proposed) st ss i j o s hC hs o' q k hm
  | call r deliver next ih =>
    intro c st ss i j o s hC hs o' q k hm
    obtain ⟨hi, hnext⟩ := hC
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    have hpatches : ∀ e ∈ ((pcheckedCall (RPL_inst) .simulated d i c r st ss).runFrom d.oracle s).final.patches, e.2.2 < b_calls := by
      simp only [pcheckedCall, PTrace.runFrom]
      cases hdec : @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
      · exact hs
      · simp only [ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom]
        intro e he
        have hown : ∀ (owner : Nat) (p : Patch Bytes State) (s0 : OracleState Bytes State) (e : Bytes × State × Nat),
            e ∈ (install owner p s0).1.patches → e ∈ s0.patches ∨ e.2.2 = owner := by
          intro owner p
          induction p with
          | nil => intro s0 e he'; exact Or.inl he'
          | cons hd rest ihp =>
            intro s0 e he'
            simp only [install] at he'
            rcases ihp _ e he' with hA | hB
            · cases hc : classify s0 hd.1 <;> simp only [hc] at hA
              · rcases List.mem_cons.mp hA with rfl | hs0
                · exact Or.inr rfl
                · exact Or.inl hs0
              · exact Or.inl hA
              · exact Or.inl hA
            · exact Or.inr hB
        rcases hown i _ _ e he with h1 | h2
        · have hp2 := (plift_runFrom_result_eq (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
            d.oracle (.simulator i .code)
            ((RPL_inst).simulateP.code i c r ((RPL_inst).base.publicOf d.family c r)
              ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).publicTape) ss (d.simCodeCoins i)) s).2.1
          rw [hp2] at h1
          exact hs e h1
        · rw [h2]; exact hi
    rcases hm with hcall | hrest
    · simp only [pcheckedCall, runFrom_mark, auxOf_cons_inl] at hcall
      cases hdec : @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
      · simp only [hdec, Bool.false_eq_true, ite_false, runFrom_mark, PTrace.runFrom,
          auxOf_cons_inl, auxOf, List.not_mem_nil] at hcall
      · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, auxOf_map_inr, List.append_nil, List.mem_append] at hcall
        rcases hcall with (h2 | h3) | h4
        · exact plift_no_patchedRead_of_owner_lt d.oracle (.simulator i .code) _ s b_calls hs o' q k h2
        · exact (install_aux_no_patchedRead i _ _ o' q k h3).elim
        · simp [PTrace.runFrom, auxOf] at h4
    · exact ih _ c _ _ (i + 1) j o _ (hnext _) hpatches o' q k hrest

/-! ### 2. Suffix lockstep (`k < i`) -/

theorem plift_lockstep_suffix {Public Request Publication Ctx R : Type}
    (k : Nat) (extra : Bytes → Prop) (H : Bytes → State) (o : Origin)
    (p : Program Bytes State R) (cont : R → CleanTrace)
    (s1 s2 : OracleState Bytes State) (cap : Nat)
    (hrel : OracleRel k extra s1 s2)
    (hcap : totalReads (entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s1).journal) ≤ cap)
    (hmiss : ∀ q ∈ forbiddenList (runCleanCap cap H (liftProgClean o p cont) s2), ¬ extra q) :
    let r1 := (plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o p).runFrom H s1
    (∀ o' q, Aux.patchedRead o' q k ∉ auxOf r1.journal) ∧
    ∃ cap' s2',
      cap' + totalReads (entries r1.journal) = cap ∧
      OracleRel k extra r1.final s2' ∧
      (∀ q ∈ forbiddenList (runCleanCap cap' H (cont r1.result) s2'), ¬ extra q) := by
  induction p generalizing s1 s2 cap with
  | done r =>
    simp only [plift, lift, embed, PTrace.runFrom, auxOf, entries_nil, totalReads, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨fun _ _ hm => by simp at hm, cap, s2, rfl, hrel, hmiss⟩
  | ask q0 next ih =>
    have h1 : plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx)
        o (Program.ask q0 next) = PTrace.read o q0 (fun a => plift o (next a)) := rfl
    rw [h1] at hcap ⊢
    rw [entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [liftProgClean, runCleanCap, forbiddenList] at hmiss
      rw [List.cons_append] at hmiss
      have hq0 : ¬ extra q0 := hmiss q0 List.mem_cons_self
      obtain ⟨hfp, _, hne_k⟩ := hrel q0 hq0
      have heff : effective s1.patches H q0 = effective s2.patches H q0 := by
        simp only [effective, hfp]
      have hcap' : totalReads (entries ((plift (Public := Public) (Request := Request) (Publication := Publication) (Ctx := Ctx) o (next (effective s1.patches H q0))).runFrom H { s1 with reads := (q0, o) :: s1.reads }).journal) ≤ cap := by
        omega
      have hmiss' : ∀ q ∈ forbiddenList (runCleanCap cap H (liftProgClean o (next (effective s1.patches H q0)) cont) { s2 with reads := (q0, o) :: s2.reads }), ¬ extra q := by
        rw [heff]
        intro q hq
        exact hmiss q (List.mem_cons_of_mem q0 hq)
      obtain ⟨hno, cap', s2', hsum, hrel', hmiss''⟩ := ih (effective s1.patches H q0)
        { s1 with reads := (q0, o) :: s1.reads } { s2 with reads := (q0, o) :: s2.reads } cap
        (oracleRel_read hrel o o q0) hcap' hmiss'
      refine ⟨fun o' q hm => ?_, cap', s2', ?_, hrel', hmiss''⟩
      · simp only [PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
        rcases hm with hhit | hrest
        · cases hfp0 : findPatch s1.patches q0 with
          | none => rw [hfp0] at hhit; simp [auxOf] at hhit
          | some pt =>
            rw [hfp0] at hhit; simp only [auxOf, List.mem_singleton] at hhit
            cases hhit
            exact hne_k pt hfp0 rfl
        · exact hno o' q hrest
      · rw [entries_runFrom_read, totalReads_cons_read]; omega


end Lockstep
end ManySpend.RplHiddenW
end
