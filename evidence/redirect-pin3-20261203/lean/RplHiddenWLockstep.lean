import RplInstHiddenWLockstepExt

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
open ManySpend.LocalReservation ManySpend.Rpl ManySpend.RplCoupling
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

/-! ### 1. Generic `auxOf` / `entries` / `totalReads` helpers for `PTrace` -/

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

theorem suffix_lockstep (k b_calls : Nat) (extra : Bytes → Prop) (pc_k : PC50)
    (Env : Environment AspisRR.Public (Witness F) Wire Bytes State Unit
      (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (d : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint))
    (C : Campaign AspisRR.Public (Witness F) Request Wire Bytes State Unit)
    (c : Unit) (st ss1 ss2 : WalletStore) (i j o cap : Nat) (s1 s2 : OracleState Bytes State)
    (hki : k < i) (hC : CallsOK (fun m => m < b_calls) C i)
    (hnoclash : ∀ m, i ≤ m → m < b_calls → ∀ w, SelectedKeys (d.simSamplerCoins m).simCoins w → ¬ SelectedKeys pc_k w)
    (hrel : OracleRel k extra s1 s2)
    (hsr : StoreRel (fun w => ¬ SelectedKeys pc_k w) ss1 ss2)
    (hcap : totalReads (entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss1 i j o).runFrom d.oracle s1).journal) ≤ cap)
    (hmiss : ∀ q ∈ forbiddenList (runCleanCap cap d.oracle
      (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k Env d C c st ss2 i j o) s2), ¬ extra q) :
    ∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((pscheduled (RPL_inst) Env (fun _ => .simulated) d C c st ss1 i j o).runFrom d.oracle s1).journal := by
  induction C generalizing c st ss1 ss2 i j o cap s1 s2 with
  | stop b => intro o' q hm; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    cases cap with
    | zero =>
      simp only [pscheduled, entries_runFrom_read, totalReads_cons_read] at hcap
      omega
    | succ cap =>
      simp only [cleanCampaign, runCleanCap, forbiddenList] at hmiss
      rw [List.cons_append] at hmiss
      have hq0 : ¬ extra q0 := hmiss q0 List.mem_cons_self
      obtain ⟨hfp, _, hne_k⟩ := hrel q0 hq0
      have heff : effective s1.patches d.oracle q0 = effective s2.patches d.oracle q0 := by
        simp only [effective, hfp]
      have hcap' : totalReads (entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d (next (effective s1.patches d.oracle q0)) c
          (observeRead q0 (effective s1.patches d.oracle q0) st) (observeRead q0 (effective s1.patches d.oracle q0) ss1) i j o).runFrom d.oracle { s1 with reads := (q0, .requester) :: s1.reads }).journal) ≤ cap := by
        simp only [pscheduled, entries_runFrom_read, totalReads_cons_read] at hcap
        exact Nat.le_of_succ_le_succ hcap
      have hmiss' : ∀ q ∈ forbiddenList (runCleanCap cap d.oracle
          (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
            family policy familyTyped familyValid allocation initial simInitial cost charges exposed
            k Env d (next (effective s1.patches d.oracle q0)) c
            (observeRead q0 (effective s1.patches d.oracle q0) st)
            (observeRead q0 (effective s1.patches d.oracle q0) ss2) i j o)
          { s2 with reads := (q0, .requester) :: s2.reads }), ¬ extra q := by
        rw [heff]; intro q hq; exact hmiss q (List.mem_cons_of_mem q0 hq)
      intro o' q hm
      simp only [pscheduled, PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
      rcases hm with hhit | hrest
      · cases hfp0 : findPatch s1.patches q0 with
        | none => rw [hfp0] at hhit; simp [auxOf] at hhit
        | some pt =>
          rw [hfp0] at hhit; simp only [auxOf, List.mem_singleton] at hhit
          cases hhit; exact hne_k pt hfp0 rfl
      · exact ih (effective s1.patches d.oracle q0) c _ _ _ i j o cap _ _ hki (hC _) hnoclash
          (oracleRel_read hrel .requester .requester q0) (storeRel_observeRead _ q0 _ hsr) hcap' hmiss' o' q hrest
  | prove x w next ih =>
    let p_prove : Program Bytes State (Option Wire) :=
      if @decide ((RPL_inst).base.relation x w) ((RPL_inst).base.relationDecidable x w)
      then Env.ownProve c x w (d.ownCoins o) else .done none
    simp only [pscheduled, ptrace_bind_runFrom, HonestCall.Rev2.entries_append, entries_inl, totalReads_append] at hcap
    have hcap1 : totalReads (entries ((embed (external (RPL_inst).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).journal) ≤ cap := by
      dsimp only [p_prove]
      omega
    obtain ⟨hno1, cap', s2', ss2', hsum, hrel', hsr', hmiss'⟩ :=
      ext_lockstep_suffix pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle (.ownProver o) p_prove st ss1 ss2 _ s1 s2 cap hrel hsr hcap1 hmiss
    have hcap2 : totalReads (entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d
        (next ((embed (external (RPL_inst).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).result.1) c
        ((embed (external (RPL_inst).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).result.2.1
        ((embed (external (RPL_inst).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).result.2.2
        i j (o + 1)).runFrom d.oracle ((embed (external (RPL_inst).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).final).journal) ≤ cap' := by
      simp only [runFrom_mark, entries_inl, totalReads_cons_event] at hcap
      dsimp only [p_prove] at hsum ⊢
      omega
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact hno1 o' q h1
    · exact ih _ c _ _ ss2' i j (o + 1) cap' _ s2' hki (hC _) hnoclash hrel' hsr' hcap2 hmiss' o' q h2
  | submit code next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, HonestCall.Rev2.entries_append, entries_inl, totalReads_append] at hcap
    have hcap1 : totalReads (entries ((embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1).journal) ≤ cap := by
      omega
    obtain ⟨hno1, cap1, s2_1, ss2_1, hsum1, hrel1, hsr1, hmiss1⟩ :=
      ext_lockstep_suffix pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle .requester code st ss1 ss2 _ s1 s2 cap hrel hsr hcap1 hmiss
    have hcap2 : totalReads (entries ((embed (external (RPL_inst).base (.verifier j)
        (Env.verify ((embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1).result.1)
        ((embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1).result.2.1
        ((embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1).result.2.2)).runFrom d.oracle
        ((embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1).final).journal) ≤ cap1 := by
      omega
    obtain ⟨hno2, cap2, s2_2, ss2_2, hsum2, hrel2, hsr2, hmiss2⟩ :=
      ext_lockstep_suffix pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle (.verifier j) _ _ _ ss2_1 _ _ s2_1 cap1 hrel1 hsr1 hcap2 hmiss1
    let r1 := (embed (external (RPL_inst).base .requester code st ss1)).runFrom d.oracle s1
    let r2 := (embed (external (RPL_inst).base (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final
    have hcap3 : totalReads (entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d
        (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final).journal) ≤ cap2 := by
      simp only [runFrom_mark, entries_inl, totalReads_cons_event] at hcap
      dsimp only [r1, r2] at hsum1 hsum2 ⊢
      omega
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    rcases hm with h1 | (h2 | h3)
    · exact hno1 o' q h1
    · exact hno2 o' q h2
    · exact ih _ c _ _ ss2_2 i (j + 1) o cap2 _ s2_2 hki (hC _) hnoclash hrel2 hsr2 hcap3 hmiss2 o' q h3
  | advance proposed next ih =>
    simp only [pscheduled, PTrace.runFrom, entries_inl, totalReads, List.filter_cons, Bool.false_eq_true, ite_false] at hcap
    intro o' q hm
    simp only [pscheduled, PTrace.runFrom, auxOf] at hm
    exact ih (Env.contextStep c proposed) st ss1 ss2 i j o cap s1 s2 hki hC hnoclash hrel hsr hcap hmiss o' q hm
  | call r deliver next ih =>
    obtain ⟨hi, hnext⟩ := hC
    have hik : i ≠ k := by omega
    simp only [cleanCampaign, hik, ite_false] at hmiss
    simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl] at hcap ⊢
    cases hdec : @decide ((RPL_inst).base.allowed c r) ((RPL_inst).base.allowedDecidable c r)
    · simp only [hdec, Bool.false_eq_true, ite_false, PTrace.runFrom, entries_inl, entries_nil, List.nil_append, totalReads, List.filter_cons, Bool.false_eq_true, ite_false] at hcap hmiss
      intro o' q hm
      simp only [hdec, Bool.false_eq_true, ite_false, PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append, List.nil_append] at hm
      exact ih (if deliver then some none else none) c st ss1 ss2 (i + 1) j o cap s1 s2
        (by omega) (hnext _) (fun m hm1 hm2 => hnoclash m (by omega) hm2) hrel hsr hcap hmiss o' q hm
    · simp only [hdec, ite_true] at hcap hmiss ⊢
      let x := (RPL_inst).base.publicOf d.family c r
      let sc := d.simSamplerCoins i
      have hsub_i : ∀ w, SelectedKeys sc.simCoins w → ¬ SelectedKeys pc_k w :=
        hnoclash i le_rfl hi
      have hsr_code := adapterProgram_plift_storeRel pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant ready
        (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
        d.oracle (.simulator i .code) { s1 with reads := (x.pubBytes, .simulator i .code) :: s1.reads }
        x ss1 ss2 sc.simCoins sc.publicTape (effective s1.patches d.oracle x.pubBytes)
        (fun w => ¬ SelectedKeys pc_k w) hsub_i hsr
      have hres_eq : ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.1 =
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1 ∧
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).final =
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).final ∧
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).journal =
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).journal ∧
          StoreRel (fun w => ¬ SelectedKeys pc_k w)
            ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.2
            ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.2 := by
        obtain ⟨h1, h2, h3, h4⟩ := hsr_code
        simp only [ManySpend.Rpl.provider, ManySpend.Rpl.provider, ManySpend.Rpl.phases]
        have hstep : ∀ (f : State → Program Bytes State ((Reply Wire × Patch Bytes State) × WalletStore)),
            (plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) (Program.ask x.pubBytes f)).runFrom d.oracle s1 =
            (PTrace.read (.simulator i .code) x.pubBytes (fun a => plift (.simulator i .code) (f a))).runFrom d.oracle s1 := fun _ => rfl
        rw [hstep, hstep]
        simp only [PTrace.runFrom, h1, h2, h3]
        exact ⟨trivial, trivial, trivial, h4⟩
      have hcap_code : totalReads (entries ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).journal) ≤ cap := by
        simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
          List.append_nil, List.nil_append, totalReads_append, totalReads_cons_event] at hcap
        rw [hres_eq.2.2.1] at hcap
        omega
      obtain ⟨hno_code, cap', s2', hsum_code, hrel_code, hmiss_prog⟩ :=
        plift_lockstep_suffix k extra d.oracle (.simulator i .code)
          ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))
          (fun w => .program i w.1.2
            (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
              family policy familyTyped familyValid allocation initial simInitial cost charges exposed
              k Env d (next (if deliver then some w.1.1 else none)) c st w.2 (i + 1) j o))
          s1 s2 cap hrel hcap_code hmiss
      have hcap_rest : totalReads (entries ((pscheduled (RPL_inst) Env (fun _ => .simulated) d
          (next (if deliver then some ((pcheckedCall (RPL_inst) .simulated d i c r st ss1).runFrom d.oracle s1).result.1 else none))
          c ((pcheckedCall (RPL_inst) .simulated d i c r st ss1).runFrom d.oracle s1).result.2.1
          ((pcheckedCall (RPL_inst) .simulated d i c r st ss1).runFrom d.oracle s1).result.2.2
          (i + 1) j o).runFrom d.oracle ((pcheckedCall (RPL_inst) .simulated d i c r st ss1).runFrom d.oracle s1).final).journal) ≤ cap' := by
        simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
          List.append_nil, List.nil_append, totalReads_append, totalReads_cons_event] at hcap ⊢
        rw [hres_eq.2.2.1] at hcap
        omega
      intro o' q hm
      simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
        auxOf, AspisRR.RealCoupling.auxOf_append, auxOf_map_inr, List.append_nil, List.mem_append] at hm
      rcases hm with (h2 | h3) | hrest
      · rw [hres_eq.2.2.1] at h2
        exact hno_code o' q h2
      · exact install_aux_no_patchedRead i _ _ o' q k h3
      · cases cap' with
        | zero =>
          have hno_reads : ∀ {Public Request Publication Q A Ctx R : Type} [DecidableEq Q]
              (H : Q → A) (t : PTrace Public Request Publication Q A Ctx R) (s : OracleState Q A),
              totalReads (entries (t.runFrom H s).journal) = 0 →
              ∀ o'' q'' k'', Aux.patchedRead o'' q'' k'' ∉ auxOf (t.runFrom H s).journal := by
            intro Public Request Publication Q A Ctx R _ H t
            induction t with
            | done r => intro s _ _ _ _ hm'; simp [PTrace.runFrom, auxOf] at hm'
            | read o'' q'' next iht =>
              intro s h0; simp [PTrace.runFrom, entries_inl, totalReads] at h0
            | mark e next iht =>
              intro s h0; simp only [PTrace.runFrom, entries_inl, totalReads_cons_event] at h0
              exact iht s h0
            | program ow p next iht =>
              intro s h0 o'' q'' k'' hm'
              simp only [PTrace.runFrom, HonestCall.Rev2.entries_append, ManySpend.RplHiddenW.entries_map_inr, List.nil_append] at h0
              simp only [PTrace.runFrom, AspisRR.RealCoupling.auxOf_append, auxOf_map_inr, List.mem_append] at hm'
              rcases hm' with ha | hb
              · exact install_aux_no_patchedRead ow p s o'' q'' k'' ha
              · exact iht _ h0 o'' q'' k'' hb
          rw [pcheckedCall] at hcap_rest
          simp only [hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom] at hcap_rest
          exact hno_reads d.oracle _ _ (Nat.eq_zero_of_le_zero hcap_rest) o' q k hrest
        | succ cap'' =>
          dsimp only [runCleanCap, forbiddenList] at hmiss_prog
          have hmiss_p : ∀ e ∈ ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2,
              ¬ extra e.1 := fun e he => hmiss_prog e.1 (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
          have hmiss_next : ∀ q ∈ forbiddenList (runCleanCap (cap'' + 1) d.oracle
              (cleanCampaign pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant ready
                family policy familyTyped familyValid allocation initial simInitial cost charges exposed
                k Env d (next (if deliver then some ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
                  (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.1 else none))
                c st ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
                  (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.2
                (i + 1) j o)
              (install i ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
                (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2 s2').1),
              ¬ extra q := by
            intro q hq
            unfold forbiddenList at hq
            rw [List.mem_append] at hq
            rcases hq with hr | hp
            · exact hmiss_prog q (List.mem_append_left _ hr)
            · exact hmiss_prog q (List.mem_append_right _ (List.mem_append_right _ hp))
          have hrel_post := oracleRel_install hik _ hrel_code hmiss_p
          have hrep_eq : ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.1 =
              ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.1 :=
            congrArg Prod.fst hres_eq.1
          have hpat_eq : ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2 =
              ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_inst).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2 :=
            congrArg Prod.snd hres_eq.1
          rw [hrep_eq, hpat_eq, hres_eq.2.1] at hrest
          simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom] at hcap_rest
          rw [hrep_eq, hpat_eq, hres_eq.2.1] at hcap_rest
          exact ih _ c st _ _ (i + 1) j o (cap'' + 1) _ _ (by omega) (hnext _)
            (fun m hm1 hm2 => hnoclash m (by omega) hm2) hrel_post hres_eq.2.2.2 hcap_rest hmiss_next o' q hrest

end Lockstep
end ManySpend.RplHiddenW
end

#print axioms ManySpend.RplHiddenW.simJournal_no_real_reads
#print axioms ManySpend.RplHiddenW.simJournal_patchedRead_owner_lt
#print axioms ManySpend.RplHiddenW.suffix_lockstep
