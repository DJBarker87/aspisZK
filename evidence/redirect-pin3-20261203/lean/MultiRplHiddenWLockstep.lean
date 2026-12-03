import MultiRplHiddenWExt

/-! Suffix lockstep (`i > k`) for `ManySpend.MultiRpl.provider`:
if the clean campaign misses `extra`, then the real simulated run with call `k`'s patches
installed never reads any patch owned by call `k`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl.HiddenW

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
open ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.LocalReservation ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

section Lockstep
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

local notation "P_all" => MultiTable.protocols rows
local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "TSeed" => MultiTable.Seed rows

set_option hygiene false in
local notation "RPL_m" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem suffix_lockstep (k b_calls : Nat) (extra : Bytes → Prop) (pc_k : PC50)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss1 ss2 : WalletStore) (i j o cap : Nat) (s1 s2 : OracleState Bytes State)
    (hki : k < i) (hC : CallsOK (fun m => m < b_calls) C i)
    (hnoclash : ∀ m, i ≤ m → m < b_calls → ∀ w, SelectedKeys (d.simSamplerCoins m).simCoins w → ¬ SelectedKeys pc_k w)
    (hrel : OracleRel k extra s1 s2)
    (hsr : StoreRel (fun w => ¬ SelectedKeys pc_k w) ss1 ss2)
    (hcap : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss1 i j o).runFrom d.oracle s1).journal) ≤ cap)
    (hmiss : ∀ q ∈ forbiddenList (runCleanCap cap d.oracle
      (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
        k Env d C c st ss2 i j o) s2), ¬ extra q) :
    ∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss1 i j o).runFrom d.oracle s1).journal := by
  induction C generalizing c st ss1 ss2 i j o cap s1 s2 with
  | stop b =>
    intro o' q hm; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    simp only [pscheduled, entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      simp only [cleanCampaign, runCleanCap, forbiddenList] at hmiss
      rw [List.cons_append] at hmiss
      have hq0 : ¬ extra q0 := hmiss q0 List.mem_cons_self
      obtain ⟨hfp, _, hne_k⟩ := hrel q0 hq0
      have heff : effective s1.patches d.oracle q0 = effective s2.patches d.oracle q0 := by
        simp only [effective, hfp]
      have hmiss' : ∀ q ∈ forbiddenList (runCleanCap cap d.oracle
          (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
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
      · exact ih (effective s1.patches d.oracle q0) c (observeRead q0 (effective s1.patches d.oracle q0) st)
          (observeRead q0 (effective s1.patches d.oracle q0) ss1) (observeRead q0 (effective s1.patches d.oracle q0) ss2)
          i j o cap { s1 with reads := (q0, .requester) :: s1.reads } { s2 with reads := (q0, .requester) :: s2.reads }
          hki (hC _) hnoclash (oracleRel_read hrel .requester .requester q0)
          (storeRel_observeRead _ q0 _ hsr) (Nat.le_of_succ_le_succ hcap) hmiss' o' q hrest
  | prove x w next ih =>
    simp only [cleanCampaign] at hmiss
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append, entries_inl,
      totalReads_append, totalReads_cons_event] at hcap
    let p_prove := if @decide ((RPL_m).base.relation x w) ((RPL_m).base.relationDecidable x w)
      then Env.ownProve c x w (d.ownCoins o) else .done none
    have hcap1 : totalReads (entries ((embed (external (RPL_m).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1).journal) ≤ cap := by
      dsimp only [p_prove]; omega
    obtain ⟨hno1, cap', s2', ss2', hsum1, hrel1, hsr1, hmiss1⟩ :=
      ext_lockstep_suffix_m rows fallback entry side initial simInitial cost charges serialize exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle (.ownProver o) p_prove st ss1 ss2 _ s1 s2 cap
        hrel hsr hcap1 hmiss
    let r1 := (embed (external (RPL_m).base (.ownProver o) p_prove st ss1)).runFrom d.oracle s1
    have hcap2 : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r1.result.1) c r1.result.2.1 r1.result.2.2 i j (o + 1)).runFrom d.oracle r1.final).journal) ≤ cap' := by
      dsimp only [r1, p_prove] at hsum1 ⊢; omega
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with ha | hb
    · exact hno1 o' q ha
    · exact ih _ c _ _ ss2' i j (o + 1) cap' _ s2' hki (hC _) hnoclash hrel1 hsr1 hcap2 hmiss1 o' q hb
  | submit code next ih =>
    simp only [cleanCampaign] at hmiss
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append, entries_inl,
      totalReads_append, totalReads_cons_event] at hcap
    have hcap1 : totalReads (entries ((embed (external (RPL_m).base .requester code st ss1)).runFrom d.oracle s1).journal) ≤ cap := by
      omega
    obtain ⟨hno1, cap1, s2_1, ss2_1, hsum1, hrel1, hsr1, hmiss1⟩ :=
      ext_lockstep_suffix_m rows fallback entry side initial simInitial cost charges serialize exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle .requester code st ss1 ss2 _ s1 s2 cap
        hrel hsr hcap1 hmiss
    let r1 := (embed (external (RPL_m).base .requester code st ss1)).runFrom d.oracle s1
    have hcap2 : totalReads (entries ((embed (external (RPL_m).base (.verifier j)
        (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final).journal) ≤ cap1 := by
      dsimp only [r1] at hsum1 ⊢; omega
    obtain ⟨hno2, cap2, s2_2, ss2_2, hsum2, hrel2, hsr2, hmiss2⟩ :=
      ext_lockstep_suffix_m rows fallback entry side initial simInitial cost charges serialize exposed
        k extra (fun w => ¬ SelectedKeys pc_k w) d.oracle (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2 ss2_1 _ r1.final s2_1 cap1
        hrel1 hsr1 hcap2 hmiss1
    let r2 := (embed (external (RPL_m).base (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final
    have hcap3 : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final).journal) ≤ cap2 := by
      dsimp only [r1, r2] at hsum1 hsum2 ⊢; omega
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with ha | (hb | hc)
    · exact hno1 o' q ha
    · exact hno2 o' q hb
    · exact ih _ c _ _ ss2_2 i (j + 1) o cap2 _ s2_2 hki (hC _) hnoclash hrel2 hsr2 hcap3 hmiss2 o' q hc
  | advance proposed next ih =>
    simp only [cleanCampaign] at hmiss
    simp only [pscheduled, runFrom_mark, entries_inl, totalReads_cons_event] at hcap
    intro o' q hm
    simp only [pscheduled, runFrom_mark, auxOf_cons_inl] at hm
    exact ih (Env.contextStep c proposed) st ss1 ss2 i j o cap s1 s2 hki hC hnoclash hrel hsr hcap hmiss o' q hm
  | call r deliver next ih =>
    obtain ⟨hi, hnext⟩ := hC
    have hik : i ≠ k := by omega
    simp only [cleanCampaign, hik, ite_false] at hmiss
    simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl] at hcap ⊢
    cases hdec : @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
    · simp only [hdec, Bool.false_eq_true, ite_false, PTrace.runFrom, entries_inl, entries_nil, List.nil_append,
        totalReads, List.filter_cons, Bool.false_eq_true, ite_false] at hcap hmiss
      intro o' q hm
      simp only [hdec, Bool.false_eq_true, ite_false, PTrace.runFrom, auxOf, AspisRR.RealCoupling.auxOf_append, List.nil_append] at hm
      exact ih (if deliver then some none else none) c st ss1 ss2 (i + 1) j o cap s1 s2
        (by omega) (hnext _) (fun m hm1 hm2 => hnoclash m (by omega) hm2) hrel hsr hcap hmiss o' q hm
    · simp only [hdec, ite_true] at hcap hmiss ⊢
      let x := (RPL_m).base.publicOf d.family c r
      let sc := d.simSamplerCoins i
      let jr := Multi.lookup rows fallback x
      let row := rows jr
      let P := row.protocol
      have hsub_i : ∀ w, SelectedKeys sc.simCoins w → ¬ SelectedKeys pc_k w :=
        hnoclash i le_rfl hi
      have hsr_code := adapterProgram_plift_storeRel pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun x => row.ready x)
        (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
        d.oracle (.simulator i .code) { s1 with reads := (x.pubBytes, .simulator i .code) :: s1.reads }
        x ss1 ss2 sc.simCoins (sc.tapes jr) (effective s1.patches d.oracle x.pubBytes)
        (fun w => ¬ SelectedKeys pc_k w) hsub_i hsr
      have hres_eq : ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.1 =
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1 ∧
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).final =
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).final ∧
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).journal =
          ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).journal ∧
          StoreRel (fun w => ¬ SelectedKeys pc_k w)
            ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss1 (d.simCodeCoins i))).runFrom d.oracle s1).result.2
            ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.2 := by
        obtain ⟨h1, h2, h3, h4⟩ := hsr_code
        simp only [MultiRpl.provider, MultiRpl.phases]
        have hstep : ∀ (f : State → Program Bytes State ((Reply Wire × Patch Bytes State) × WalletStore)),
            (plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) (Program.ask x.pubBytes f)).runFrom d.oracle s1 =
            (PTrace.read (.simulator i .code) x.pubBytes (fun a => plift (.simulator i .code) (f a))).runFrom d.oracle s1 := fun _ => rfl
        rw [hstep, hstep]
        dsimp only [P, row, jr] at h1 h2 h3 h4
        simp only [PTrace.runFrom, h1, h2, h3]
        exact ⟨trivial, trivial, trivial, h4⟩
      have hcap_code : totalReads (entries ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).journal) ≤ cap := by
        simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
          List.append_nil, List.nil_append, totalReads_append, totalReads_cons_event] at hcap
        rw [hres_eq.2.2.1] at hcap
        omega
      obtain ⟨hno_code, cap', s2', hsum_code, hrel_code, hmiss_prog⟩ :=
        plift_lockstep_suffix k extra d.oracle (.simulator i .code)
          ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))
          (fun w => .program i w.1.2
            (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
              k Env d (next (if deliver then some w.1.1 else none)) c st w.2 (i + 1) j o))
          s1 s2 cap hrel hcap_code hmiss
      have hcap_rest : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
          (next (if deliver then some ((pcheckedCall (RPL_m) .simulated d i c r st ss1).runFrom d.oracle s1).result.1 else none))
          c ((pcheckedCall (RPL_m) .simulated d i c r st ss1).runFrom d.oracle s1).result.2.1
          ((pcheckedCall (RPL_m) .simulated d i c r st ss1).runFrom d.oracle s1).result.2.2
          (i + 1) j o).runFrom d.oracle ((pcheckedCall (RPL_m) .simulated d i c r st ss1).runFrom d.oracle s1).final).journal) ≤ cap' := by
        simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
          List.append_nil, List.nil_append, totalReads_append, totalReads_cons_event] at hcap ⊢
        rw [hres_eq.2.2.1] at hcap
        omega
      intro o' q hm
      simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
        auxOf, AspisRR.RealCoupling.auxOf_append, RplHiddenW.auxOf_map_inr, List.append_nil, List.mem_append] at hm
      rcases hm with (h2 | h3) | hrest
      · rw [hres_eq.2.2.1] at h2; exact hno_code o' q h2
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
            | read o'' q'' next iht => intro s h0; simp [PTrace.runFrom, entries_inl, totalReads] at h0
            | mark e next iht =>
              intro s h0; simp only [PTrace.runFrom, entries_inl, totalReads_cons_event] at h0
              exact iht s h0
            | program ow p next iht =>
              intro s h0 o'' q'' k'' hm'
              simp only [PTrace.runFrom, HonestCall.Rev2.entries_append, ManySpend.RplHiddenW.entries_map_inr, List.nil_append] at h0
              simp only [PTrace.runFrom, AspisRR.RealCoupling.auxOf_append, RplHiddenW.auxOf_map_inr, List.mem_append] at hm'
              rcases hm' with ha | hb
              · exact install_aux_no_patchedRead ow p s o'' q'' k'' ha
              · exact iht _ h0 o'' q'' k'' hb
          rw [pcheckedCall] at hcap_rest
          simp only [hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom] at hcap_rest
          exact hno_reads d.oracle _ _ (Nat.eq_zero_of_le_zero hcap_rest) o' q k hrest
        | succ cap'' =>
          dsimp only [runCleanCap, forbiddenList] at hmiss_prog
          have hmiss_p : ∀ e ∈ ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2,
              ¬ extra e.1 := fun e he => hmiss_prog e.1 (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
          have hmiss_next : ∀ q ∈ forbiddenList (runCleanCap (cap'' + 1) d.oracle
              (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
                k Env d (next (if deliver then some ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
                  (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.1 else none))
                c st ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
                  (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.2
                (i + 1) j o)
              (install i ((plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
                (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss2 (d.simCodeCoins i))).runFrom d.oracle s1).result.1.2 s2').1),
              ¬ extra q := by
            intro q hq
            unfold forbiddenList at hq
            rw [List.mem_append] at hq
            rcases hq with hr | hp
            · exact hmiss_prog q (List.mem_append_left _ hr)
            · exact hmiss_prog q (List.mem_append_right _ (List.mem_append_right _ hp))
          have hrel_post := oracleRel_install hik _ hrel_code hmiss_p
          have hrep_eq := congrArg Prod.fst hres_eq.1
          have hpat_eq := congrArg Prod.snd hres_eq.1
          rw [hrep_eq, hpat_eq, hres_eq.2.1] at hrest
          simp only [pcheckedCall, hdec, ite_true, PTrace.runFrom, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom] at hcap_rest
          rw [hrep_eq, hpat_eq, hres_eq.2.1] at hcap_rest
          exact ih _ c st _ _ (i + 1) j o (cap'' + 1) _ _ (by omega) (hnext _)
            (fun m hm1 hm2 => hnoclash m (by omega) hm2) hrel_post hres_eq.2.2.2 hcap_rest hmiss_next o' q hrest

end Lockstep
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.suffix_lockstep
