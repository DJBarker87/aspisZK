import MultiRplHiddenWCallK

/-! Helper monotonicity for `MultiCleanHitAt`, `ext_clean_exact_m`, and prefix call `i < k`
step (`prefix_lockstep_call_lt`) for `ManySpend.MultiRpl.provider`. -/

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

section CallLt
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m) (entry : Nat → Fin m)
variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {epsChk : ℚ}
variable (side : Multi.ScheduleSide rows fallback entry mu nu epsChk)
variable (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
    (charges : ManySpend.Request → CallCharges) (serialize : PVSim.Causal.Serializer8)
    (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

local notation "Wire" => ManySpend2.AspisPublication.Publication
local notation "TSeed" => MultiTable.Seed rows

set_option hygiene false in
local notation "RPL_m" => MultiRpl.provider rows fallback entry side initial simInitial cost charges serialize exposed

theorem multiCleanHitAt_mono (H : Bytes → State) (sc : TSeed) {cr1 cr2 : CleanRec}
    (hinfo : cr1.callKInfo = cr2.callKInfo)
    (hsub : ∀ q ∈ forbiddenList cr2, q ∈ forbiddenList cr1) :
    MultiCleanHitAt rows fallback serialize H sc cr2 →
    MultiCleanHitAt rows fallback serialize H sc cr1 := by
  rintro ⟨x, ss_k, s_k, dig_k, hi, j_sel, pub, replay, hd, q, hq, hh⟩
  exact ⟨x, ss_k, s_k, dig_k, hinfo.trans hi, j_sel, pub, replay, hd, q, hsub q hq, hh⟩

theorem ext_clean_exact_m {R : Type}
    (H : Bytes → State) (o : HonestCall.Origin) (p : Program Bytes State R)
    (st ss : WalletStore) (cont : R × WalletStore × WalletStore → CleanTrace)
    (s : OracleState Bytes State) (cap : Nat)
    (hcap : totalReads (entries ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal) ≤ cap) :
    let r1 := (embed (external (RPL_m).base o p st ss)).runFrom H s
    ∃ cap', cap' + totalReads (entries r1.journal) = cap ∧
      (runCleanCap cap H (extClean o p st ss cont) s).callKInfo =
        (runCleanCap cap' H (cont r1.result) r1.final).callKInfo ∧
      ∀ q ∈ forbiddenList (runCleanCap cap' H (cont r1.result) r1.final),
        q ∈ forbiddenList (runCleanCap cap H (extClean o p st ss cont) s) := by
  induction p generalizing st ss s cap with
  | done v =>
    simp only [external, embed, PTrace.runFrom, entries_nil, totalReads, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨cap, rfl, rfl, fun _ h => h⟩
  | ask q0 next ih =>
    have h1 : embed (external (RPL_m).base o (Program.ask q0 next) st ss) =
        PTrace.read o q0 (fun a => embed (external (RPL_m).base o (next a)
          (observeRead q0 a st) (observeRead q0 a ss))) := rfl
    rw [h1] at hcap ⊢
    rw [entries_runFrom_read, totalReads_cons_read] at hcap
    cases cap with
    | zero => omega
    | succ cap =>
      obtain ⟨cap', hsum, hinfo, hsub⟩ := ih (effective s.patches H q0)
        (observeRead q0 (effective s.patches H q0) st) (observeRead q0 (effective s.patches H q0) ss)
        { s with reads := (q0, o) :: s.reads } cap (Nat.le_of_succ_le_succ hcap)
      refine ⟨cap', ?_, ?_, ?_⟩
      · rw [entries_runFrom_read, totalReads_cons_read]; omega
      · simp only [extClean, runCleanCap, PTrace.runFrom]; exact hinfo
      · intro q hq
        simp only [extClean, runCleanCap, forbiddenList]
        rw [List.cons_append]
        exact List.mem_cons_of_mem q0 (hsub q hq)

theorem prefix_lockstep_call_lt
    (k b_calls : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (req : ManySpend.Request) (deliver : Bool)
    (next : Option (HonestCall.Reply Wire) → Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o cap : Nat) (s : OracleState Bytes State)
    (hlt_ik : i < k)
    (hnext : ∀ r', CallsOK (fun m => m < b_calls) (next r') (i + 1))
    (hs : ∀ e ∈ s.patches, e.2.2 < i)
    (hcap : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
      (.call req deliver next) c st ss i j o).runFrom d.oracle s).journal) ≤ cap)
    (hwithheld : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
      (.call req deliver next) c st ss i j o).runFrom d.oracle s).journal k)
    (hread : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
      (.call req deliver next) c st ss i j o).runFrom d.oracle s).journal)
    (ih : ∀ (r' : Option (HonestCall.Reply Wire)) (c' : Unit) (st' ss' : WalletStore) (i' j' o' cap' : Nat)
      (s' : OracleState Bytes State),
      i' ≤ k → CallsOK (fun m => m < b_calls) (next r') i' →
      (∀ e ∈ s'.patches, e.2.2 < i') →
      totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d (next r') c' st' ss' i' j' o').runFrom d.oracle s').journal) ≤ cap' →
      Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d (next r') c' st' ss' i' j' o').runFrom d.oracle s').journal k →
      (∃ o'' q, Aux.patchedRead o'' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d (next r') c' st' ss' i' j' o').runFrom d.oracle s').journal) →
      MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins k)
        (runCleanCap cap' d.oracle
          (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
            k Env d (next r') c' st' ss' i' j' o') s')) :
    MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins k)
      (runCleanCap cap d.oracle
        (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
          k Env d (.call req deliver next) c st ss i j o) s) := by
  let x := (RPL_m).base.publicOf d.family c req
  have hne_ik : i ≠ k := Nat.ne_of_lt hlt_ik
  simp only [cleanCampaign, hne_ik, ite_false]
  cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
  · simp only [Bool.false_eq_true, ite_false]
    have hcap' : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some none else none)) c st ss (i + 1) j o).runFrom d.oracle s).journal) ≤ cap := by
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, Bool.false_eq_true, ite_false,
        runFrom_mark, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, entries_nil,
        List.nil_append, List.cons_append, totalReads_cons_event] at hcap
      exact hcap
    have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some none else none)) c st ss (i + 1) j o).runFrom d.oracle s).journal k := by
      rcases hwithheld with ⟨r, hr⟩
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, Bool.false_eq_true, ite_false,
        runFrom_mark, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, entries_nil,
        List.nil_append, List.cons_append, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hr
      rcases hr with h1 | h2
      · cases h1; omega
      · exact ⟨r, h2⟩
    have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some none else none)) c st ss (i + 1) j o).runFrom d.oracle s).journal := by
      rcases hread with ⟨o', q, hm⟩
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, Bool.false_eq_true, ite_false,
        runFrom_mark, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, auxOf,
        List.nil_append] at hm
      exact ⟨o', q, hm⟩
    exact ih (if deliver then some none else none) c st ss (i + 1) j o cap s
      (by omega) (hnext _) (fun e he => Nat.lt_succ_of_lt (hs e he)) hcap' hwithheld' hread'
  · simp only [ite_true]
    let p_code := (RPL_m).simulateP.code i c req x ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).tapes) ss (d.simCodeCoins i)
    let r1 := (plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
      (.simulator i .code) p_code).runFrom d.oracle s
    have hcap_all : totalReads (entries r1.journal) +
        totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
          (next (if deliver then some r1.result.1.1 else none)) c st r1.result.2 (i + 1) j o).runFrom d.oracle
          (install i r1.result.1.2 r1.final).1).journal) ≤ cap := by
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, ite_true, runFrom_mark,
        PTrace.runFrom, simPhaseCall_rpl_runFrom, HonestCall.Rev2.entries_append, entries_inl,
        ManySpend.RplHiddenW.entries_map_inr, entries_nil, List.append_nil, List.nil_append,
        List.cons_append, totalReads_append, totalReads_cons_event] at hcap
      exact hcap
    have hcap1 : totalReads (entries r1.journal) ≤ cap := Nat.le_trans (Nat.le_add_right _ _) hcap_all
    obtain ⟨cap', hsum, hinfo_eq, hsub⟩ :=
      plift_clean_exact d.oracle (.simulator i .code) p_code
        (fun w => .program i w.1.2 (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
          k Env d (next (if deliver then some w.1.1 else none)) c st w.2 (i + 1) j o))
        s cap hcap1
    have hcap_next : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some r1.result.1.1 else none)) c st r1.result.2 (i + 1) j o).runFrom d.oracle
        (install i r1.result.1.2 r1.final).1).journal) ≤ cap' := by
      dsimp only [r1, p_code] at hsum hcap_all ⊢; omega
    have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some r1.result.1.1 else none)) c st r1.result.2 (i + 1) j o).runFrom d.oracle
        (install i r1.result.1.2 r1.final).1).journal k := by
      rcases hwithheld with ⟨r, hr⟩
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, ite_true, runFrom_mark,
        PTrace.runFrom, simPhaseCall_rpl_runFrom, HonestCall.Rev2.entries_append, entries_inl,
        ManySpend.RplHiddenW.entries_map_inr, entries_nil, List.append_nil, List.nil_append,
        List.cons_append, List.mem_append, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hr
      rcases hr with h1 | (h2 | h3)
      · exact (plift_no_replyReturned d.oracle (.simulator i .code) p_code s k r false h1).elim
      · cases h2; omega
      · exact ⟨r, h3⟩
    have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next (if deliver then some r1.result.1.1 else none)) c st r1.result.2 (i + 1) j o).runFrom d.oracle
        (install i r1.result.1.2 r1.final).1).journal := by
      rcases hread with ⟨o', q, hm⟩
      simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, ite_true, runFrom_mark,
        PTrace.runFrom, simPhaseCall_rpl_runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append,
        RplHiddenW.auxOf_map_inr, auxOf, List.append_nil, List.nil_append, List.mem_append] at hm
      rcases hm with (h1 | h2) | h3
      · exact (plift_no_patchedRead_of_ne d.oracle (.simulator i .code) p_code s k
          (fun e he => by have := hs e he; omega) o' q h1).elim
      · exact (install_aux_no_patchedRead i _ _ o' q k h2).elim
      · exact ⟨o', q, h3⟩
    have hs' : ∀ e ∈ (install i r1.result.1.2 r1.final).1.patches, e.2.2 < i + 1 := by
      intro e he
      have hp_eq := (plift_runFrom_result_eq (Public := AspisRR.Public) (Request := ManySpend.Request)
        (Publication := Wire) (Ctx := Unit) d.oracle (.simulator i .code) p_code s).2.1
      rcases install_patches_owner i _ _ e he with hold | hnew
      · rw [hp_eq] at hold; exact Nat.lt_succ_of_lt (hs e hold)
      · rw [hnew]; exact Nat.lt_succ_self i
    cases cap' with
    | zero =>
      exfalso
      rcases hread' with ⟨o', q, hm⟩
      have hno_reads : ∀ {P0 Req Pub Q A Ctx R : Type} [DecidableEq Q]
          (H : Q → A) (t : PTrace P0 Req Pub Q A Ctx R) (s0 : OracleState Q A),
          totalReads (entries (t.runFrom H s0).journal) = 0 →
          ∀ o'' q'' k'', Aux.patchedRead o'' q'' k'' ∉ auxOf (t.runFrom H s0).journal := by
        intro P0 Req Pub Q A Ctx R _ H t
        induction t with
        | done v => intro s0 _ _ _ _ hm'; simp [PTrace.runFrom, auxOf] at hm'
        | read o'' q'' nxt iht => intro s0 h0; simp [PTrace.runFrom, entries_inl, totalReads] at h0
        | mark e nxt iht =>
          intro s0 h0; simp only [PTrace.runFrom, entries_inl, totalReads_cons_event] at h0
          exact iht s0 h0
        | program ow p nxt iht =>
          intro s0 h0 o'' q'' k'' hm'
          simp only [PTrace.runFrom, HonestCall.Rev2.entries_append, ManySpend.RplHiddenW.entries_map_inr, List.nil_append] at h0
          simp only [PTrace.runFrom, AspisRR.RealCoupling.auxOf_append, RplHiddenW.auxOf_map_inr, List.mem_append] at hm'
          rcases hm' with ha | hb
          · exact install_aux_no_patchedRead ow p s0 o'' q'' k'' ha
          · exact iht _ h0 o'' q'' k'' hb
      exact hno_reads d.oracle _ _ (Nat.eq_zero_of_le_zero hcap_next) o' q k hm
    | succ cap'' =>
      have hih := ih (if deliver then some r1.result.1.1 else none) c st r1.result.2 (i + 1) j o (cap'' + 1)
        (install i r1.result.1.2 r1.final).1 (by omega) (hnext _) hs' hcap_next hwithheld' hread'
      refine multiCleanHitAt_mono rows fallback serialize d.oracle (d.simSamplerCoins k) ?_ ?_ hih
      · rw [hinfo_eq]; rfl
      · intro q hq
        apply hsub q
        dsimp only [runCleanCap, forbiddenList] at hq ⊢
        rw [List.mem_append] at hq
        rcases hq with hr | hp
        · exact List.mem_append_left _ hr
        · exact List.mem_append_right _ (List.mem_append_right _ hp)

end CallLt
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.prefix_lockstep_call_lt
