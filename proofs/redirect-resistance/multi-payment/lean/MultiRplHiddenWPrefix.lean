import MultiRplHiddenWCallLt

/-! Full prefix lockstep (`prefix_lockstep`) and `hiddenReadWithheldAt_implies_cleanHit`
for `ManySpend.MultiRpl.provider`. -/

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

section Prefix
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

private theorem ext_no_replyReturned_p {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State)
    (k : Nat) (r : Option Wire) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done v => simp [external, embed, PTrace.runFrom, entries_nil]
  | ask q0 next ih =>
    simp only [external, embed, entries_runFrom_read, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih _ _ _ _⟩

private theorem ext_no_patchedRead_lt_p {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State) (b : Nat)
    (hs : ∀ e ∈ s.patches, e.2.2 < b) :
    (∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal → k < b) ∧
    ((embed (external (RPL_m).base o p st ss)).runFrom H s).final.patches = s.patches := by
  induction p generalizing st ss s with
  | done v => exact ⟨fun _ _ _ hm => by simp [external, embed, PTrace.runFrom, auxOf] at hm, rfl⟩
  | ask q0 next ih =>
    have hstep := ih (effective s.patches H q0) (observeRead q0 (effective s.patches H q0) st)
      (observeRead q0 (effective s.patches H q0) ss) { s with reads := (q0, o) :: s.reads } hs
    refine ⟨fun o' q k hm => ?_, hstep.2⟩
    simp only [external, embed, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit; exact findPatch_owner_lt_of_all s.patches b hs q0 pt hfp
    · exact hstep.1 o' q k hrest

theorem prefix_lockstep
    (k b_calls : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o cap : Nat) (s : OracleState Bytes State)
    (hik : i ≤ k) (hC : CallsOK (fun m => m < b_calls) C i)
    (hs : ∀ e ∈ s.patches, e.2.2 < i)
    (hnoclash : ∀ m, k < m → m < b_calls →
      ¬ ∃ w, SelectedKeys (d.simSamplerCoins k).simCoins w ∧ SelectedKeys (d.simSamplerCoins m).simCoins w)
    (hcap : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal) ≤ cap)
    (hwithheld : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal k)
    (hread : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal) :
    MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins k)
      (runCleanCap cap d.oracle
        (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
          k Env d C c st ss i j o) s) := by
  induction C generalizing c st ss i j o cap s with
  | stop b =>
    rcases hread with ⟨o', q, hm⟩; simp [pscheduled, PTrace.runFrom, auxOf] at hm
  | ask q0 next ih =>
    cases cap with
    | zero =>
      simp only [pscheduled, entries_runFrom_read, totalReads_cons_read] at hcap; omega
    | succ cap =>
      have hcap' : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
          (next (effective s.patches d.oracle q0)) c
          (observeRead q0 (effective s.patches d.oracle q0) st)
          (observeRead q0 (effective s.patches d.oracle q0) ss) i j o).runFrom d.oracle
          { s with reads := (q0, .requester) :: s.reads }).journal) ≤ cap := by
        simp only [pscheduled, entries_runFrom_read, totalReads_cons_read] at hcap
        exact Nat.le_of_succ_le_succ hcap
      have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
          (next (effective s.patches d.oracle q0)) c
          (observeRead q0 (effective s.patches d.oracle q0) st)
          (observeRead q0 (effective s.patches d.oracle q0) ss) i j o).runFrom d.oracle
          { s with reads := (q0, .requester) :: s.reads }).journal k := by
        rcases hwithheld with ⟨r, hr⟩
        simp only [pscheduled, entries_runFrom_read, List.mem_cons] at hr
        rcases hr with hhd | hrest
        · cases hhd
        · exact ⟨r, hrest⟩
      have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
          (next (effective s.patches d.oracle q0)) c
          (observeRead q0 (effective s.patches d.oracle q0) st)
          (observeRead q0 (effective s.patches d.oracle q0) ss) i j o).runFrom d.oracle
          { s with reads := (q0, .requester) :: s.reads }).journal := by
        rcases hread with ⟨o', q, hm⟩
        simp only [pscheduled, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
        rcases hm with hhit | hrest
        · cases hfp : findPatch s.patches q0 with
          | none => rw [hfp] at hhit; simp [auxOf] at hhit
          | some pt =>
            rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
            cases hhit; have hlt := findPatch_owner_lt_of_all s.patches i hs q0 pt hfp; omega
        · exact ⟨o', q, hrest⟩
      have hih := ih (effective s.patches d.oracle q0) c _ _ i j o cap { s with reads := (q0, .requester) :: s.reads }
        hik (hC _) hs hcap' hwithheld' hread'
      refine multiCleanHitAt_mono rows fallback serialize d.oracle (d.simSamplerCoins k) ?_ ?_ hih
      · rfl
      · intro q hq; simp only [cleanCampaign, runCleanCap, forbiddenList]; rw [List.cons_append]; exact List.mem_cons_of_mem q0 hq
  | prove x0 w next ih =>
    let p_prove : Program Bytes State (Option Wire) :=
      if @decide ((RPL_m).base.relation x0 w) ((RPL_m).base.relationDecidable x0 w)
      then Env.ownProve c x0 w (d.ownCoins o) else .done none
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, totalReads_append, totalReads_cons_event] at hcap
    have hcap1 : totalReads (entries ((embed (external (RPL_m).base (.ownProver o) p_prove st ss)).runFrom d.oracle s).journal) ≤ cap := by
      dsimp only [p_prove]; omega
    obtain ⟨cap', hsum, hinfo_eq, hsub⟩ := ext_clean_exact_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.ownProver o) p_prove st ss _ s cap hcap1
    let r1 := (embed (external (RPL_m).base (.ownProver o) p_prove st ss)).runFrom d.oracle s
    have hcap2 : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r1.result.1) c r1.result.2.1 r1.result.2.2 i j (o + 1)).runFrom d.oracle r1.final).journal) ≤ cap' := by
      dsimp only [r1, p_prove] at hsum ⊢; omega
    have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r1.result.1) c r1.result.2.1 r1.result.2.2 i j (o + 1)).runFrom d.oracle r1.final).journal k := by
      rcases hwithheld with ⟨r, hr⟩
      simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
        entries_inl, List.mem_append, List.mem_cons] at hr
      rcases hr with h1 | (h2 | h3)
      · exact (ext_no_replyReturned_p rows fallback entry side initial simInitial cost charges serialize exposed
          d.oracle (.ownProver o) p_prove st ss s k r false h1).elim
      · cases h2
      · exact ⟨r, h3⟩
    obtain ⟨hno1, hpat1⟩ := ext_no_patchedRead_lt_p rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.ownProver o) p_prove st ss s i hs
    have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r1.result.1) c r1.result.2.1 r1.result.2.2 i j (o + 1)).runFrom d.oracle r1.final).journal := by
      rcases hread with ⟨o', q, hm⟩
      simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
      rcases hm with h1 | h2
      · have hlt := hno1 o' q k h1; omega
      · exact ⟨o', q, h2⟩
    have hih := ih r1.result.1 c r1.result.2.1 r1.result.2.2 i j (o + 1) cap' r1.final hik (hC _)
      (by rw [hpat1]; exact hs) hcap2 hwithheld' hread'
    exact multiCleanHitAt_mono rows fallback serialize d.oracle (d.simSamplerCoins k) hinfo_eq hsub hih
  | submit code next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, totalReads_append, totalReads_cons_event] at hcap
    have hcap1 : totalReads (entries ((embed (external (RPL_m).base .requester code st ss)).runFrom d.oracle s).journal) ≤ cap := by omega
    obtain ⟨cap1, hsum1, hinfo1, hsub1⟩ := ext_clean_exact_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle .requester code st ss _ s cap hcap1
    let r1 := (embed (external (RPL_m).base .requester code st ss)).runFrom d.oracle s
    have hcap2 : totalReads (entries ((embed (external (RPL_m).base (.verifier j)
        (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final).journal) ≤ cap1 := by
      dsimp only [r1] at hsum1 ⊢; omega
    obtain ⟨cap2, hsum2, hinfo2, hsub2⟩ := ext_clean_exact_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2 _ r1.final cap1 hcap2
    let r2 := (embed (external (RPL_m).base (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2)).runFrom d.oracle r1.final
    have hcap3 : totalReads (entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final).journal) ≤ cap2 := by
      dsimp only [r1, r2] at hsum1 hsum2 ⊢; omega
    have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final).journal k := by
      rcases hwithheld with ⟨r, hr⟩
      simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
        entries_inl, List.mem_append, List.mem_cons] at hr
      rcases hr with h1 | (h2 | (h3 | h4))
      · exact (ext_no_replyReturned_p rows fallback entry side initial simInitial cost charges serialize exposed
          d.oracle .requester code st ss s k r false h1).elim
      · exact (ext_no_replyReturned_p rows fallback entry side initial simInitial cost charges serialize exposed
          d.oracle (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2 r1.final k r false h2).elim
      · cases h3
      · exact ⟨r, h4⟩
    obtain ⟨hno1, hpat1⟩ := ext_no_patchedRead_lt_p rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle .requester code st ss s i hs
    obtain ⟨hno2, hpat2⟩ := ext_no_patchedRead_lt_p rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.verifier j) (Env.verify r1.result.1) r1.result.2.1 r1.result.2.2 r1.final i (hpat1 ▸ hs)
    have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        (next r2.result.1) c r2.result.2.1 r2.result.2.2 i (j + 1) o).runFrom d.oracle r2.final).journal := by
      rcases hread with ⟨o', q, hm⟩
      simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
      rcases hm with h1 | (h2 | h3)
      · have hlt := hno1 o' q k h1; omega
      · have hlt := hno2 o' q k h2; omega
      · exact ⟨o', q, h3⟩
    have hih := ih r2.result.1 c r2.result.2.1 r2.result.2.2 i (j + 1) o cap2 r2.final hik (hC _)
      (by rw [hpat2, hpat1]; exact hs) hcap3 hwithheld' hread'
    exact multiCleanHitAt_mono rows fallback serialize d.oracle (d.simSamplerCoins k)
      (hinfo1.trans hinfo2) (fun q hq => hsub1 q (hsub2 q hq)) hih
  | advance proposed next ih =>
    simp only [pscheduled, runFrom_mark, entries_inl, totalReads_cons_event] at hcap
    have hwithheld' : Withheld ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        next (Env.contextStep c proposed) st ss i j o).runFrom d.oracle s).journal k := by
      rcases hwithheld with ⟨r, hr⟩
      simp only [pscheduled, runFrom_mark, entries_inl, List.mem_cons] at hr
      rcases hr with hhd | hrest
      · cases hhd
      · exact ⟨r, hrest⟩
    have hread' : ∃ o' q, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d
        next (Env.contextStep c proposed) st ss i j o).runFrom d.oracle s).journal := by
      rcases hread with ⟨o', q, hm⟩
      simp only [pscheduled, runFrom_mark, auxOf_cons_inl] at hm; exact ⟨o', q, hm⟩
    exact ih (Env.contextStep c proposed) st ss i j o cap s hik hC hs hcap hwithheld' hread'
  | call req deliver next ih =>
    obtain ⟨_, hnext⟩ := hC
    by_cases heq : i = k
    · subst heq
      cases deliver with
      | true =>
        exfalso
        rcases hwithheld with ⟨r, hr⟩
        simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
          entries_inl, List.mem_append, List.mem_cons] at hr
        rcases hr with hcall | (hret | hrest)
        · simp only [pcheckedCall, runFrom_mark, entries_inl, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hcall
          cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
          · simp [hdec, runFrom_mark, PTrace.runFrom, entries_inl, entries_nil] at hcall
          · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
              HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
              List.append_nil, List.cons_append, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hcall
            rcases List.mem_append.mp hcall with h1 | h2
            · exact plift_no_replyReturned d.oracle (.simulator i .code) _ s i r false h1
            · simp [PTrace.runFrom, entries_nil] at h2
        · cases hret
        · exact no_replyReturned_lt rows fallback entry side initial simInitial cost charges serialize exposed
            Env d (next _) c _ _ (i + 1) j o _ i (Nat.lt_succ_self i) r false hrest
      | false =>
        cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
        · exfalso
          rcases hread with ⟨o', q, hm⟩
          simp only [pscheduled, ptrace_bind_runFrom, pcheckedCall, hdec, Bool.false_eq_true, ite_false,
            runFrom_mark, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, auxOf, List.nil_append] at hm
          exact no_patchedRead_of_ne_k rows fallback entry side initial simInitial cost charges serialize exposed
            Env d (next none) c st ss (i + 1) j o s i (Nat.lt_succ_self i)
            (fun e he => Nat.ne_of_lt (hs e he)) o' q hm
        · exact callK_allowed_withheld rows fallback entry side initial simInitial cost charges serialize exposed
            i b_calls Env d req next c st ss j o cap s hnext hs hdec hnoclash hcap hread
    · exact prefix_lockstep_call_lt rows fallback entry side initial simInitial cost charges serialize exposed
        k b_calls Env d req deliver next c st ss i j o cap s (by omega) hnext hs hcap hwithheld hread ih

theorem hiddenReadWithheldAt_implies_cleanHit
    (b_calls cap : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (hC : CallsBelow b_calls C)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (k : Nat)
    (hnoclash : ∀ m, k < m → m < b_calls →
      ¬ ∃ w, SelectedKeys (d.simSamplerCoins k).simCoins w ∧ SelectedKeys (d.simSamplerCoins m).simCoins w)
    (hcap : totalReads (entries (simJournal (RPL_m) Env () C d)) ≤ cap)
    (hhw : HiddenReadWithheldAt k (simJournal (RPL_m) Env () C d)) :
    MultiCleanHitAt rows fallback serialize d.oracle (d.simSamplerCoins k)
      (runCleanCap cap d.oracle
        (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
          k Env d C () initial simInitial 0 0 0) OracleState.empty) := by
  rcases hhw with ⟨o', q, hpr, hwithheld⟩
  exact prefix_lockstep rows fallback entry side initial simInitial cost charges serialize exposed
    k b_calls Env d C () initial simInitial 0 0 0 cap OracleState.empty
    (Nat.zero_le k) hC (fun _ hm => by simp [OracleState.empty] at hm)
    hnoclash hcap hwithheld ⟨o', q, hpr⟩

end Prefix
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.prefix_lockstep
#print axioms ManySpend.MultiRpl.HiddenW.hiddenReadWithheldAt_implies_cleanHit
