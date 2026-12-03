import MultiRpl
import RplHiddenWPrefixAux

/-! Table-dispatched clean campaign trace, independence from call `k`, patched-length cap
(`≤ 120 * (b_calls - i)`, independent of `m`), and journal/owner invariants for
`ManySpend.MultiRpl.provider`. -/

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
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

section CleanRun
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

/-- Clean campaign trace for `MultiRpl.provider`: call `k` (if withheld & allowed) records
`callKInfo` and advances without installing call `k`'s patches; all other calls `i ≠ k`
execute `MultiRpl.phases.code` at their statement's row `Multi.lookup rows fallback x`. -/
def cleanCampaign (k : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed) :
    Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit →
    Unit → WalletStore → WalletStore → Nat → Nat → Nat → CleanTrace
  | .stop _, _, _, _, _, _, _ => .done
  | .ask q next, c, st, ss, i, j, o =>
    .read .requester q fun a =>
      cleanCampaign k Env d (next a) c (observeRead q a st) (observeRead q a ss) i j o
  | .prove x w next, c, st, ss, i, j, o =>
    extClean (.ownProver o)
      (if @decide ((RPL_m).base.relation x w) ((RPL_m).base.relationDecidable x w)
       then Env.ownProve c x w (d.ownCoins o) else .done none) st ss fun z =>
      cleanCampaign k Env d (next z.1) c z.2.1 z.2.2 i j (o + 1)
  | .submit code next, c, st, ss, i, j, o =>
    extClean .requester code st ss fun z =>
      extClean (.verifier j) (Env.verify z.1) z.2.1 z.2.2 fun v =>
        cleanCampaign k Env d (next v.1) c v.2.1 v.2.2 i (j + 1) o
  | .advance proposed next, c, st, ss, i, j, o =>
    cleanCampaign k Env d next (Env.contextStep c proposed) st ss i j o
  | .call r deliver next, c, st, ss, i, j, o =>
    let x := (RPL_m).base.publicOf d.family c r
    if i = k then
      if deliver then .done
      else if @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r) then
        .withheldCall x ss fun dig =>
          cleanCampaign k Env d (next none) c st (retainReads ss [(x.pubBytes, dig)]) (i + 1) j o
      else .done
    else
      if @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r) then
        liftProgClean (.simulator i .code)
          ((RPL_m).simulateP.code i c r x ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).tapes) ss (d.simCodeCoins i))
          fun w =>
            .program i w.1.2
              (cleanCampaign k Env d (next (if deliver then some w.1.1 else none)) c st w.2 (i + 1) j o)
      else
        cleanCampaign k Env d (next (if deliver then some none else none)) c st ss (i + 1) j o

theorem cleanCampaign_indep_k (k : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d1 d2 : HonestCall.Draw Unit Bytes State TSeed)
    (hown : d1.ownCoins = d2.ownCoins)
    (hsimS : ∀ i, i ≠ k → d1.simSamplerCoins i = d2.simSamplerCoins i)
    (hsimC : ∀ i, i ≠ k → d1.simCodeCoins i = d2.simCodeCoins i)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) :
    cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
      k Env d1 C c st ss i j o =
    cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
      k Env d2 C c st ss i j o := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih =>
    simp only [cleanCampaign]; congr 1; funext a; exact ih a c _ _ i j o
  | prove x w next ih =>
    simp only [cleanCampaign, hown]
    congr 1; funext z; exact ih z.1 c z.2.1 z.2.2 i j (o + 1)
  | submit code next ih =>
    simp only [cleanCampaign]
    congr 1; funext z; congr 1; funext v; exact ih v.1 c v.2.1 v.2.2 i (j + 1) o
  | advance proposed next ih =>
    simp only [cleanCampaign]; exact ih (Env.contextStep c proposed) st ss i j o
  | call r deliver next ih =>
    simp only [cleanCampaign]
    have hfam : d1.family = d2.family := Subsingleton.elim _ _
    rw [hfam]
    by_cases hik : i = k
    · simp only [hik, ite_true]
      cases deliver
      · simp only [Bool.false_eq_true, ite_false]
        cases @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
        · simp
        · simp only [ite_true]; congr 1; funext dig; exact ih none c st _ (k + 1) j o
      · simp
    · simp only [hik, ite_false, hsimS i hik, hsimC i hik]
      cases @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
      · simp only [Bool.false_eq_true, ite_false]; exact ih _ c st ss (i + 1) j o
      · simp only [ite_true]; congr 1; funext w; congr 1; exact ih _ c st w.2 (i + 1) j o

theorem cleanCampaign_patched_length_le (k b_calls : Nat)
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o cap : Nat) (s : OracleState Bytes State)
    (hC : CallsOK (fun m => m < b_calls) C i) :
    (runCleanCap cap d.oracle
      (cleanCampaign rows fallback entry side initial simInitial cost charges serialize exposed
        k Env d C c st ss i j o) s).patched.length ≤ 120 * (b_calls - i) := by
  induction C generalizing c st ss i j o cap s with
  | stop b => cases cap <;> simp [cleanCampaign, runCleanCap]
  | ask q next ih =>
    cases cap with
    | zero => simp [cleanCampaign, runCleanCap]
    | succ cap =>
      simp only [cleanCampaign, runCleanCap]
      exact ih (effective s.patches d.oracle q) c _ _ i j o cap _ (hC _)
  | prove x w next ih =>
    simp only [cleanCampaign]
    exact runCleanCap_extClean_patched_le cap d.oracle _ _ st ss _ s _
      (fun r st' ss' s' cap' _ => ih r c st' ss' i j (o + 1) cap' s' (hC r))
  | submit code next ih =>
    simp only [cleanCampaign]
    exact runCleanCap_extClean_patched_le cap d.oracle _ _ st ss _ s _
      (fun r1 st1 ss1 s1 cap1 _ =>
        runCleanCap_extClean_patched_le cap1 d.oracle _ _ st1 ss1 _ s1 _
          (fun r2 st2 ss2 s2 cap2 _ => ih r2 c st2 ss2 i (j + 1) o cap2 s2 (hC r2)))
  | advance proposed next ih =>
    simp only [cleanCampaign]
    exact ih (Env.contextStep c proposed) st ss i j o cap s hC
  | call r deliver next ih =>
    obtain ⟨hi, hnext⟩ := hC
    simp only [cleanCampaign]
    by_cases hik : i = k
    · simp only [hik, ite_true]
      cases deliver
      · simp only [Bool.false_eq_true, ite_false]
        cases @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
        · simp only [Bool.false_eq_true, ite_false]
          cases cap <;> simp [runCleanCap]
        · simp only [ite_true]
          cases cap with
          | zero => simp [runCleanCap]
          | succ cap =>
            simp only [runCleanCap]
            have h1 := ih none c st
              (retainReads ss [(((RPL_m).base.publicOf d.family c r).pubBytes,
                effective s.patches d.oracle ((RPL_m).base.publicOf d.family c r).pubBytes)])
              (k + 1) j o cap
              { s with reads := (((RPL_m).base.publicOf d.family c r).pubBytes, .requester) :: s.reads }
              (hik ▸ hnext none)
            exact h1.trans (Nat.mul_le_mul_left 120 (by omega))
      · cases cap <;> simp [runCleanCap]
    · simp only [hik, ite_false]
      cases @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
      · simp only [Bool.false_eq_true, ite_false]
        have h1 := ih (if deliver then some none else none) c st ss (i + 1) j o cap s
          (hnext (if deliver then some none else none))
        exact h1.trans (Nat.mul_le_mul_left 120 (by omega))
      · simp only [ite_true]
        let x := (RPL_m).base.publicOf d.family c r
        let jr := Multi.lookup rows fallback x
        let row := rows jr
        let P := P_all jr
        refine runCleanCap_liftProg_patched_le cap d.oracle _ _ _ s _ (fun s' cap' _ => ?_)
        cases cap' with
        | zero => simp [runCleanCap]
        | succ cap' =>
          simp only [runCleanCap, List.length_append, List.length_map]
          let w := evalProgram (effective s.patches d.oracle)
            ((RPL_m).simulateP.code i c r x ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).tapes)
              ss (d.simCodeCoins i))
          have hps : w.1.2.length ≤ 120 := by
            simp only [w, MultiRpl.provider, MultiRpl.phases, evalProgram]
            exact adapterProgram_patch_length_le pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
              P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
              (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x => row.ready x) x ss (d.simSamplerCoins i).simCoins ((d.simSamplerCoins i).tapes jr) _ _
          have htail := ih (if deliver then some w.1.1 else none) c st w.2 (i + 1) j o (cap' + 1)
            (install i w.1.2 s').1 (hnext (if deliver then some w.1.1 else none))
          have hsub : b_calls - i = (b_calls - (i + 1)) + 1 := by omega
          rw [hsub, Nat.mul_add, Nat.mul_one, Nat.add_comm (120 * (b_calls - (i + 1)))]
          exact Nat.add_le_add hps htail

theorem simPhaseCall_rpl_runFrom (i : Nat) (c : Unit) (r : ManySpend.Request) (x : AspisRR.Public)
    (ss : WalletStore) (sc cc : TSeed) (H : Bytes → State) (s : OracleState Bytes State) :
    (simPhaseCall (RPL_m) i c r x ss sc cc).runFrom H s =
    let r1 := (plift (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
      (.simulator i .code) ((RPL_m).simulateP.code i c r x (sc.simCoins, sc.tapes) ss cc)).runFrom H s
    let inst := install i r1.result.1.2 r1.final
    ⟨(r1.result.1.1, r1.result.2),
      .inl (.event (.samplerStarts i)) :: .inl (.event (.codeStarts i)) :: (r1.journal ++ inst.2.map Sum.inr),
      inst.1⟩ := by
  simp only [simPhaseCall, ptrace_bind_runFrom, PTrace.runFrom, MultiRpl.provider, MultiRpl.phases,
    plift, lift, embed, List.nil_append, List.append_nil]

private theorem external_no_real_reads_m {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (ho : match o with | .sampler _ | .code _ => False | _ => True)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State) :
    ∀ o' q a, Entry.read o' q a ∈ entries ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal →
      (match o' with | .sampler _ | .code _ => False | _ => True) := by
  induction p generalizing st ss s with
  | done r => intro _ _ _ hm; simp [external, embed, PTrace.runFrom, entries_nil] at hm
  | ask q0 next ih =>
    intro o' q a hm
    simp only [external, embed, entries_runFrom_read, List.mem_cons] at hm
    rcases hm with hhd | hrest
    · cases hhd; exact ho
    · exact ih (effective s.patches H q0) _ _ { s with reads := (q0, o) :: s.reads } o' q a hrest

private theorem external_no_patchedRead_of_owner_lt_m {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State) (b_calls : Nat)
    (hs : ∀ e ∈ s.patches, e.2.2 < b_calls) :
    (∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal → k < b_calls) ∧
    ((embed (external (RPL_m).base o p st ss)).runFrom H s).final.patches = s.patches := by
  induction p generalizing st ss s with
  | done r => exact ⟨fun _ _ _ hm => by simp [external, embed, PTrace.runFrom, auxOf] at hm, rfl⟩
  | ask q0 next ih =>
    have hstep := ih (effective s.patches H q0) (observeRead q0 (effective s.patches H q0) st)
      (observeRead q0 (effective s.patches H q0) ss)
      { s with reads := (q0, o) :: s.reads } hs
    refine ⟨fun o' q k hm => ?_, hstep.2⟩
    simp only [external, embed, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit; exact findPatch_owner_lt_of_all s.patches b_calls hs q0 pt hfp
    · exact hstep.1 o' q k hrest

private theorem ext_no_replyReturned_m {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State)
    (k : Nat) (r : Option Wire) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal := by
  induction p generalizing st ss s with
  | done v => simp [external, embed, PTrace.runFrom, entries_nil]
  | ask q0 next ih =>
    simp only [external, embed, entries_runFrom_read, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih _ _ _ _⟩

private theorem ext_no_patchedRead_of_ne_m {R : Type} (H : Bytes → State) (o : HonestCall.Origin)
    (p : Program Bytes State R) (st ss : WalletStore) (s : OracleState Bytes State)
    (k : Nat) (hs : ∀ e ∈ s.patches, e.2.2 ≠ k) :
    (∀ o' q, Aux.patchedRead o' q k ∉ auxOf ((embed (external (RPL_m).base o p st ss)).runFrom H s).journal) ∧
    ((embed (external (RPL_m).base o p st ss)).runFrom H s).final.patches = s.patches := by
  induction p generalizing st ss s with
  | done v => exact ⟨fun _ _ hm => by simp [external, embed, PTrace.runFrom, auxOf] at hm, rfl⟩
  | ask q0 next ih =>
    have hstep := ih (effective s.patches H q0) (observeRead q0 (effective s.patches H q0) st)
      (observeRead q0 (effective s.patches H q0) ss) { s with reads := (q0, o) :: s.reads } hs
    refine ⟨fun o' q hm => ?_, hstep.2⟩
    simp only [external, embed, PTrace.runFrom, auxOf_cons_inl, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hhit | hrest
    · cases hfp : findPatch s.patches q0 with
      | none => rw [hfp] at hhit; simp [auxOf] at hhit
      | some pt =>
        rw [hfp] at hhit; simp only [auxOf, List.mem_singleton] at hhit
        cases hhit
        exact hs _ (findPatch_mem_patches s.patches q0 pt hfp) rfl
    · exact hstep.1 o' q hrest

theorem simJournal_no_real_reads
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (d : HonestCall.Draw Unit Bytes State TSeed) :
    ∀ o q a, Entry.read o q a ∈ entries (simJournal (RPL_m) Env () C d) →
      (match o with | .sampler _ | .code _ => False | _ => True) := by
  suffices h : ∀ (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State),
      ∀ o' q a, Entry.read o' q a ∈ entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal →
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
    · exact external_no_real_reads_m rows fallback entry side initial simInitial cost charges serialize exposed
        d.oracle (.ownProver o) trivial _ st ss s o' q a h1
    · exact ih _ c _ _ i j (o + 1) _ o' q a h3
  | submit code next ih =>
    intro c st ss i j o s o' q a hm
    simp only [pscheduled, ptrace_bind_runFrom, PTrace.runFrom, HonestCall.Rev2.entries_append, entries_inl, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with h1 | (h2 | h4)
    · exact external_no_real_reads_m rows fallback entry side initial simInitial cost charges serialize exposed
        d.oracle .requester trivial code st ss s o' q a h1
    · exact external_no_real_reads_m rows fallback entry side initial simInitial cost charges serialize exposed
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
      cases hdec : @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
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
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (b_calls : Nat) (hC : CallsBelow b_calls C)
    (d : HonestCall.Draw Unit Bytes State TSeed) :
    ∀ o q k, Aux.patchedRead o q k ∈ auxOf (simJournal (RPL_m) Env () C d) → k < b_calls := by
  suffices h : ∀ (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
      (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State),
      CallsOK (fun m => m < b_calls) C i →
      (∀ e ∈ s.patches, e.2.2 < b_calls) →
      ∀ o' q k, Aux.patchedRead o' q k ∈ auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal →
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
        cases hhit; exact findPatch_owner_lt_of_all s.patches b_calls hs q0 pt hfp
    · exact ih (effective s.patches d.oracle q0) c _ _ i j o { s with reads := (q0, .requester) :: s.reads } (hC _) hs o' q k hrest
  | prove x w next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := external_no_patchedRead_of_owner_lt_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.ownProver o) _ st ss s b_calls hs
    rcases hm with ha | hb
    · exact h1 o' q k ha
    · exact ih _ c _ _ i j (o + 1) _ (hC _) (h2 ▸ hs) o' q k hb
  | submit code next ih =>
    intro c st ss i j o s hC hs o' q k hm
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, auxOf, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := external_no_patchedRead_of_owner_lt_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle .requester code st ss s b_calls hs
    obtain ⟨h3, h4⟩ := external_no_patchedRead_of_owner_lt_m rows fallback entry side initial simInitial cost charges serialize exposed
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
    simp only [pscheduled, ptrace_bind_runFrom, AspisRR.RealCoupling.auxOf_append, List.mem_append] at hm
    rcases hm with hcall | hrest
    · simp only [pcheckedCall, runFrom_mark, auxOf_cons_inl] at hcall
      cases hdec : @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
      · simp [hdec, runFrom_mark, PTrace.runFrom, auxOf] at hcall
      · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          AspisRR.RealCoupling.auxOf_append, auxOf_cons_inl, RplHiddenW.auxOf_map_inr, List.mem_append] at hcall
        rcases hcall with (h1 | h2) | h3
        · exact plift_no_patchedRead_of_owner_lt d.oracle (.simulator i .code) _ s b_calls hs o' q k h1
        · exact False.elim (install_aux_no_patchedRead _ _ _ o' q k h2)
        · simp [PTrace.runFrom, auxOf] at h3
    · have hs_after : ∀ e ∈ ((pcheckedCall (RPL_m) .simulated d i c r st ss).runFrom d.oracle s).final.patches, e.2.2 < b_calls := by
        intro e he
        simp only [pcheckedCall, runFrom_mark] at he
        cases hdec : @decide ((RPL_m).base.allowed c r) ((RPL_m).base.allowedDecidable c r)
        · simp only [hdec, Bool.false_eq_true, ite_false, runFrom_mark, PTrace.runFrom] at he
          exact hs e he
        · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom, PTrace.runFrom] at he
          have hp_eq := (plift_runFrom_result_eq (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
            d.oracle (.simulator i .code)
            ((RPL_m).simulateP.code i c r ((RPL_m).base.publicOf d.family c r)
              ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).tapes) ss (d.simCodeCoins i)) s).2.1
          rcases install_patches_owner i _ _ e he with hold | hnew
          · rw [hp_eq] at hold; exact hs e hold
          · rw [hnew]; exact hi
      simp only [runFrom_mark, auxOf_cons_inl] at hrest
      exact ih _ c _ _ (i + 1) j o _ (hnext _) hs_after o' q k hrest

theorem no_replyReturned_lt
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State)
    (k : Nat) (hki : k < i) (r : Option Wire) (del : Bool) :
    Entry.event (.replyReturned k r del) ∉
      entries ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal := by
  induction C generalizing c st ss i j o s with
  | stop b => simp [pscheduled, PTrace.runFrom, entries_inl]
  | ask q0 next ih =>
    simp only [pscheduled, entries_runFrom_read, List.mem_cons, not_or]
    exact ⟨fun h => (by cases h), ih _ c _ _ i j o _ hki⟩
  | prove x w next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, List.mem_append, List.mem_cons, not_or]
    refine ⟨ext_no_replyReturned_m rows fallback entry side initial simInitial cost charges serialize exposed
        d.oracle (.ownProver o) _ st ss s k r del,
      fun h => (by cases h), ih _ c _ _ i j (o + 1) _ hki⟩
  | submit code next ih =>
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, HonestCall.Rev2.entries_append,
      entries_inl, List.mem_append, List.mem_cons, not_or]
    refine ⟨ext_no_replyReturned_m rows fallback entry side initial simInitial cost charges serialize exposed
        d.oracle .requester code st ss s k r del,
      ext_no_replyReturned_m rows fallback entry side initial simInitial cost charges serialize exposed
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
    cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
    · simp [hdec, runFrom_mark, PTrace.runFrom, entries_inl, entries_nil] at hm
    · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
        HonestCall.Rev2.entries_append, entries_inl, ManySpend.RplHiddenW.entries_map_inr, entries_nil,
        List.append_nil, List.cons_append, List.mem_cons, Entry.event.injEq, reduceCtorEq, false_or] at hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact plift_no_replyReturned d.oracle (.simulator i .code) _ s k r del h1
      · simp [PTrace.runFrom, entries_nil] at h2

theorem no_patchedRead_of_ne_k
    (Env : Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit TSeed)
    (d : HonestCall.Draw Unit Bytes State TSeed)
    (C : Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) (s : OracleState Bytes State)
    (k : Nat) (hki : k < i) (hs : ∀ e ∈ s.patches, e.2.2 ≠ k) :
    ∀ o' q, Aux.patchedRead o' q k ∉
      auxOf ((pscheduled (RPL_m) Env (fun _ => .simulated) d C c st ss i j o).runFrom d.oracle s).journal := by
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
        cases hhit; exact hs _ (findPatch_mem_patches s.patches q0 pt hfp) rfl
    · exact ih _ c _ _ i j o { s with reads := (q0, .requester) :: s.reads } hki hs o' q hrest
  | prove x w next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, AspisRR.RealCoupling.auxOf_append, auxOf_cons_inl, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := ext_no_patchedRead_of_ne_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.ownProver o) _ st ss s k hs
    rcases hm with ha | hb
    · exact h1 o' q ha
    · exact ih _ c _ _ i j (o + 1) _ hki (h2 ▸ hs) o' q hb
  | submit code next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, AspisRR.RealCoupling.auxOf_append, auxOf_cons_inl, List.mem_append] at hm
    obtain ⟨h1, h2⟩ := ext_no_patchedRead_of_ne_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle .requester code st ss s k hs
    obtain ⟨h3, h4⟩ := ext_no_patchedRead_of_ne_m rows fallback entry side initial simInitial cost charges serialize exposed
      d.oracle (.verifier j) _ _ _ _ k (h2 ▸ hs)
    rcases hm with ha | (hb | hc)
    · exact h1 o' q ha
    · exact h3 o' q hb
    · exact ih _ c _ _ i (j + 1) o _ hki (by rw [h4, h2]; exact hs) o' q hc
  | advance proposed next ih =>
    intro o' q hm
    simp only [pscheduled, runFrom_mark, auxOf_cons_inl] at hm
    exact ih (Env.contextStep c proposed) st ss i j o s hki hs o' q hm
  | call req deliver next ih =>
    intro o' q hm
    simp only [pscheduled, ptrace_bind_runFrom, runFrom_mark, AspisRR.RealCoupling.auxOf_append, auxOf_cons_inl, List.mem_append] at hm
    rcases hm with hcall | hrest
    · simp only [pcheckedCall, runFrom_mark, auxOf_cons_inl] at hcall
      cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
      · simp [hdec, runFrom_mark, PTrace.runFrom, auxOf] at hcall
      · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom,
          AspisRR.RealCoupling.auxOf_append, auxOf_cons_inl, RplHiddenW.auxOf_map_inr, List.mem_append] at hcall
        rcases hcall with (h1 | h2) | h3
        · exact plift_no_patchedRead_of_ne d.oracle (.simulator i .code) _ s k hs o' q h1
        · exact install_aux_no_patchedRead _ _ _ o' q k h2
        · simp [PTrace.runFrom, auxOf] at h3
    · have hs_after : ∀ e ∈ ((pcheckedCall (RPL_m) .simulated d i c req st ss).runFrom d.oracle s).final.patches, e.2.2 ≠ k := by
        intro e he
        simp only [pcheckedCall, runFrom_mark] at he
        cases hdec : @decide ((RPL_m).base.allowed c req) ((RPL_m).base.allowedDecidable c req)
        · simp only [hdec, Bool.false_eq_true, ite_false, runFrom_mark, PTrace.runFrom] at he
          exact hs e he
        · simp only [hdec, ite_true, runFrom_mark, ptrace_bind_runFrom, simPhaseCall_rpl_runFrom, PTrace.runFrom] at he
          have hp_eq := (plift_runFrom_result_eq (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
            d.oracle (.simulator i .code)
            ((RPL_m).simulateP.code i c req ((RPL_m).base.publicOf d.family c req)
              ((d.simSamplerCoins i).simCoins, (d.simSamplerCoins i).tapes) ss (d.simCodeCoins i)) s).2.1
          rcases install_patches_owner i _ _ e he with hold | hnew
          · rw [hp_eq] at hold; exact hs e hold
          · rw [hnew]; omega
      exact ih _ c _ _ (i + 1) j o _ (by omega) hs_after o' q hrest

end CleanRun
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.cleanCampaign_indep_k
#print axioms ManySpend.MultiRpl.HiddenW.cleanCampaign_patched_length_le
#print axioms ManySpend.MultiRpl.HiddenW.simJournal_no_real_reads
#print axioms ManySpend.MultiRpl.HiddenW.simJournal_patchedRead_owner_lt
#print axioms ManySpend.MultiRpl.HiddenW.no_replyReturned_lt
#print axioms ManySpend.MultiRpl.HiddenW.no_patchedRead_of_ne_k
