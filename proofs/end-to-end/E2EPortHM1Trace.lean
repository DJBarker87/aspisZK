import E2EPortHM1Funs

/-!
# E2EPortHM1Trace: M1, every logged CPI of a successful Pool invocation answered `Ok`

Task M1 of `docs/end-to-end/F16-PORTH-RESULT.md` section 13.3.  `processTraceAt7S_cpiOk`: if
`processTraceAt7S env program accounts data [] = .ok (.Ok (), log)` then `Entry32CpiOk e` for every `e` of `log`.
The four handlers (native and SPL initialize, checkpoint, deposit, terminal) are covered through the dispatcher
inversion `processTraceAt7_casesS` and, for the terminal handler, the stage decomposition `run32_stagesS`.  The stage
lemmas `<stage>_pres` are proved by the tactic `tstep` on the translated trace definitions; the CPI-issuing stages
(`collect`) use the function-level lemmas of `E2EPortHM1Funs` with the logged runtimes (`loggedPres`,
`loggedVerifierPres`).  No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.M1

open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result
open AspisRefine.Pool.Logged28 AspisE2E.PortH.G3
open AspisRefine.Pool.Combined30 AspisRefine.State.Log5

/-! ## The logged runtimes preserve "every recorded call answered Ok" -/

def OkLogS {R : Type} (st : R × List (CallRecord R)) : Prop := ∀ c ∈ st.2, CallSucceeded c

def OkLogV {V : Type} (st : V × List (VerifierRecord V)) : Prop :=
  ∀ c ∈ st.2, (match c with | .invoke_for_return_data _ _ _ _ ans => resOk ans)

theorem okLogS_nil {R : Type} (r : R) : OkLogS (r, ([] : List (CallRecord R))) := by
  intro c hc; cases hc

theorem okLogV_nil {V : Type} (r : V) : OkLogV (r, ([] : List (VerifierRecord V))) := by
  intro c hc; cases hc

theorem appendCall_pres {R A : Type} {before : R} {log : List (CallRecord R)}
    {call : Result (A × R)} {record : R → R → A → CallRecord R} {a : A} {st' : R × List (CallRecord R)}
    (h : appendCall before log call record = .ok (a, st')) (hp : ∀ c ∈ log, CallSucceeded c)
    (okA : A → Prop) (hrec : ∀ b af x, okA x → CallSucceeded (record b af x)) (ha : okA a) :
    ∀ c ∈ st'.2, CallSucceeded c := by
  unfold appendCall at h
  obtain ⟨⟨a', after⟩, _, h⟩ := bindInv h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  intro c hc
  simp only [List.mem_append, List.mem_singleton] at hc
  rcases hc with hc | rfl
  · exact hp c hc
  · exact hrec _ _ _ ha

theorem loggedPres {R : Type} (inst : processor.PoolCpiRuntimeV1 R) : OkPres (logged inst) OkLogS where
  inv := by
    intro st i infos r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke st.1 i infos) (fun b a x => CallRecord.invoke b a i infos x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invS := by
    intro st i infos seeds r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_signed st.1 i infos seeds) (fun b a x => CallRecord.invoke_signed b a i infos seeds x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invC := by
    intro st i infos k r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_copy_v1 st.1 i infos k) (fun b a x => CallRecord.invoke_copy_v1 b a i infos k x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invC2 := by
    intro st i infos k1 k2 r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_copy_two_v1 st.1 i infos k1 k2) (fun b a x => CallRecord.invoke_copy_two_v1 b a i infos k1 k2 x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invSC := by
    intro st i infos seeds k r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_v1 st.1 i infos seeds k) (fun b a x => CallRecord.invoke_signed_copy_v1 b a i infos seeds k x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invSCO := by
    intro st i infos seeds k1 k2 r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_owner_and_account_v1 st.1 i infos seeds k1 k2) (fun b a x => CallRecord.invoke_signed_copy_owner_and_account_v1 b a i infos seeds k1 k2 x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr
  invSC2 := by
    intro st i infos seeds k1 k2 r st' h hp hr
    have h' : appendCall st.1 st.2 (inst.invoke_signed_copy_two_v1 st.1 i infos seeds k1 k2) (fun b a x => CallRecord.invoke_signed_copy_two_v1 b a i infos seeds k1 k2 x) = Result.ok (r, st') := h
    exact appendCall_pres h' hp (fun x => resOk x) (fun _ _ _ hx => hx) hr

theorem loggedVerifierPres {V : Type} (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V) :
    OkPresV (loggedVerifier inst) OkLogV where
  inv := by
    intro st i infos r st' h hp hr
    have h' : (do let (answer, after) ← inst.invoke_for_return_data_v1 st.1 i infos
                  ok (answer, (after, st.2 ++ [VerifierRecord.invoke_for_return_data st.1 after i infos answer]))) =
              Result.ok (r, st') := h
    obtain ⟨⟨a', after⟩, _, h2⟩ := bindInv h'
    have h3 := Result.ok_injective h2
    simp only [Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact hp c hc
    · exact hr

/-! ## Collected stages -/

def QL {R : Type} (l : List (Entry R)) : Prop := ∀ e ∈ l, EntryCpiOk e

theorem collectPool_pres {R : Type} {X : Type}
    {f : Result (core.result.Result X solana_program_error.ProgramError × (R × List (CallRecord R)))}
    (hf : ∀ a st, f = .ok (a, st) → resOk a → OkLogS st)
    {init out : List (Entry R)} {res : core.result.Result X solana_program_error.ProgramError × R}
    (hQ : QL init) (h : collect f Entry.pool init = .ok (res, out)) : resOk res.1 → QL out := by
  intro hr
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, hfe, h⟩ := bindInv h
  dsimp only [Aeneas.Std.uncurry] at h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hc := hf _ _ hfe hr
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hQ e he
  · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
    exact hc c hcm

theorem collectVer_pres {X : Type}
    {f : Result (core.result.Result X solana_program_error.ProgramError × (Unit × List (VerifierRecord Unit)))}
    (hf : ∀ a st, f = .ok (a, st) → resOk a → OkLogV st)
    {R : Type} {init out : List (Entry R)} {res : core.result.Result X solana_program_error.ProgramError × Unit}
    (hQ : QL init) (h : collect f Entry.verifier init = .ok (res, out)) : resOk res.1 → QL out := by
  intro hr
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, hfe, h⟩ := bindInv h
  dsimp only [Aeneas.Std.uncurry] at h
  have h2 := Result.ok_injective h
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  have hc := hf _ _ hfe hr
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hQ e he
  · obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp he
    exact hc c hcm

/-! ## Trace-level inversion lemmas and the stepping tactic -/

theorem bindT {R α β : Type} {t : Trace R α} {f : α → Trace R β} {s : List (Entry R)} {b : β}
    {sOut : List (Entry R)} (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bindInv h
  exact ⟨a, s', ht, hf⟩

theorem plainInv {R α : Type} {m : Result α} {s s' : List (Entry R)} {a : α}
    (h : plain m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain at h
  obtain ⟨a', hm, heq⟩ := bindInv h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

theorem write_pres {R : Type} {account : solana_account_info.AccountInfo} {start stop : Usize}
    {bytes : Slice U8} {init out : List (Entry R)}
    {ans : core.result.Result Unit solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.write account start stop bytes init = .ok (ans, out)) :
    resOk ans → QL out := by
  intro _
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨a, _, heq⟩ := bindInv h
  have h2 := Result.ok_injective heq
  simp only [Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hQ e he
  · simp only [List.mem_singleton] at he
    subst he; exact trivial

syntax "tcall" : tactic
syntax "tleaf" : tactic

set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic|
  (obtain ⟨hmm, rfl⟩ := plainInv h
   have hb := Result.ok_injective hmm
   simp only [Prod.mk.injEq] at hb
   obtain ⟨rfl, rfl⟩ := hb
   first | exact hQ | exact (hr : False).elim | exact hP hr | exact absurd hr (by assumption)))

set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic|
  (obtain ⟨hmm, rfl⟩ := plainInv h
   have hb := Result.ok_injective hmm
   subst hb
   first | exact hQ | exact (hr : False).elim | exact hP hr | exact absurd hr (by assumption)))

set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic|
  (obtain ⟨hmm, rfl⟩ := plainInv h
   exact absurd hr (fromResidualNotOk _ _ _ hmm)))

set_option hygiene false in
macro "tstep" : tactic => `(tactic|
  first
  | tleaf
  | (replace h := bindT h
     obtain ⟨_a, _s, hm, h⟩ := h
     try tcall
     try (obtain ⟨hmm, rfl⟩ := plainInv hm)
     try (obtain ⟨_x, _y, hxy⟩ : ∃ x y, _a = (x, y) := ⟨_a.1, _a.2, rfl⟩
          subst hxy)
     try (rcases branchInv _ _ hmm with ⟨u, rfl, rfl⟩ | ⟨e, rfl, rfl⟩)
     try (have hnr := fromResidualNotOk _ _ _ hmm)
     try (dsimp only [Aeneas.Std.uncurry] at h)
     try (split at h; subst_vars)
     try (have hQ := hP trivial; clear hP))
  | (split at h; subst_vars; try (have hQ := hP trivial; clear hP))
  | (dsimp only [Aeneas.Std.uncurry] at h))

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := write_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact write_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem rootWrites_pres {R : Type} {x0 : AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.pair_forest.RootPageWriteV1} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.rootWrites x0 x1 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.rootWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := rootWrites_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact rootWrites_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem terminalWrites_pres {R : Type} {x0 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.pair_forest.PairForestSpendLayoutV1} {x2 : AspisX2.aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1} {x3 : AspisX2.pair_forest.TerminalVerifiedV1} {x4 : Aeneas.Std.Array Aeneas.Std.U8 208#usize} {x5 : Option Aeneas.Std.Usize} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.terminalWrites x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.terminalWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := terminalWrites_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact terminalWrites_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem initializeWrites_pres {R : Type} {x0 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.pair_forest.InitializeCreatedV1} {x2 : Aeneas.Std.Array Aeneas.Std.U8 384#usize} {x3 : Aeneas.Std.Slice (Aeneas.Std.Array Aeneas.Std.U8 768#usize)} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.State.Log5.initializeWrites x0 x1 x2 x3 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.initializeWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := initializeWrites_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact initializeWrites_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem checkpointWrites_pres {R : Type} {x0 : AspisX2.solana_account_info.AccountInfo} {x1 : AspisX2.solana_account_info.AccountInfo} {x2 : Aeneas.Std.Usize} {x3 : Aeneas.Std.Array Aeneas.Std.U8 192#usize} {x4 : Aeneas.Std.Array Aeneas.Std.U8 384#usize} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.State.Log5.checkpointWrites x0 x1 x2 x3 x4 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.checkpointWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := checkpointWrites_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact checkpointWrites_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem depositWrites_pres {R : Type} {x0 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x1 : Aeneas.Std.Usize} {x2 : Option Aeneas.Std.Usize} {x3 : AspisX2.pair_forest.PairForestDepositPageModeV1} {x4 : AspisX2.pair_forest.DepositInputsV1} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.State.Log5.depositWrites x0 x1 x2 x3 x4 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.depositWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := depositWrites_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact depositWrites_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem create_initialize_accounts_v1Trace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.InitializePlanV1} {x4 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest.InitializeCreatedV1 AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.create_initialize_accounts_v1Trace x0 x1 x2 x3 x4 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.create_initialize_accounts_v1Trace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_create_initialize_accounts_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := create_initialize_accounts_v1Trace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact create_initialize_accounts_v1Trace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem create_native_initialize_accounts_v1Trace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.InitializePlanV1} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest.InitializeCreatedV1 AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.create_native_initialize_accounts_v1Trace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.create_native_initialize_accounts_v1Trace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_create_native_initialize_accounts_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := create_native_initialize_accounts_v1Trace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact create_native_initialize_accounts_v1Trace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem create_checkpoint_account_if_needed_v1Trace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1} {x4 : AspisX2.processor.FreshPdaPreparationV1} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result (Option AspisX2.account_write.AccountCopyV1) AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.create_checkpoint_account_if_needed_v1Trace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.create_checkpoint_account_if_needed_v1Trace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_create_checkpoint_account_if_needed_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := create_checkpoint_account_if_needed_v1Trace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact create_checkpoint_account_if_needed_v1Trace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem prepare_deposit_writable_page_v1Trace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.pair_forest.PairForestDepositPageModeV1} {x6 : Bool} {x7 : Aeneas.Std.Usize} {x8 : AspisX2.solana_rent.Rent} {x9 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result (Aeneas.Std.Usize × Option Aeneas.Std.Usize × Option Aeneas.Std.U64) AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.prepare_deposit_writable_page_v1Trace x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.prepare_deposit_writable_page_v1Trace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_prepare_deposit_writable_page_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := prepare_deposit_writable_page_v1Trace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact prepare_deposit_writable_page_v1Trace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem settle_deposit_transfer_v1Trace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : R} {x3 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x4 : Aeneas.Std.Usize} {x5 : AspisX2.pair_forest.DepositTransferPlanV1} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.settle_deposit_transfer_v1Trace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.settle_deposit_transfer_v1Trace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_settle_deposit_transfer_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := settle_deposit_transfer_v1Trace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact settle_deposit_transfer_v1Trace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem prepareTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.TerminalInputsV1} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result (AspisX2.pair_forest.PairForestSpendLayoutV1 × AspisX2.nullifier.PlannedPairForestNullifierMarkerV1 × Option AspisX2.pair_forest.TerminalWithdrawalPlanV1 × Option AspisX2.pair_forest.TerminalWithdrawalPlanV1 × Option Aeneas.Std.Usize) AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.prepareTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.prepareTrace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_prepare_terminal_marker_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := prepareTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact prepareTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem settleTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : R} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : Aeneas.Std.Usize} {x5 : Option AspisX2.pair_forest.TerminalWithdrawalPlanV1} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.settleTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.settleTrace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_settle_terminal_withdrawal_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := settleTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact settleTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem feeTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : R} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : Aeneas.Std.Usize} {x5 : Bool} {x6 : AspisX2.pair_forest.TerminalWithdrawalPlanV1} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.feeTrace x0 x1 x2 x3 x4 x5 x6 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.feeTrace at h
  exact collectPool_pres (fun a st hf hr' => pair_forest_settle_terminal_fee_v1_pres (loggedPres _) (okLogS_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := feeTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact feeTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem verifierStageS_pres {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.solana_account_info.AccountInfo} {x6 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x9 : Unit} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.PortS.verifierStageS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.PortS.verifierStageS at h
  exact collectVer_pres (fun a st hf hr' => pair_forest_dispatch_invoke_pair_forest_terminal_with_runtime_v1_pres (loggedVerifierPres _) (okLogV_nil _) hf hr') hQ h hr

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := verifierStageS_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact verifierStageS_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem dispatchTraceS_pres {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : solana_pubkey.Pubkey} {x2 : AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x6 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x7 : AspisX2.solana_account_info.AccountInfo} {x8 : AspisX2.solana_account_info.AccountInfo} {x9 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x10 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x11 : Aeneas.Std.U64} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.PortS.dispatchTraceS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 init = .ok (r, out)) : resOk r → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.PortS.dispatchTraceS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := dispatchTraceS_pres hQ hm))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact dispatchTraceS_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem hostVerifyS_pres {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : AspisX2.pair_forest.SolanaPairForestTerminalHostV1} {x2 : solana_pubkey.Pubkey} {x3 : AspisX2.solana_account_info.AccountInfo} {x4 : AspisX2.solana_account_info.AccountInfo} {x5 : AspisX2.solana_account_info.AccountInfo} {x6 : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1} {x7 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x8 : AspisX2.solana_account_info.AccountInfo} {x9 : AspisX2.solana_account_info.AccountInfo} {x10 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x11 : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1} {x12 : Aeneas.Std.U64} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1 AspisX2.solana_program_error.ProgramError × AspisX2.pair_forest.SolanaPairForestTerminalHostV1}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.PortS.hostVerifyS x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.PortS.hostVerifyS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := hostVerifyS_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact hostVerifyS_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem verifyTraceS_pres {R : Type} {x0 : AspisE2E.PortH.TerminalSpec} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.pair_forest.TerminalInputsV1} {x4 : AspisX2.pair_forest.PairForestSpendLayoutV1} {x5 : Aeneas.Std.U64} {x6 : Unit} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result AspisX2.pair_forest.TerminalVerifiedV1 AspisX2.solana_program_error.ProgramError × Unit}
    (hQ : QL init) (h : AspisRefine.Pool.Combined30.PortS.verifyTraceS x0 x1 x2 x3 x4 x5 x6 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.Pool.Combined30.PortS.verifyTraceS at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := verifyTraceS_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact verifyTraceS_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem nativeInitializeTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : AspisX2.state.PoolInitializationV1} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.nativeInitializeTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.nativeInitializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := nativeInitializeTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact nativeInitializeTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem initializeTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : Aeneas.Std.Slice Aeneas.Std.U8} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.initializeTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.initializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := initializeTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact initializeTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem checkpointTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : Aeneas.Std.Slice Aeneas.Std.U8} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.checkpointTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.checkpointTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := checkpointTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact checkpointTrace_pres hQ h hr)

set_option maxHeartbeats 2000000 in
theorem depositTrace_pres {R : Type} {x0 : AspisX2.processor.PoolCpiRuntimeV1 R} {x1 : solana_pubkey.Pubkey} {x2 : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo} {x3 : Aeneas.Std.Slice Aeneas.Std.U8} {x4 : AspisX2.solana_rent.Rent} {x5 : R} {init out : List (Entry R)} {r : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError × R}
    (hQ : QL init) (h : AspisRefine.State.Log5.depositTrace x0 x1 x2 x3 x4 x5 init = .ok (r, out)) : resOk r.1 → QL out := by
  intro hr
  unfold AspisRefine.State.Log5.depositTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  repeat' tstep

set_option hygiene false in
macro_rules | `(tactic| tcall) => `(tactic| (have hP := depositTrace_pres hQ hm; rcases _a with ⟨_, _⟩; try dsimp only at hP))
set_option hygiene false in
macro_rules | `(tactic| tleaf) => `(tactic| exact depositTrace_pres hQ h hr)

/-! ## The four handlers of a successful Pool invocation -/

open AspisRefine.Pool.Combined32 AspisRefine.Pool.Combined32.PortS AspisRefine.Pool.Combined30.PortS
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS AspisX2.PortS
open AspisE2E.PortH

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def Q32 {R : Type} (l : List (Entry32 R)) : Prop := ∀ e ∈ l, Entry32CpiOk e

theorem liftEntry30_cpiOk {R : Type} (e : Entry R) (h : EntryCpiOk e) : Entry32CpiOk (liftEntry30 e) := by
  cases e <;> exact h

theorem QL_nil {R : Type} : QL ([] : List (Entry R)) := by
  intro e he; cases he

theorem Q32_nil {R : Type} : Q32 ([] : List (Entry32 R)) := by
  intro e he; cases he

theorem liftTrace30_Q32 {R A : Type} {t : Trace R A} {initial out : List (Entry32 R)} {a : A}
    (h : liftTrace30 t initial = .ok (a, out)) (hI : Q32 initial)
    (hT : ∀ log30, t [] = .ok (a, log30) → QL log30) : Q32 out := by
  obtain ⟨log30, ht, rfl⟩ := liftTrace30_inv t initial out a h
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact hI e he
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact liftEntry30_cpiOk e0 (hT log30 ht e0 he0)

theorem run32S_cpiOk {sp : TerminalSpec} {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (log : List (Entry32 R))
    (h : run32S (sp := sp) inst program accounts data slot rent r [] = .ok ((.Ok (), s), log)) :
    Q32 log := by
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, master,
    image, l1, l2, l3, l4, _, hPrep, hVer, _, hSet, hFee, _, hW⟩ :=
    (run32_stagesS (sp := sp)) inst program accounts data slot rent r s log h
  have h1 : Q32 l1 :=
    liftTrace30_Q32 hPrep Q32_nil fun log30 ht => prepareTrace_pres QL_nil ht trivial
  have h2 : Q32 l2 :=
    liftTrace30_Q32 hVer h1 fun log30 ht => verifyTraceS_pres QL_nil ht trivial
  have h3 : Q32 l3 := by
    cases plan with
    | none =>
      obtain ⟨_, rfl⟩ := settleTrace32_none_inv inst r1 r2 accounts master layout.token_start l2 l3 hSet
      exact h2
    | some twpv =>
      cases twpv with
      | Spl p =>
        exact liftTrace30_Q32 hSet h2 fun log30 ht => settleTrace_pres QL_nil ht trivial
      | Native p =>
        obtain ⟨_, va, da, _, _, hTr, rfl⟩ :=
          settleTrace32_native_inv inst r1 r2 accounts master layout.token_start p l2 l3 hSet
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h2 e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          exact trivial
  have h4 : Q32 l4 := by
    cases feePlan with
    | none =>
      rw [← hFee.2]; exact h3
    | some fp =>
      cases fp with
      | Spl p =>
        exact liftTrace30_Q32 hFee h3 fun log30 ht => feeTrace_pres QL_nil ht trivial
      | Native np =>
        obtain ⟨_, va, pa, _, _, hTr, rfl⟩ :=
          feeTrace32_native_inv inst r2 s accounts master layout.token_start inputs.withdrawal np l3 l4 hFee
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h3 e he1
        · simp only [List.mem_singleton] at he2
          subst he2
          exact trivial
  exact liftTrace30_Q32 hW h4 fun log30 ht => terminalWrites_pres QL_nil ht trivial

/-- **M1.**  In a successful Pool invocation (any of the four handlers, native SOL or SPL) every logged CPI
answered `Ok`: the handlers propagate a failed CPI answer by `?`, so a run that returns `Ok ()` contains no
failed CPI.  This is the analogue of `processTraceAt7_logged_writes_and_transfers_okS` for CPI entries. -/
theorem processTraceAt7S_cpiOk {sp : TerminalSpec} (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7S (sp := sp) env program accounts data [] = .ok (.Ok (), log)) :
    ∀ e ∈ log, Entry32CpiOk e := by
  cases (processTraceAt7_casesS (sp := sp)) env program accounts data log h with
  | init rent log30 _ hInit hLogEq _ =>
    subst hLogEq
    have hq := initializeTrace_pres (QL_nil) hInit trivial
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact liftEntry30_cpiOk e0 (hq e0 he0)
  | checkpoint rent log30 _ hChk hLogEq _ =>
    subst hLogEq
    have hq := checkpointTrace_pres (QL_nil) hChk trivial
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact liftEntry30_cpiOk e0 (hq e0 he0)
  | deposit rent log30 _ hDep hLogEq _ =>
    subst hLogEq
    have hq := depositTrace_pres (QL_nil) hDep trivial
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact liftEntry30_cpiOk e0 (hq e0 he0)
  | terminal clock rent _ _ hRun _ =>
    exact run32S_cpiOk solana program accounts data clock.slot rent () () log hRun

#print axioms processTraceAt7S_cpiOk

end AspisE2E.PortH.M1
