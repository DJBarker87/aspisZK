import PoolInvocationEnv7
import E2EPoolDispatch32

/-!
# E2ESat3Writes — every logged WRITE of `processTraceAt7` targets one of the root's own accounts

Proves `processTraceAt7_writes_own_account`: for any successful top-level Pool invocation
`processTraceAt7 env program accounts data [] = .ok (.Ok (), log)` (all four handlers: native/SPL
initialize, checkpoint, deposit, terminal), every `Entry32.WRITE a start stop bytes ans ∈ log` has
`∃ i, Slice.index_usize accounts i = .ok a`.

Also defines the narrow SDK/runtime row `WriteOwnAccountBoundsRow` (ADOPTED by the owner, 11 Dec 2026), scoped
only to the root's own accounts at their positions in the root's log, and derives `WriteLogInBounds32`
from it (`writeLogInBounds32_of_own_row`).

No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Sat3.Writes

open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful32 AspisRefine.Pool.InvocationEnv7
open AspisRefine.State.Log5 AspisE2E.PoolDispatch32
open AspisRefine.NativeSol (TransferLamportsPostState)

private def WriteOwn30 {R : Type} (accounts : Slice solana_account_info.AccountInfo) : Entry R → Prop
  | .pool _ => True
  | .verifier _ => True
  | .WRITE a _ _ _ _ => ∃ i, Slice.index_usize accounts i = .ok a

private def WriteOwn32 {R : Type} (accounts : Slice solana_account_info.AccountInfo) : Entry32 R → Prop
  | .pool _ => True
  | .verifier _ => True
  | .TRANSFER_LAMPORTS _ _ _ _ => True
  | .WRITE a _ _ _ _ => ∃ i, Slice.index_usize accounts i = .ok a

private theorem liftEntry30_writeOwn {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (e : Entry R) (h : WriteOwn30 accounts e) : WriteOwn32 accounts (liftEntry30 e) := by
  cases e <;> exact h

private theorem bind_plain30_inv {R α β : Type}
    (m : Result α) (f : α → Trace R β) (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind (plain m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

private theorem bind_trace30_inv {R α β : Type}
    (t : Trace R α) (f : α → Trace R β) (s : List (Entry R)) (b : β) (sOut : List (Entry R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

private theorem plain30_ok_inv {R α : Type} (m : Result α) (s s' : List (Entry R)) (a : α)
    (h : plain m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain at h
  obtain ⟨a', hm, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩

private theorem from_residual_ne_ok {α E F : Type} (inst : core.convert.From F E) (err : E) (a : α) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α inst (core.result.Result.Err err) ≠ .ok (.Ok a) := by
  intro h
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨_, _, hOk⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective hOk

private theorem from_residual_pair_ne_ok {R E F : Type}
    (inst : core.convert.From F E) (err : E) (rt s : R) (init out : List (Entry R)) :
    StateT.bind
      (plain (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit inst (core.result.Result.Err err)))
      (fun r => plain (Result.ok (r, rt))) init ≠ .ok ((.Ok (), s), out) := by
  intro h
  obtain ⟨r, hr, hOk⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨hPair, _⟩ := plain30_ok_inv _ _ _ _ hOk
  have hrOk : r = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
  subst hrOk
  exact from_residual_ne_ok inst err () hr

private theorem write30_own_preserves {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (init out : List (Entry R))
    (ans : core.result.Result Unit solana_program_error.ProgramError)
    (hOwn : ∃ i, Slice.index_usize accounts i = .ok account)
    (h : AspisRefine.Pool.Combined30.write account start stop bytes init = .ok (ans, out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold AspisRefine.Pool.Combined30.write emit at h
  obtain ⟨_, _, heq⟩ := bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · simp only [List.mem_singleton] at he2
    subst he2
    exact hOwn

private theorem collect_preserves_writeOwn {R A S E : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (f : Result (A × (S × List E))) (record : E → Entry R)
    (hRec : ∀ x, WriteOwn30 accounts (record x))
    (init out : List (Entry R)) (res : A × S)
    (h : collect f record init = .ok (res, out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold collect at h
  obtain ⟨⟨a, s, calls⟩, _, heq⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at heq
  cases Result.ok_injective heq
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp he2
    exact hRec x

private theorem rootWrites_writeOwn {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (page : solana_account_info.AccountInfo) (w : pair_forest.RootPageWriteV1)
    (init out : List (Entry R))
    (hPage : ∃ i, Slice.index_usize accounts i = .ok page)
    (h : rootWrites page w init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold rootWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  cases w with
  | TwoRootPrefix pref =>
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    exact write30_own_preserves accounts _ _ _ _ _ _ _ hPage h hInit
  | AppendOne app =>
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r, mid, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
      cases Result.ok_injective hBad
    | Ok u =>
      cases u
      have hMid := write30_own_preserves accounts _ _ _ _ _ _ _ hPage hW1 hInit
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      exact write30_own_preserves accounts _ _ _ _ _ _ _ hPage h hMid
  | OneRootPrefix pref =>
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    exact write30_own_preserves accounts _ _ _ _ _ _ _ hPage h hInit

private theorem terminalWrites_writeOwn {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (marker_image : Array U8 208#usize) (created_marker_data_len : Option Usize)
    (init out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker_image created_marker_data_len init =
      .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold terminalWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨ai, hai, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨⟨page_index, page_write, page_error⟩, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai1, hai1, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai2, hai2, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
  | Ok len =>
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
    | Ok len1 =>
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
      | Ok len2 =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases b1 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨b2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases b2 with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨r3, mid1, hW3, h⟩ := bind_trace30_inv _ _ _ _ _ h
              cases r3 with
              | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
              | Ok u3 =>
                cases u3
                have hMid1 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨2#usize, hai⟩ hW3 hInit
                obtain ⟨r4, mid2, hW4, h⟩ := bind_trace30_inv _ _ _ _ _ h
                cases r4 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                | Ok u4 =>
                  cases u4
                  have hMid2 := rootWrites_writeOwn accounts _ _ _ _ ⟨page_index, hai1⟩ hW4 hMid1
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  exact write30_own_preserves accounts _ _ _ _ _ _ _ ⟨layout.marker_index, hai2⟩ h hMid2

private theorem initializeWrites_writeOwn {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1)
    (master_image : Array U8 384#usize) (lane_images : Slice (Array U8 768#usize))
    (init out : List (Entry R))
    (h : initializeWrites accounts created master_image lane_images init = .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold initializeWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
  | Ok b =>
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨ai, hai, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨r1, m1, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
      cases r1 with
      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
      | Ok u =>
        cases u; have hM1 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨_, hai⟩ hW1 hInit
        obtain ⟨i0, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨ai1, hai1, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r2, m2, hW2, h⟩ := bind_trace30_inv _ _ _ _ _ h
        cases r2 with
        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
        | Ok u =>
          cases u; have hM2 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i0, hai1⟩ hW2 hM1
          obtain ⟨i1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨ai2, hai2, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r3, m3, hW3, h⟩ := bind_trace30_inv _ _ _ _ _ h
          cases r3 with
          | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
          | Ok u =>
            cases u; have hM3 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i1, hai2⟩ hW3 hM2
            obtain ⟨i2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨ai3, hai3, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨r4, m4, hW4, h⟩ := bind_trace30_inv _ _ _ _ _ h
            cases r4 with
            | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
            | Ok u =>
              cases u; have hM4 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i2, hai3⟩ hW4 hM3
              obtain ⟨i3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨ai4, hai4, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨r5, m5, hW5, h⟩ := bind_trace30_inv _ _ _ _ _ h
              cases r5 with
              | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
              | Ok u =>
                cases u; have hM5 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i3, hai4⟩ hW5 hM4
                obtain ⟨i4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨ai5, hai5, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                obtain ⟨r6, m6, hW6, h⟩ := bind_trace30_inv _ _ _ _ _ h
                cases r6 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                | Ok u =>
                  cases u; have hM6 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i4, hai5⟩ hW6 hM5
                  obtain ⟨i5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨ai6, hai6, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  obtain ⟨r7, m7, hW7, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  cases r7 with
                  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                  | Ok u =>
                    cases u; have hM7 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i5, hai6⟩ hW7 hM6
                    obtain ⟨i6, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨ai7, hai7, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    obtain ⟨r8, m8, hW8, h⟩ := bind_trace30_inv _ _ _ _ _ h
                    cases r8 with
                    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                    | Ok u =>
                      cases u; have hM8 := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i6, hai7⟩ hW8 hM7
                      obtain ⟨i7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨ai8, hai8, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                      obtain ⟨r9, m9, hW9, h⟩ := bind_trace30_inv _ _ _ _ _ h
                      cases r9 with
                      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
                      | Ok u =>
                        cases u
                        obtain ⟨_, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                        subst hOutEq
                        exact write30_own_preserves accounts _ _ _ _ _ _ _ ⟨i7, hai8⟩ hW9 hM8

private theorem checkpointWrites_writeOwn {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (checkpoint master : solana_account_info.AccountInfo)
    (checkpoint_data_len : Usize)
    (checkpoint_image : Array U8 192#usize) (next_master_image : Array U8 384#usize)
    (init out : List (Entry R))
    (hCk : ∃ i, Slice.index_usize accounts i = .ok checkpoint)
    (hM : ∃ i, Slice.index_usize accounts i = .ok master)
    (h : checkpointWrites checkpoint master checkpoint_data_len checkpoint_image next_master_image init =
      .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold checkpointWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
    obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h
    exact absurd hBad (from_residual_ne_ok _ _ _)
  | Ok val =>
    have : cf = .Continue val := Result.ok_injective hcf.symm; subst cf
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases b1 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r1, mid, hW1, h⟩ := bind_trace30_inv _ _ _ _ _ h
        cases r1 with
        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
        | Ok u =>
          cases u
          have hMid := write30_own_preserves accounts _ _ _ _ _ _ _ hCk hW1 hInit
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          exact write30_own_preserves accounts _ _ _ _ _ _ _ hM h hMid

private theorem depositWrites_writeOwn {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (writable_page_index : Usize) (created_page_data_len : Option Usize)
    (mode : pair_forest.PairForestDepositPageModeV1) (inputs : pair_forest.DepositInputsV1)
    (init out : List (Entry R))
    (h : depositWrites accounts writable_page_index created_page_data_len mode inputs init =
      .ok (.Ok (), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold depositWrites at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨ai, hai, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨⟨page_index, page_write, page_error⟩, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨ai1, hai1, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
  | Ok len =>
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
    | Ok len1 =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨b1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r2, mid, hW2, h⟩ := bind_trace30_inv _ _ _ _ _ h
          cases r2 with
          | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases Result.ok_injective hBad
          | Ok u =>
            cases u
            have hMid := write30_own_preserves accounts _ _ _ _ _ _ _ ⟨_, hai⟩ hW2 hInit
            exact rootWrites_writeOwn accounts _ _ _ _ ⟨page_index, hai1⟩ h hMid

private theorem nativeInitializeTrace_writeOwn {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (initialization : state.PoolInitializationV1) (rent : solana_rent.Rent)
    (rt s : R) (init out : List (Entry R))
    (h : nativeInitializeTrace inst program_id accounts initialization rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold nativeInitializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
    exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
  | Ok u =>
    have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u1 =>
      have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u2 =>
        have : cf2 = .Continue u2 := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r3 with
        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
        | Ok plan =>
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
          | Ok image =>
            obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r5 with
            | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
            | Ok images =>
              obtain ⟨⟨r6, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
              have hMid := collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
              cases r6 with
              | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
              | Ok created =>
                obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r7 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok u7 =>
                  obtain ⟨r8, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                  have hr8 : r8 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                  subst hr8; subst hOutEq
                  exact initializeWrites_writeOwn accounts _ _ _ _ _ hW hMid

private theorem initializeTrace_writeOwn {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : initializeTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold initializeTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨b, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases b with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok val =>
      have : cf = .Continue val := Result.ok_injective hcf.symm; subst cf
      exact nativeInitializeTrace_writeOwn inst program_id accounts val rent rt s init out h hInit
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r with
    | Err err =>
      have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u =>
      have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
      obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r1 with
      | Err err =>
        have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u1 =>
        have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
        obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r2 with
        | Err err =>
          have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
          exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
        | Ok val =>
          have : cf2 = .Continue val := Result.ok_injective hcf2.symm; subst cf2
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, hcf3, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r3 with
          | Err err =>
            have : cf3 = .Break (.Err err) := Result.ok_injective hcf3.symm; subst cf3
            exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
          | Ok u3 =>
            have : cf3 = .Continue u3 := Result.ok_injective hcf3.symm; subst cf3
            obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨cf4, hcf4, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r4 with
            | Err err =>
              have : cf4 = .Break (.Err err) := Result.ok_injective hcf4.symm; subst cf4
              exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
            | Ok u4 =>
              have : cf4 = .Continue u4 := Result.ok_injective hcf4.symm; subst cf4
              obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
              obtain ⟨cf5, hcf5, h⟩ := bind_plain30_inv _ _ _ _ _ h
              cases r5 with
              | Err err =>
                have : cf5 = .Break (.Err err) := Result.ok_injective hcf5.symm; subst cf5
                exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
              | Ok u5 =>
                have : cf5 = .Continue u5 := Result.ok_injective hcf5.symm; subst cf5
                obtain ⟨r6, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r6 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok plan =>
                  obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                  cases r7 with
                  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                  | Ok image =>
                    obtain ⟨r8, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                    cases r8 with
                    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                    | Ok images =>
                      obtain ⟨⟨r9, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
                      have hMid := collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
                      cases r9 with
                      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                      | Ok created =>
                        obtain ⟨r10, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                        cases r10 with
                        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                        | Ok u10 =>
                          obtain ⟨r11, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                          obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                          have hr11 : r11 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                          subst hr11; subst hOutEq
                          exact initializeWrites_writeOwn accounts _ _ _ _ _ hW hMid

private theorem checkpointTrace_writeOwn {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : checkpointTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold checkpointTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨cf, hcf, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err =>
    have : cf = .Break (.Err err) := Result.ok_injective hcf.symm; subst cf
    exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
  | Ok u =>
    have : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨cf1, hcf1, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err =>
      have : cf1 = .Break (.Err err) := Result.ok_injective hcf1.symm; subst cf1
      exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
    | Ok u1 =>
      have : cf1 = .Continue u1 := Result.ok_injective hcf1.symm; subst cf1
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf2, hcf2, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err =>
        have : cf2 = .Break (.Err err) := Result.ok_injective hcf2.symm; subst cf2
        exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
      | Ok u2 =>
        have : cf2 = .Continue u2 := Result.ok_injective hcf2.symm; subst cf2
        obtain ⟨ai, hai, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨ai1, hai1, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf3, hcf3, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases r3 with
        | Err err =>
          have : cf3 = .Break (.Err err) := Result.ok_injective hcf3.symm; subst cf3
          exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
        | Ok u3 =>
          have : cf3 = .Continue u3 := Result.ok_injective hcf3.symm; subst cf3
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf4, hcf4, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err =>
            have : cf4 = .Break (.Err err) := Result.ok_injective hcf4.symm; subst cf4
            exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
          | Ok val =>
            have : cf4 = .Continue val := Result.ok_injective hcf4.symm; subst cf4
            obtain ⟨r5, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
            obtain ⟨cf5, hcf5, h⟩ := bind_plain30_inv _ _ _ _ _ h
            cases r5 with
            | Err err =>
              have : cf5 = .Break (.Err err) := Result.ok_injective hcf5.symm; subst cf5
              exact absurd h (from_residual_pair_ne_ok _ _ _ _ _ _)
            | Ok val1 =>
              have : cf5 = .Continue val1 := Result.ok_injective hcf5.symm; subst cf5
              obtain ⟨⟨r6, rt1⟩, mid, hCreate, h⟩ := bind_trace30_inv _ _ _ _ _ h
              have hMid := collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) init mid _ hCreate hInit
              cases r6 with
              | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
              | Ok created =>
                obtain ⟨r7, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
                cases r7 with
                | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
                | Ok len =>
                  obtain ⟨r8, mid2, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
                  obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
                  have hr8 : r8 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
                  subst hr8; subst hOutEq
                  exact checkpointWrites_writeOwn accounts _ _ _ _ _ _ _ ⟨_, hai1⟩ ⟨_, hai⟩ hW hMid

private theorem depositTrace_writeOwn {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (instruction_data : Slice U8)
    (rent : solana_rent.Rent) (rt s : R) (init out : List (Entry R))
    (h : depositTrace inst program_id accounts instruction_data rent rt init =
      .ok ((.Ok (), s), out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  unfold depositTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨r, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases r with
  | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
  | Ok inputs =>
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨r1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases r1 with
    | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
    | Ok selected =>
      rcases selected with ⟨mode, token_start, expected_accounts⟩
      obtain ⟨r2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases r2 with
      | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
      | Ok plan =>
        obtain ⟨⟨r3, rt1⟩, mid1, hPrep, h⟩ := bind_trace30_inv _ _ _ _ _ h
        have hMid1 := collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) init mid1 _ hPrep hInit
        cases r3 with
        | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
        | Ok prepared =>
          rcases prepared with ⟨writable_page_index, created_page_data_len, updated_native⟩
          obtain ⟨r4, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases r4 with
          | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
          | Ok plan1 =>
            obtain ⟨⟨r5, rt2⟩, mid2, hSettle, h⟩ := bind_trace30_inv _ _ _ _ _ h
            have hMid2 := collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) mid1 mid2 _ hSettle hMid1
            cases r5 with
            | Err err => obtain ⟨hBad, _⟩ := plain30_ok_inv _ _ _ _ h; cases congrArg Prod.fst (Result.ok_injective hBad)
            | Ok u5 =>
              obtain ⟨r6, mid3, hW, h⟩ := bind_trace30_inv _ _ _ _ _ h
              obtain ⟨hPair, hOutEq⟩ := plain30_ok_inv _ _ _ _ h
              have hr6 : r6 = .Ok () := congrArg Prod.fst (Result.ok_injective hPair)
              subst hr6; subst hOutEq
              exact depositWrites_writeOwn accounts _ _ _ _ _ _ hW hMid2

private theorem verifyTrace_writeOwn {R : Type}
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (current_slot : U64) (host : Unit) (init out : List (Entry R))
    (res : core.result.Result pair_forest.TerminalVerifiedV1 solana_program_error.ProgramError × Unit)
    (h : verifyTrace program_id accounts inputs layout current_slot host init = .ok (res, out))
    (hInit : ∀ e ∈ init, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn30 accounts e := by
  have hDisp : ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (i o : List (Entry R)) ans,
      dispatchTrace (R := R) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i = .ok (ans, o) →
      (∀ e ∈ i, WriteOwn30 accounts e) → ∀ e ∈ o, WriteOwn30 accounts e := by
    intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i o ans hd hi
    unfold dispatchTrace at hd
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hd
    obtain ⟨_, _, hd⟩ := bind_plain30_inv _ _ _ _ _ hd
    obtain ⟨cf, _, hd⟩ := bind_plain30_inv _ _ _ _ _ hd
    cases cf with
    | Break _ => obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ hd; subst hEq; exact hi
    | Continue _ =>
      obtain ⟨⟨_, _⟩, mid, hV, hd⟩ := bind_trace30_inv _ _ _ _ _ hd
      obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ hd; subst hEq
      exact collect_preserves_writeOwn accounts _ Entry.verifier (fun _ => trivial) i o _ hV hi
  have hHV : ∀ sf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 (i o : List (Entry R)) rr,
      hostVerify (R := R) sf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i = .ok (rr, o) →
      (∀ e ∈ i, WriteOwn30 accounts e) → ∀ e ∈ o, WriteOwn30 accounts e := by
    intro sf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 i o rr hh hi
    unfold hostVerify at hh
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hh
    obtain ⟨_, mid, hd, hh⟩ := bind_trace30_inv _ _ _ _ _ hh
    obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ hh; subst hEq
    exact hDisp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hi
  unfold verifyTrace at h
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
  cases hIdx : layout.verifier_checkpoint_index with
  | none =>
    simp only [hIdx] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨⟨_, _⟩, mid, hhv, h⟩ := bind_trace30_inv _ _ _ _ _ h
    have hMid := hHV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hhv hInit
    obtain ⟨cf, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases cf with
    | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases cf1 with
      | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases cf2 with
        | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases cf3 with
          | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
          | Continue _ => obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
  | some index =>
    simp only [hIdx] at h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    obtain ⟨⟨_, _⟩, mid, hhv, h⟩ := bind_trace30_inv _ _ _ _ _ h
    have hMid := hHV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hhv hInit
    obtain ⟨cf, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
    cases cf with
    | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
    | Continue _ =>
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      obtain ⟨cf1, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
      cases cf1 with
      | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
      | Continue _ =>
        obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        obtain ⟨cf2, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
        cases cf2 with
        | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
        | Continue _ =>
          obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          obtain ⟨cf3, _, h⟩ := bind_plain30_inv _ _ _ _ _ h
          cases cf3 with
          | Break _ => obtain ⟨_, _, h⟩ := bind_plain30_inv _ _ _ _ _ h; obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid
          | Continue _ => obtain ⟨_, hEq⟩ := plain30_ok_inv _ _ _ _ h; subst hEq; exact hMid

private theorem liftTrace30_preserves_own32 {R A : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (t : Trace R A) (init out : List (Entry32 R)) (a : A)
    (h : liftTrace30 t init = .ok (a, out))
    (hInit : ∀ e ∈ init, WriteOwn32 accounts e)
    (hBody : ∀ log30, t [] = .ok (a, log30) → ∀ e ∈ log30, WriteOwn30 accounts e) :
    ∀ e ∈ out, WriteOwn32 accounts e := by
  obtain ⟨log30, ht, rfl⟩ := liftTrace30_inv t init out a h
  intro e he
  rcases List.mem_append.mp he with he1 | he2
  · exact hInit e he1
  · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he2
    exact liftEntry30_writeOwn accounts e0 (hBody log30 ht e0 he0)

private theorem run32_writeOwn {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r s : R) (log : List (Entry32 R))
    (h : run32 inst program accounts data slot rent r [] = .ok ((.Ok (), s), log)) :
    ∀ e ∈ log, WriteOwn32 accounts e := by
  obtain ⟨inputs, layout, ready, plan, feePlan, created, r1, r2, verified, host1, master,
    image, l1, l2, l3, l4, _, hPrep, hVer, _, hSet, hFee, _, hW⟩ :=
    run32_stages inst program accounts data slot rent r s log h
  have h0 : ∀ e ∈ ([] : List (Entry32 R)), WriteOwn32 accounts e := by intro e he; cases he
  have h1 : ∀ e ∈ l1, WriteOwn32 accounts e :=
    liftTrace30_preserves_own32 accounts _ [] l1 _ hPrep h0 fun log30 ht =>
      collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
  have h2 : ∀ e ∈ l2, WriteOwn32 accounts e :=
    liftTrace30_preserves_own32 accounts _ l1 l2 _ hVer h1 fun log30 ht =>
      verifyTrace_writeOwn _ _ _ _ _ _ [] log30 _ ht (fun _ h => by cases h)
  have h3 : ∀ e ∈ l3, WriteOwn32 accounts e := by
    cases plan with
    | none =>
      obtain ⟨_, rfl⟩ := settleTrace32_none_inv inst r1 r2 accounts master layout.token_start l2 l3 hSet
      exact h2
    | some twpv =>
      cases twpv with
      | Spl p =>
        exact liftTrace30_preserves_own32 accounts _ l2 l3 _ hSet h2 fun log30 ht =>
          collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
      | Native p =>
        obtain ⟨_, va, da, _, _, _, rfl⟩ :=
          settleTrace32_native_inv inst r1 r2 accounts master layout.token_start p l2 l3 hSet
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h2 e he1
        · simp only [List.mem_singleton] at he2; subst he2; trivial
  have h4 : ∀ e ∈ l4, WriteOwn32 accounts e := by
    cases feePlan with
    | none => rw [← hFee.2]; exact h3
    | some fp =>
      cases fp with
      | Spl p =>
        exact liftTrace30_preserves_own32 accounts _ l3 l4 _ hFee h3 fun log30 ht =>
          collect_preserves_writeOwn accounts _ Entry.pool (fun _ => trivial) [] log30 _ ht (fun _ h => by cases h)
      | Native np =>
        obtain ⟨_, va, pa, _, _, _, rfl⟩ :=
          feeTrace32_native_inv inst r2 s accounts master layout.token_start inputs.withdrawal np l3 l4 hFee
        intro e he
        rcases List.mem_append.mp he with he1 | he2
        · exact h3 e he1
        · simp only [List.mem_singleton] at he2; subst he2; trivial
  exact liftTrace30_preserves_own32 accounts _ l4 log _ hW h4 fun log30 ht =>
    terminalWrites_writeOwn accounts _ _ _ _ _ [] log30 ht (fun _ h => by cases h)

/-- **Every logged WRITE of a successful `processTraceAt7` targets one of the root's own accounts.**
Covers all four Pool handlers (native/SPL initialize, checkpoint, deposit, terminal). -/
theorem processTraceAt7_writes_own_account (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (h : processTraceAt7 env program accounts data [] = .ok (.Ok (), log)) :
    ∀ a start stop bytes ans,
      Entry32.WRITE a start stop bytes ans ∈ log →
      ∃ i, Slice.index_usize accounts i = .ok a := by
  have hAll : ∀ e ∈ log, WriteOwn32 accounts e := by
    cases processTraceAt7_cases env program accounts data log h with
    | init rent log30 _ hInit hLogEq _ =>
      subst hLogEq
      have h30 := initializeTrace_writeOwn _ program accounts data rent () () [] log30 hInit
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOwn accounts e0 (h30 e0 he0)
    | checkpoint rent log30 _ hChk hLogEq _ =>
      subst hLogEq
      have h30 := checkpointTrace_writeOwn _ program accounts data rent () () [] log30 hChk
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOwn accounts e0 (h30 e0 he0)
    | deposit rent log30 _ hDep hLogEq _ =>
      subst hLogEq
      have h30 := depositTrace_writeOwn _ program accounts data rent () () [] log30 hDep
        (fun _ he => by cases he)
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact liftEntry30_writeOwn accounts e0 (h30 e0 he0)
    | terminal clock rent _ _ hRun _ =>
      exact run32_writeOwn _ program accounts data clock.slot rent () () log hRun
  intro a start stop bytes ans hMem
  exact hAll _ hMem

/-! ## Narrow SDK/runtime row for G2 (ADOPTED, 11 Dec 2026) -/

/-- **ADOPTED ROW (owner, 11 Dec 2026), `WriteOwnAccountBoundsRow`**, per root at its own accounts and log:
whenever the SDK helper `account_write.write_account_data_v1 a start stop bytes` returns `Ok ()` at log
position `p` on one of the root's own accounts `a = accts[i]`, the written range ends inside the data
that the model state holds for `a.key` after the earlier entries `p` of the same root.

Plain-words text (adopted by the owner on 11 Dec 2026):
"During a successful top-level Pool instruction on its own account list `accts`, whenever a write call
`account_write.write_account_data_v1(a, start, stop, bytes)` succeeds on an account `a` from `accts`,
the end offset `stop` does not exceed the current byte length of `a`'s data in the physical state after
the instruction's earlier CPIs and writes." -/
def WriteOwnAccountBoundsRow {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (accts : Slice solana_account_info.AccountInfo) (pre : PhysicalAccountState)
    (log : List (Entry32 R)) : Prop :=
  ∀ (p q : List (Entry32 R)) (i : Usize) a start stop bytes,
    log = p ++ Entry32.WRITE a start stop bytes (.Ok ()) :: q →
    Slice.index_usize accts i = .ok a →
    account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) →
    stop.val ≤ (fold32 u s v w lp pre p a.key).copied_data.deref.val.length

/-- **G2 from the candidate row and `processTraceAt7_writes_own_account`**: `WriteLogInBounds32` for any
successful top-level Pool root's log. -/
theorem writeLogInBounds32_of_own_row (env : InvocationSyscalls7)
    (program : solana_pubkey.Pubkey)
    (accts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (pre : PhysicalAccountState) (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7 env program accts data [] = .ok (.Ok (), log))
    (hRow : WriteOwnAccountBoundsRow u s v w lp accts pre log) :
    WriteLogInBounds32 u s v w lp pre log := by
  have hProv := (processTraceAt7_logged_writes_and_transfers_ok env program accts data log hTr).1
  have hOwn := processTraceAt7_writes_own_account env program accts data log hTr
  suffices hs : ∀ (l p : List (Entry32 processor.SolanaPoolCpiRuntimeV1)), log = p ++ l →
      WriteLogInBounds32 u s v w lp (fold32 u s v w lp pre p) l from
    hs log [] rfl
  intro l
  induction l with
  | nil => intro _ _; trivial
  | cons e rest ih =>
    intro p hlog
    refine ⟨?_, ?_⟩
    · cases e with
      | WRITE a start stop bytes ans =>
        cases ans with
        | Ok x =>
          cases x
          have hMem : Entry32.WRITE a start stop bytes (.Ok ()) ∈ log := by
            rw [hlog]; exact List.mem_append_right p List.mem_cons_self
          obtain ⟨i, hi⟩ := hOwn a start stop bytes (.Ok ()) hMem
          have hCall := (hProv a start stop bytes (.Ok ()) hMem).2
          exact hRow p rest i a start stop bytes hlog hi hCall
        | Err _ => trivial
      | pool _ => trivial
      | verifier _ => trivial
      | TRANSFER_LAMPORTS _ _ _ _ => trivial
    · have h2 := ih (p ++ [e]) (by rw [hlog]; simp)
      have hf : fold32 u s v w lp pre (p ++ [e]) = effect32 u s v w lp (fold32 u s v w lp pre p) e := by
        simp only [fold32, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hf] at h2
      exact h2

/-- Non-vacuity witness for `WriteOwnAccountBoundsRow` on a non-empty write log: when `accts` has
account `a` at index `0`, `pre a.key` has data length at least `stop.val`, and `log` consists of a
single successful write to `a`, `WriteOwnAccountBoundsRow` holds unconditionally (for any post-states). -/
theorem writeOwnAccountBoundsRow_nonvacuous {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (accts : Slice solana_account_info.AccountInfo) (pre : PhysicalAccountState)
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (hLen : stop.val ≤ (pre a.key).copied_data.deref.val.length) :
    WriteOwnAccountBoundsRow (R := R) u s v w lp accts pre [.WRITE a start stop bytes (.Ok ())] := by
  intro p q i a' start' stop' bytes' hlog _ _
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hlog
    cases hlog.1
    exact hLen
  | cons hd tl =>
    simp at hlog

#print axioms processTraceAt7_writes_own_account
#print axioms writeLogInBounds32_of_own_row
#print axioms writeOwnAccountBoundsRow_nonvacuous

end AspisE2E.Sat3.Writes
end
