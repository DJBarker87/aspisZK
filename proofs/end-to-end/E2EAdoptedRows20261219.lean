import E2EHarvestProposedRuntimeRows
import E2EHarvestMasterSequence
import E2EHarvestConcreteTx
import E2ETheoremA4

/-!
# E2EAdoptedRows20261219 — Owner-Adopted Rows (19 Dec 2026) and `SourceStartClean`

Defines the two narrow rows adopted by the owner on 19 Dec 2026 to discharge `AUDIT-B13` items V1
and V2, together with non-trivial consistency models, refutation examples, and the refactored
`SourceStartClean` / `pathLedger_of_deployed_history_clean` derivation (removing `boxFromVec` and
`hInitBody` from `SourceStart`):

1. **V1 (`StdBoxArrayFromVec8Preserve`)** — **owner adopted 19 Dec 2026**:
   Narrow Rust stdlib preservation-only row for `alloc::vec::Vec::into_boxed_slice` followed by
   `<Box<[T; 8]> as core::convert::TryFrom<Box<[T]>>>::try_from`. Asserts element-order
   preservation (`arr.val = v.val`) conditioned on both calls returning `.ok` / `.ok (.Ok arr)`;
   makes NO allocation-success or totality claim.
2. **V2 (`SignedCopyOwnerAndAccountReadbackRow32`)** — **owner adopted 19 Dec 2026**:
   Agave signed-CPI readback row mirroring the 14 Dec 2026 `SignedCopyCpiReadbackRow32`, for
   `invoke_signed_copy_owner_and_account_v1` records in committed Pool `AS8I` (`initialize`) root
   logs. Directly derives `ProducerReadbackFor IndexedInitCopyRecord` and
   `InitializeCreatedCopyFaithful`, eliminating `indexedBodyRows` (`SourceStart.hInitBody`) from
   the headline theorems.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.Adopted20261219

open Classical
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine AspisRefine.Stage2 AspisRefine.Semantic AspisRefine.Payment AspisRefine.Adapter
open AspisRefine.Pool AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Combined32
open AspisRefine.Pool.Faithful31 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7 AspisRefine.Pool.InvocationEnv7.PortS
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6 AspisRefine.Pool.VaultConfig.Write6.PortS
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultCons.Trace6 AspisRefine.NativeSol
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Fold8
open AspisX2.PortS
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisBlitzRustEmb AspisBlitzRustFinal AspisBlitzRustClean
open AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin AspisE2E.CodecBridge
open AspisE2E.AsmGlue.Custody
open AspisE2E.ForestBase AspisE2E.CheckpointRoots AspisE2E.CheckpointRoots.PortS
open AspisE2E.LeafTreeCore AspisE2E.PoolLedgerRefinement AspisE2E.Assembly.DS AspisE2E.Assembly.DS.PortS AspisE2E.Close
open AspisE2E.UtxoConservation AspisE2E.CampaignConservation AspisE2E.CostK
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.RuntimeNP AspisE2E.PortH.Night.Sha
open AspisE2E.PortH.G1 AspisE2E.PortH.G2 AspisE2E.PortH.G3 AspisE2E.PortH.G4 AspisE2E.PortH.L5
open AspisE2E.PortH.CampaignTrace AspisE2E.PortH.ProposedRuntime
open AspisE2E.DriverReplay (project)
open AspisE2E.TheoremA

local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-! ## 1. V1: `StdBoxArrayFromVec8Preserve` (owner adopted 19 Dec 2026) -/

/-- Parametric form of `StdBoxArrayFromVec8Preserve` over arbitrary interpretations of
`Vec::into_boxed_slice` and `<Box<[T; 8]> as TryFrom<Box<[T]>>>::try_from`, used for the
consistency model and refutation example. -/
def StdBoxArrayFromVec8PreserveParam (T : Type)
    (intoBox : alloc.vec.Vec T → Result (Slice T))
    (tryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T))) : Prop :=
  ∀ (v : alloc.vec.Vec T) (s : Slice T) (arr : Array T 8#usize),
    intoBox v = .ok s →
    tryFrom s = .ok (.Ok arr) →
    arr.val = v.val

/-- **owner adopted 19 Dec 2026**: Narrow Rust stdlib value-preservation row for converting a
`Vec<T>` to `Box<[T]>` and then to `Box<[T; 8]>`.

Rust source citations:
- `alloc/src/vec/mod.rs` (`Vec::<T, A>::into_boxed_slice`): shrinks/moves the vector's live
  elements into a `Box<[T]>` without altering element order or values.
- `alloc/src/boxed/convert.rs` (`impl<T, const N: usize> TryFrom<Box<[T]>> for Box<[T; N]>`):
  checks `boxed_slice.len() == N`; when equal, returns `Ok(Box<[T; N]>)` pointing to the same
  `N` elements in order; otherwise returns `Err(boxed_slice)`.

Covers: value/order preservation (`arr.val = v.val`) conditioned on both calls returning `.ok` /
`.ok (.Ok arr)`.
Does not cover: allocation success, totality, or any claim that either call returns `.ok`. -/
def StdBoxArrayFromVec8Preserve (T : Type) : Prop :=
  StdBoxArrayFromVec8PreserveParam T
    (alloc.vec.Vec.into_boxed_slice alloc.alloc.Global)
    (BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from 8#usize)

/-- Bridge to the existing `BoxArrayFromVec8` predicate in `E2ECheckpointRootInvariant`. -/
theorem boxArrayFromVec8_of_adopted {T : Type}
    (h : StdBoxArrayFromVec8Preserve T) : BoxArrayFromVec8 T :=
  h

/-- **Non-trivial consistency model for `StdBoxArrayFromVec8Preserve`**:
for any inhabited type `T`, constructive `intoBox` (extracting `v`'s underlying slice) and
`tryFrom` (succeeding with `Ok arr` iff `s.val.length = 8`, returning `Err s` otherwise) satisfy
`StdBoxArrayFromVec8PreserveParam T`, succeed on a concrete 8-element vector with `arr.val = v.val`,
and return `Err` on the empty vector. -/
theorem stdBoxArrayFromVec8Preserve_sat (T : Type) (x0 : T) :
    ∃ (intoBox : alloc.vec.Vec T → Result (Slice T))
      (tryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T))),
      StdBoxArrayFromVec8PreserveParam T intoBox tryFrom ∧
      (∃ (v8 : alloc.vec.Vec T) (s8 : Slice T) (arr8 : Array T 8#usize),
        v8.val = List.replicate 8 x0 ∧
        intoBox v8 = .ok s8 ∧ tryFrom s8 = .ok (.Ok arr8) ∧ arr8.val = v8.val) ∧
      (∃ (v0 : alloc.vec.Vec T) (s0 : Slice T),
        v0.val = [] ∧ intoBox v0 = .ok s0 ∧ tryFrom s0 = .ok (.Err s0)) := by
  let intoBox : alloc.vec.Vec T → Result (Slice T) := fun v =>
    .ok (Slice.from v.val (by
      have hlen : v.val.length ≤ Usize.max := v.property
      omega))
  let tryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T)) := fun s =>
    if h : s.val.length = 8 then
      .ok (.Ok (Array.from s.val (by simpa using h)))
    else
      .ok (.Err s)
  refine ⟨intoBox, tryFrom, ?_, ?_, ?_⟩
  · intro v s arr hInto hTry
    have hs : s = Slice.from v.val (by have := v.property; omega) :=
      (Result.ok_injective hInto).symm
    subst hs
    dsimp only [tryFrom] at hTry
    split_ifs at hTry with hLen
    · have harr : arr = Array.from (Slice.from v.val _).val (by simpa using hLen) :=
        (core.result.Result.Ok.inj (Result.ok_injective hTry)).symm
      rw [harr, Array.from_val, Slice.from_val]
    · cases Result.ok_injective hTry
  · let v8 : alloc.vec.Vec T := alloc.vec.Vec.from (List.replicate 8 x0) (by
      rw [List.length_replicate]; scalar_tac)
    let s8 : Slice T := Slice.from v8.val (by have := v8.property; omega)
    have hLen8 : s8.val.length = 8 := by
      simp [s8, Slice.from_val, v8, alloc.vec.Vec.from_val]
    let arr8 : Array T 8#usize := Array.from s8.val (by simpa using hLen8)
    refine ⟨v8, s8, arr8, ?_, rfl, ?_, ?_⟩
    · simp [v8, alloc.vec.Vec.from_val]
    · dsimp only [tryFrom]
      rw [dite_eq_left hLen8]
    · simp [arr8, s8, Array.from_val, Slice.from_val]
  · let v0 : alloc.vec.Vec T := alloc.vec.Vec.from [] (by simp)
    let s0 : Slice T := Slice.from v0.val (by have := v0.property; omega)
    have hNe : s0.val.length ≠ 8 := by
      simp [s0, Slice.from_val, v0, alloc.vec.Vec.from_val]
    refine ⟨v0, s0, ?_, rfl, ?_⟩
    · simp [v0, alloc.vec.Vec.from_val]
    · dsimp only [tryFrom]
      rw [dite_eq_right hNe]

/-- **Refutation example for `StdBoxArrayFromVec8Preserve`**:
for any type `T` with two distinct elements `a ≠ b` (in particular `U8` or `Lane12`), a faulty
`tryFrom` that overwrites the elements with `List.replicate 8 b` violates
`StdBoxArrayFromVec8PreserveParam T`. -/
theorem stdBoxArrayFromVec8Preserve_refutable (T : Type) (a b : T) (hNe : a ≠ b) :
    ∃ (intoBox : alloc.vec.Vec T → Result (Slice T))
      (tryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T))),
      ¬ StdBoxArrayFromVec8PreserveParam T intoBox tryFrom := by
  let intoBox : alloc.vec.Vec T → Result (Slice T) := fun v =>
    .ok (Slice.from v.val (by have := v.property; omega))
  let arrB : Array T 8#usize := Array.from (List.replicate 8 b) (by simp)
  let tryFrom : Slice T → Result (core.result.Result (Array T 8#usize) (Slice T)) :=
    fun _ => .ok (.Ok arrB)
  refine ⟨intoBox, tryFrom, ?_⟩
  intro hRow
  let vA : alloc.vec.Vec T := alloc.vec.Vec.from (List.replicate 8 a) (by
    rw [List.length_replicate]; scalar_tac)
  let sA : Slice T := Slice.from vA.val (by have := vA.property; omega)
  have hEq : arrB.val = vA.val := hRow vA sA arrB rfl rfl
  simp only [arrB, vA, Array.from_val, alloc.vec.Vec.from_val] at hEq
  have hHead := congrArg List.head? hEq
  simp only [List.replicate_succ, List.head?_cons, Option.some.injEq] at hHead
  exact hNe hHead.symm

/-! ## 2. V2: `SignedCopyOwnerAndAccountReadbackRow32` (owner adopted 19 Dec 2026) -/

/-- Parametric form of `SignedCopyOwnerAndAccountReadbackRow32` over an arbitrary interpretation
`execOA` of `account_write::invoke_signed_copy_owner_and_account_v1`, used for the consistency
model and refutation example. -/
def SignedCopyOwnerAndAccountReadbackRow32For {R : Type}
    (execOA : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
        solana_program_error.ProgramError))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .pool (.invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds ownerIndex index (.Ok (owner, copy))) =>
           execOA ix infos seeds ownerIndex index = .ok (.Ok (owner, copy)) →
           (∀ ownerAccount, Slice.index_usize infos ownerIndex = .ok ownerAccount →
             (s ix infos seeds st ownerAccount.key).copied_owner = owner) ∧
           (∀ account, Slice.index_usize infos index = .ok account →
             s ix infos seeds st account.key = copy)
       | _ => True) ∧
      SignedCopyOwnerAndAccountReadbackRow32For execOA u s v w lp (effect32 u s v w lp st e) rest

/-- **owner adopted 19 Dec 2026**: Agave signed-CPI owner-and-account readback row for Pool `AS8I`
(`initialize`) root logs, mirroring the 14 Dec 2026 `SignedCopyCpiReadbackRow32`.

Source citations:
- Agave `program-runtime/src/invoke_context.rs` (`update_caller_account` / `process_instruction`):
  when a CPI returns `Ok(())`, Agave copies each callee-mutated account's owner, lamports, and
  data back into the caller's `AccountInfo` slice before returning control to the caller.
- Aspis Pool CPI read wrapper: `programs/aspis-pool/src/account_write.rs:168-191`
  (`invoke_signed_copy_owner_and_account_v1` invokes `solana_program::program::invoke_signed` and
  immediately reads `*account_infos[owner_index].owner` together with `AccountCopyV1`
  (`copied_owner`, `copied_lamports`, `copied_data`) from `account_infos[index]`).

Covers: for every committed Pool `AS8I` root call whose trace succeeds with `log`, along the
combined log starting from `root.pre`, each `invoke_signed_copy_owner_and_account_v1` record
returning `Ok (owner, copy)` agrees with the exact post-CPI physical account state in the Agave
fold `fold32` from `root.pre` (owner at `ownerIndex`, and full owner/lamports/data at `index`).
Does not cover: Aspis initialization layout logic, non-writable account frame preservation
(already adopted on 13 Dec 2026 as `CopyOwnerAndAccountFrame`), or System-program semantics. -/
def SignedCopyOwnerAndAccountReadbackRow32 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop :=
  SignedCopyOwnerAndAccountReadbackRow32For
    account_write.invoke_signed_copy_owner_and_account_v1 u s v w lp

private theorem signedCopyOwnerAndAccountReadbackRow32_append {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState)
    (st : PhysicalAccountState) (l1 l2 : List (Entry32 R))
    (h : SignedCopyOwnerAndAccountReadbackRow32 u s v w lp st (l1 ++ l2)) :
    SignedCopyOwnerAndAccountReadbackRow32 u s v w lp st l1 ∧
    SignedCopyOwnerAndAccountReadbackRow32 u s v w lp (fold32 u s v w lp st l1) l2 := by
  induction l1 generalizing st with
  | nil => exact ⟨trivial, h⟩
  | cons e rest ih =>
    obtain ⟨he, hrest⟩ := h
    obtain ⟨h1, h2⟩ := ih (effect32 u s v w lp st e) hrest
    exact ⟨⟨he, h1⟩, h2⟩

/-- **Non-trivial consistency model for `SignedCopyOwnerAndAccountReadbackRow32`**:
given any per-key post-CPI update rule `copyFn`, defining `execOA` to return
`((copyFn ... ownerAcc.key).copied_owner, copyFn ... acc.key)` and defining `s` to update every
key via `copyFn` satisfies `SignedCopyOwnerAndAccountReadbackRow32For` for every initial state
`st` and log `L`, while exhibiting a real `invoke_signed_copy_owner_and_account_v1` call record
whose returned owner and copy match `copyFn`. -/
theorem signedCopyOwnerAndAccountReadbackRow32_sat {R : Type}
    (u v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (copyFn : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → solana_pubkey.Pubkey → account_write.AccountCopyV1) :
    ∃ (execOA : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
        Slice (Slice (Slice U8)) → Usize → Usize →
        Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
          solana_program_error.ProgramError))
      (s : SignedInvocationPostState),
      (∀ ix infos seeds oi idx ownerAcc acc,
        Slice.index_usize infos oi = .ok ownerAcc →
        Slice.index_usize infos idx = .ok acc →
        execOA ix infos seeds oi idx =
          .ok (.Ok ((copyFn ix infos seeds ownerAcc.key).copied_owner,
                    copyFn ix infos seeds acc.key))) ∧
      ∀ (st : PhysicalAccountState) (L : List (Entry32 R)),
        SignedCopyOwnerAndAccountReadbackRow32For execOA u s v w lp st L := by
  let execOA : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
        solana_program_error.ProgramError) := fun ix infos seeds oi idx =>
    match (Slice.index_usize infos oi).match, (Slice.index_usize infos idx).match with
    | .ok ownerAcc, .ok acc =>
        .ok (.Ok ((copyFn ix infos seeds ownerAcc.key).copied_owner, copyFn ix infos seeds acc.key))
    | _, _ => .ok (.Err .InvalidAccountData)
  let s : SignedInvocationPostState := fun ix infos seeds _ k => copyFn ix infos seeds k
  refine ⟨execOA, s, ?_, ?_⟩
  · intro ix infos seeds oi idx ownerAcc acc hOi hIdx
    simp only [execOA, hOi, hIdx, Result.match.ok]
  · intro st L
    induction L generalizing st with
    | nil => trivial
    | cons e rest ih =>
      refine ⟨?_, ih (effect32 u s v w lp st e)⟩
      cases e with
      | pool c =>
        cases c with
        | invoke_signed_copy_owner_and_account_v1 _ _ ix infos seeds oi idx res =>
          cases res with
          | Err _ => trivial
          | Ok pair =>
            rcases pair with ⟨owner, copy⟩
            intro hExec
            refine ⟨?_, ?_⟩
            · intro ownerAcc hOi
              dsimp only [execOA] at hExec
              rw [hOi] at hExec
              cases hIdxM : (Slice.index_usize infos idx).match with
              | ok acc =>
                simp only [Result.match.ok, hIdxM] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).1
              | vis _ _ => simp only [Result.match.ok, hIdxM] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hIdxM] at hExec; cases Result.ok_injective hExec
            · intro acc hIdx
              dsimp only [execOA] at hExec
              rw [hIdx] at hExec
              cases hOiM : (Slice.index_usize infos oi).match with
              | ok ownerAcc =>
                simp only [Result.match.ok, hOiM] at hExec
                exact (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective hExec))).2
              | vis _ _ => simp only [Result.match.ok, hOiM] at hExec; cases Result.ok_injective hExec
              | div => simp only [Result.match.ok, hOiM] at hExec; cases Result.ok_injective hExec
        | _ => trivial
      | verifier _ => trivial
      | WRITE _ _ _ _ _ => trivial
      | TRANSFER_LAMPORTS _ _ _ _ => trivial

/-- **Refutation example for `SignedCopyOwnerAndAccountReadbackRow32`**:
if `s` leaves lamports at `0` while `execOA` returns a copy with lamports `1`, then
`SignedCopyOwnerAndAccountReadbackRow32For` is violated. -/
theorem signedCopyOwnerAndAccountReadbackRow32_refutable {R : Type} (r0 : R)
    (u v : InvocationPostState) (w : WriteDataPostState) (lp : TransferLamportsPostState)
    (ix : solana_instruction.Instruction) (acc : solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (owner : solana_pubkey.Pubkey) :
    ∃ (execOA : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
        Slice (Slice (Slice U8)) → Usize → Usize →
        Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
          solana_program_error.ProgramError))
      (s : SignedInvocationPostState)
      (st : PhysicalAccountState) (L : List (Entry32 R)),
      ¬ SignedCopyOwnerAndAccountReadbackRow32For execOA u s v w lp st L := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let copy0 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 0#u64, copied_data := emptyVec }
  let copy1 : account_write.AccountCopyV1 :=
    { copied_owner := owner, copied_lamports := 1#u64, copied_data := emptyVec }
  let infos : Slice solana_account_info.AccountInfo := Slice.from [acc] (by scalar_tac)
  let execOA : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      Slice (Slice (Slice U8)) → Usize → Usize →
      Result (core.result.Result (solana_pubkey.Pubkey × account_write.AccountCopyV1)
        solana_program_error.ProgramError) := fun _ _ _ _ _ => .ok (.Ok (owner, copy1))
  let s : SignedInvocationPostState := fun _ _ _ _ _ => copy0
  let st : PhysicalAccountState := fun _ => copy0
  let L : List (Entry32 R) :=
    [.pool (.invoke_signed_copy_owner_and_account_v1 r0 r0 ix infos seeds 0#usize 0#usize (.Ok (owner, copy1)))]
  refine ⟨execOA, s, st, L, ?_⟩
  intro hRow
  have hIdx : Slice.index_usize infos 0#usize = .ok acc := by
    simp [infos, Slice.index_usize, Slice.from_val]
  have hEq := (hRow.1 rfl).2 acc hIdx
  have hLam := congrArg (fun c => c.copied_lamports.val) hEq
  simp [s, copy0, copy1] at hLam

/-! ## 3. Direct Discharge of `ProducerReadbackFor IndexedInitCopyRecord` from `SignedCopyOwnerAndAccountReadbackRow32` -/

private theorem bind_plain32_inv_adopted {R α β : Type} (m : Result α)
    (k : α → StateT (List (Entry32 R)) Result β) (l l' : List (Entry32 R)) (b : β)
    (h : (do let a ← plain32 m; k a) l = .ok (b, l')) :
    ∃ a, m = .ok a ∧ k a l = .ok (b, l') := by
  dsimp only [plain32, StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    StateT.bind, StateT.lift] at h
  obtain ⟨⟨a, l1⟩, hm, hk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨a', hm', hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hm
  have hPair := Prod.mk.inj (Result.ok_injective hEq)
  have ha : a' = a := hPair.1
  have hl : l = l1 := hPair.2
  subst ha; subst hl
  exact ⟨a', hm', hk⟩

private theorem bind_trace32_inv_adopted {R α β : Type}
    (m : StateT (List (Entry32 R)) Result α) (k : α → StateT (List (Entry32 R)) Result β)
    (l l' : List (Entry32 R)) (b : β)
    (h : (do let a ← m; k a) l = .ok (b, l')) :
    ∃ a l1, m l = .ok (a, l1) ∧ k a l1 = .ok (b, l') := by
  dsimp only [StateT.instMonad, Bind.bind, StateT.bind] at h
  obtain ⟨⟨a, l1⟩, hm, hk⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, l1, hm, hk⟩

private theorem plain32_ok_inv_adopted {R α : Type} (m : Result α) (l l' : List (Entry32 R)) (a : α)
    (h : (plain32 m : StateT (List (Entry32 R)) Result α) l = .ok (a, l')) :
    m = .ok a ∧ l' = l := by
  dsimp only [plain32, MonadLift.monadLift, liftM, MonadLiftT.monadLift, StateT.lift] at h
  obtain ⟨a', hm, hEq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  have hPair := Prod.mk.inj (Result.ok_injective hEq)
  have ha : a' = a := hPair.1
  have hl : l' = l := hPair.2.symm
  subst ha; subst hl
  exact ⟨hm, rfl⟩

/-- Any successful `processTraceAt7S` on an `AS8I` instruction dispatches to `initializeTrace`
and produces `log32 = log30.map liftEntry30` (pure translated `AspisX2` code fact). -/
theorem processTraceAt7S_initialize_of_magic
    {sp : TerminalSpec}
    (env : InvocationSyscalls7) (pool : solana_pubkey.Pubkey)
    (infos : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7S (sp := sp) env pool infos data [] = .ok (.Ok (), log))
    (hMagic : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    ∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana pool infos data rent () [] = .ok ((.Ok (), ()), log30) ∧
      log = log30.map liftEntry30 := by
  have hDisp : dispatchTraceAt7S (sp := sp) env pool infos data [] = .ok (.Ok (.Ok ()), log) := by
    unfold processTraceAt7S at hTr
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
      SeqRight.seqRight] at hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
    obtain ⟨r0, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
    obtain ⟨cf, hcf, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
    cases r0 with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨hBad, _⟩ := plain32_ok_inv_adopted _ _ _ _ hTr
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
      obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
      cases Result.ok_injective hBad
    | Ok u0 =>
      have hcfEq : cf = .Continue u0 := Result.ok_injective hcf.symm
      subst cf
      by_cases hLt : Slice.len data < 4#usize
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨hBad, _⟩ := plain32_ok_inv_adopted _ _ _ _ hTr
        cases Result.ok_injective hBad
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨r1, log1, hD, hTr⟩ := bind_trace32_inv_adopted _ _ _ _ _ hTr
        cases r1 with
        | Err e =>
          obtain ⟨hBad, _⟩ := plain32_ok_inv_adopted _ _ _ _ hTr
          cases Result.ok_injective hBad
        | Ok res =>
          cases res with
          | Ok u2 =>
            cases u2
            obtain ⟨_, hLogEq⟩ := plain32_ok_inv_adopted _ _ _ _ hTr
            subst hLogEq; exact hD
          | Err e =>
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_adopted _ _ _ _ _ hTr
            obtain ⟨hBad, _⟩ := plain32_ok_inv_adopted _ _ _ _ hTr
            cases Result.ok_injective hBad
  unfold dispatchTraceAt7S at hDisp
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
  obtain ⟨magic, hMagicSlice, hDisp⟩ := bind_plain32_inv_adopted _ _ _ _ _ hDisp
  obtain ⟨s0, hs0Slice, hDisp⟩ := bind_plain32_inv_adopted _ _ _ _ _ hDisp
  obtain ⟨b, hbEq, hDisp⟩ := bind_plain32_inv_adopted _ _ _ _ _ hDisp
  have hMagVal : magic.val = data.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hMagicSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicSlice
    dsimp only at hMagicSlice
    split at hMagicSlice
    · have he := Result.ok_injective hMagicSlice
      rw [← he]
      simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (by have hm := congrArg Result.match hMagicSlice; simp at hm)
  have hs0Val : s0.val = [65#u8, 83#u8, 56#u8, 73#u8] := by
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeFullSlice] at hs0Slice
    have he := Result.ok_injective hs0Slice
    rw [← he]
    simp [Array.to_slice, Slice.val, Slice.from, Data.ListN.ListN.from_to_inverse, Array.make_val]
  have hMagEqS0 : magic = s0 := by
    apply Slice.ext
    exact hMagVal.trans (hMagic.trans hs0Val.symm)
  have hbTrue : b = true := by
    rw [AspisRefine.PoolHash3.byte_slice_eq3, hMagEqS0] at hbEq
    simpa using (Result.ok_injective hbEq).symm
  subst hbTrue
  simp only [↓reduceIte] at hDisp
  obtain ⟨r, hr, hDisp⟩ := bind_plain32_inv_adopted _ _ _ _ _ hDisp
  obtain ⟨cf, hcf, hDisp⟩ := bind_plain32_inv_adopted _ _ _ _ _ hDisp
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv_adopted _ _ _ _ hDisp
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
    cases Result.ok_injective hBad
  | Ok rent =>
    have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨⟨r1, rtOut⟩, log1, hInit32, hDisp⟩ := bind_trace32_inv_adopted _ _ _ _ _ hDisp
    obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_adopted _ _ _ _ hDisp
    have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hr1; subst hLogEq
    cases rtOut
    obtain ⟨log30, hInit30, hMap⟩ := liftTrace30_inv _ [] log _ hInit32
    simp only [List.nil_append] at hMap
    exact ⟨rent, log30, hr, hInit30, hMap⟩

/-- **Proved discharge of `ProducerReadbackFor IndexedInitCopyRecord`**:
`SignedCopyOwnerAndAccountReadbackRow32` (at any verifier post-state `v0`) on `log30.map liftEntry30`
directly implies `ProducerReadbackFor IndexedInitCopyRecord rows before log30`, without
`indexedBodyRows` or `Execution21` child-tree matching. -/
theorem producerReadbackFor_indexedInitCopyRecord_of_readbackRow32
    {sp : TerminalSpec} {pool token sys : solana_pubkey.Pubkey}
    {cells : PoolCellBytes} {lam : PoolCellLamports}
    (rows : DoubleSpendRowsE2ES sp pool token sys cells lam)
    {v0 : InvocationPostState}
    {before : PhysicalAccountState} {log30 : List (Entry Unit)}
    (hRow : SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed v0
      rows.writePost rows.lamportPost before (log30.map liftEntry30)) :
    ProducerReadbackFor IndexedInitCopyRecord rows before log30 := by
  intro earlier record later key copy hSplit hProd
  obtain ⟨b, a, ix, infos, seeds, owner, hRecEq, hExec, _, account, hIdx, hKeyEq⟩ := hProd
  subst hRecEq
  rw [hSplit, List.map_append, List.map_cons] at hRow
  have hAt := (signedCopyOwnerAndAccountReadbackRow32_append rows.unsigned rows.signed v0
    rows.writePost rows.lamportPost before
    ((earlier.map Entry.pool).map liftEntry30)
    (liftEntry30 (Entry.pool (.invoke_signed_copy_owner_and_account_v1 b a ix infos seeds
        0#usize 1#usize (.Ok (owner, copy)))) :: later.map liftEntry30) hRow).2
  have hCopyEq := (hAt.1 hExec).2 account hIdx
  rw [fold32_map_liftEntry30, hKeyEq] at hCopyEq
  have hFoldPool : ∀ (calls : List (CallRecord RS)) (st : PhysicalAccountState),
      fold rows.unsigned rows.signed v0 rows.writePost st (calls.map Entry.pool) =
      fold rows.unsigned rows.signed rows.verifier rows.writePost st (calls.map Entry.pool) := by
    intro calls
    induction calls with
    | nil => intro _; rfl
    | cons c cs ih => intro st; exact ih (poolEffect rows.unsigned rows.signed st c)
  rw [hFoldPool earlier before] at hCopyEq
  dsimp only [poolEffect]
  rw [hCopyEq]
  exact ⟨rfl, rfl⟩

/-! ## 4. Refactored `SourceStartClean` (Zero Unadopted Fields) and `pathLedger_of_deployed_history_clean` -/

/-- **Refactored `SourceStartClean` (19 Dec 2026)**: pure deployment-history facts asserting that
`(master, masterBytes)` is cleanly initialized by a committed `AS8I` Pool instruction in `initTx`.
Both unadopted `(v)` fields of the old `SourceStart` are removed:
- `boxFromVec` is replaced by the owner-adopted `StdBoxArrayFromVec8Preserve Lane12` (V1);
- `hInitBody` (`indexedBodyRows`) is eliminated and derived from the owner-adopted
  `SignedCopyOwnerAndAccountReadbackRow32` (V2). -/
structure SourceStartClean
    (pool master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (initTx : ObservedTransaction13) : Type where
  hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes
  hClean : PreInitClean pool masterBytes initTx.1.before
  initRoot : Execution21
  initTail : List Execution21
  hInitCommitted : initTx.1.committed = true
  hInitInsts : initTx.1.instructions = initRoot :: initTail
  initIx : solana_instruction.Instruction
  initInfos : Slice solana_account_info.AccountInfo
  initSg : List solana_pubkey.Pubkey
  initB : PhysicalAccountState
  initA : PhysicalAccountState
  initOk : Bool
  initBody : Execution21
  hInitEq : initRoot = .call initIx initInfos initSg initB initA initOk initBody
  hInitProg : initIx.program_id = pool
  hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]
  hInitMasterKey : ∃ a0, Slice.index_usize initInfos 0#usize = .ok a0 ∧ a0.key = master

/-- Construct `F16SequenceHypsNoG3Z` directly from `SourceStartClean`, `StdBoxArrayFromVec8Preserve`,
and `SignedCopyOwnerAndAccountReadbackRow32` (zero `hInitBody`, zero `indexedBodyRows`). -/
theorem source_sequence_of_adopted_20261219
    {dc : DataCells} {lc : LamportCells}
    {cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8}
    {H : Bytes → State} {runs : List (Submission Bytes State EntryContext Bool)}
    {pool token system master : solana_pubkey.Pubkey} {masterBytes : Array U8 32#usize}
    {cellLamports : PoolCellLamports} {natives : List NativeVaultSpec}
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve Lane12)
    (rootEnv : Execution21 → InvocationSyscalls7)
    {initTx : ObservedTransaction13} {rest pre : List ObservedTransaction13}
    {before after : PhysicalAccountState}
    (start : SourceStartClean pool master masterBytes initTx)
    (seq : Transactions13 (pre ++ initTx :: rest) before after)
    (identify : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env, RootCallIdentifiedAt dc lc H runs env pool r)
    (hAdoptedInit : AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost rootEnv initTx)
    (hThreadSuccInit : initTx.1.committed = true →
      Thread21 initTx.1.instructions initTx.1.entry initTx.1.after ∧
      ∀ r ∈ initTx.1.instructions, r.RootSuccess)
    (hPoolExecInit : initTx.1.committed = true → ∀ r ∈ initTx.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv r) r)
    (hRetAttrInit : initTx.1.committed = true → ∀ r ∈ initTx.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc))
    (hCopyInit : initTx.1.committed = true → ∀ r ∈ initTx.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log)
    (hFrameInit : initTx.1.committed = true → ∀ r ∈ initTx.1.instructions, frameReturn dc lc H pool r)
    (shared : ∀ t ∈ initTx :: rest, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system
      (cellBytes1 ∘ dc) cellLamports (rowsAtOracle rows dc lc H).createExecute
      (rowsAtOracle rows dc lc H).unsigned (rowsAtOracle rows dc lc H).signed
      (rowsAtOracle rows dc lc H).verifier (rowsAtOracle rows dc lc H).writePost
      (rowsAtOracle rows dc lc H).lamportPost t)
    (facts : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 (rowsAtOracle rows dc lc H) r) :
    Nonempty (F16SequenceHypsNoG3Z dc lc cellBytes1 H runs pool token system master masterBytes
      (cellBytes1 ∘ dc) cellLamports (rowsAtOracle rows dc lc H) initTx rest initTx.1.before after) := by
  let rowsH := rowsAtOracle rows dc lc H
  have tail := (AspisE2E.PortH.L5.Sat.transactions_at_split pre seq).2
  have hc := start.hInitCommitted
  have hMemInit : start.initRoot ∈ initTx.1.instructions := by
    rw [start.hInitInsts]; exact List.mem_cons_self ..
  -- Extract `preprocess13` and `AdoptedRootRows` on `initRoot` with `env := rootEnv start.initRoot`
  unfold AdoptedTxRows at hAdoptedInit
  simp only [hc, ↓reduceIte] at hAdoptedInit
  obtain ⟨pp, hRootsAdopted⟩ := hAdoptedInit
  obtain ⟨th, hSuccs⟩ := hThreadSuccInit hc
  have hInitRootAdopted := hRootsAdopted start.initRoot hMemInit
  have hInitSucc := hSuccs start.initRoot hMemInit
  -- Build tailRoots and others from `shared`, `identify`, `facts`
  have firstShared := shared initTx (List.mem_cons_self ..)
  have fc := facts initTx (List.mem_cons_self ..) hc
  cases firstShared with
  | failed hf _ => exact False.elim (by rw [hf] at hc; contradiction)
  | committed _ _ _ rootsShared =>
    have ic := identify initTx (List.mem_cons_self ..) hc
    have tailRoots := fun r (hr : r ∈ start.initTail) => by
      have hm : r ∈ initTx.1.instructions := by
        rw [start.hInitInsts]; exact List.mem_cons_of_mem _ hr
      exact frame_root (ic _ hm) (rootsShared _ hm) (fc _ hm)
    have others := fun t (ht : t ∈ rest) =>
      frame_tx (identify _ (List.mem_cons_of_mem _ ht))
        (shared _ (List.mem_cons_of_mem _ ht)) (facts _ (List.mem_cons_of_mem _ ht))
    -- Extract the Pool root entrypoint directly at `env0 := rootEnv start.initRoot`
    let env0 : InvocationSyscalls7 := rootEnv start.initRoot
    have hInitRootAdopted' : AdoptedRootRows pool (cellBytes1 ∘ dc) cellLamports natives
        rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost env0 start.initRoot :=
      hInitRootAdopted
    rw [start.hInitEq] at hInitRootAdopted'
    cases hInitRootAdopted' with
    | nonPoolRoot ix infos sg b a ok body hNe _ _ _ _ _ =>
      exact False.elim (hNe start.hInitProg)
    | poolRoot _ hPool =>
      cases hPool with
      | mk ix infos sg b a ok body hEq hProg hFaithSol hWriteSol hOwner hData hLam hZeroSol _ =>
        cases hEq
        have hOkTrue : start.initOk = true := by
          rw [start.hInitEq] at hInitSucc; exact hInitSucc
        have hProcSol : (processAt7V solanaSpec.host) env0 pool
            start.initInfos start.initIx.data.slice = .ok (.Ok ()) :=
          hPoolExecInit hc start.initRoot hMemInit start.initIx start.initInfos start.initSg
            start.initB start.initA start.initOk start.initBody start.hInitEq start.hInitProg hOkTrue
        have hAttrSol : ∀ log,
            processTraceAt7S solanaSpec env0 pool
              start.initInfos start.initIx.data.slice [] = .ok (.Ok (), log) →
            OnReplies log (ReplyCell dc lc) := fun log hTr ixc infosc retc hMem hRet =>
          replyCell_of_cpiReturnDataAttributionRow
            (hRetAttrInit hc start.initRoot hMemInit start.initIx start.initInfos start.initSg
              start.initB start.initA start.initOk start.initBody start.hInitEq start.hInitProg
              log hTr ixc infosc retc hMem hRet)
        have hFrameR : returnedFrame dc lc H pool start.initInfos start.initIx.data.slice := by
          have hf := hFrameInit hc start.initRoot hMemInit
          rw [start.hInitEq] at hf
          exact hf start.hInitProg
        obtain ⟨target, actual, src, dst⟩ :=
          process_replay_of_cells rows.metas hProcSol hAttrSol hFrameR
        have sameLog : ∀ log,
            processTraceAt7S (oracleSpec dc lc H) env0 pool
              start.initInfos start.initIx.data.slice [] = .ok (.Ok (), log) →
            log = actual := fun log run =>
          (Prod.mk.inj (Result.ok_injective (run.symm.trans dst))).2
        have hStable := postStable_source rows src
        have hFaithO : RuntimeFaithfulPool33S (sp := oracleSpec dc lc H) env0
            pool start.initInfos start.initIx.data.slice rowsH.unsigned rowsH.signed rowsH.verifier
            rowsH.writePost rowsH.lamportPost start.initRoot := by
          rw [start.hInitEq]
          intro hs log run
          rw [sameLog log run]
          unfold Endpoint32
          dsimp only [rowsH, rowsAtOracle]
          rw [(postStable_fold rows rows.unsigned rows.signed rows.writePost rows.lamportPost actual _
            hStable).1]
          exact hFaithSol hs actual src
        have hRowO : ∀ log,
            processTraceAt7S (oracleSpec dc lc H) env0 pool
              start.initInfos start.initIx.data.slice [] = .ok (.Ok (), log) →
            AspisE2E.Sat3.Writes.WriteOwnAccountBoundsRow rowsH.unsigned rowsH.signed rowsH.verifier
              rowsH.writePost rowsH.lamportPost start.initInfos start.initRoot.pre log := by
          rw [start.hInitEq]
          intro log run
          rw [sameLog log run]
          dsimp only [rowsH, rowsAtOracle]
          exact postStable_writes rows _ _ _ _ hStable (hWriteSol actual src)
        have hZeroO : ∀ log,
            processTraceAt7S (oracleSpec dc lc H) env0 pool
              start.initInfos start.initIx.data.slice [] = .ok (.Ok (), log) →
            ZeroAssignCpiLog32 pool rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost
              rowsH.lamportPost start.initRoot.pre log := fun log run => by
          rw [sameLog log run, start.hInitEq]
          dsimp only [rowsH, rowsAtOracle]
          exact (postStable_fold rows rows.unsigned rows.signed rows.writePost rows.lamportPost actual _
            hStable).2.mpr (hZeroSol start.initIx start.initInfos start.initSg start.initB start.initA
              start.initOk start.initBody rfl start.hInitProg actual src)
        have hCopySol : SignedCopyOwnerAndAccountReadbackRow32 rowsH.unsigned rowsH.signed
            rows.verifier rowsH.writePost rowsH.lamportPost start.initRoot.pre actual :=
          hCopyInit hc start.initRoot hMemInit start.initIx start.initInfos start.initSg
            start.initB start.initA start.initOk start.initBody start.hInitEq start.hInitProg
            start.hInitMagic actual src
        refine ⟨⟨start.hMasterBytes, boxArrayFromVec8_of_adopted hBox8, ⟨rfl, tail⟩, start.hClean,
          start.initRoot, start.initTail, hc, pp, start.hInitInsts, th, env0,
          start.initIx, start.initInfos, start.initSg, start.initB, start.initA, start.initOk,
          start.initBody, start.hInitEq, start.hInitProg, hInitSucc, target, hFaithO, hRowO, hZeroO,
          start.hInitMagic, ?_, start.hInitMasterKey, tailRoots, others⟩⟩
        intro rent log30 hRent hInitTr
        obtain ⟨rent', log30', hr', hInitTr', hMap⟩ :=
          processTraceAt7S_initialize_of_magic env0 pool
            start.initInfos start.initIx.data.slice actual src start.hInitMagic
        have hRentEq : rent' = rent :=
          core.result.Result.Ok.inj (Result.ok_injective (hr'.symm.trans hRent))
        subst rent'
        have hLogEq : log30' = log30 :=
          (Prod.mk.inj (Result.ok_injective (hInitTr'.symm.trans hInitTr))).2
        subst log30'
        have hZ30 : ZeroAssignCpiLog pool rowsH.unsigned rowsH.signed rowsH.verifier rowsH.writePost
            start.initRoot.pre log30 := by
          refine (zeroAssignCpiLog32_map_lift pool rowsH.unsigned rowsH.signed rowsH.verifier
            rowsH.writePost rowsH.lamportPost log30 start.initRoot.pre).mp ?_
          rw [← hMap, start.hInitEq]
          dsimp only [rowsH, rowsAtOracle]
          exact (postStable_fold rows rows.unsigned rows.signed rows.writePost rows.lamportPost actual _
            hStable).2.mpr (hZeroSol start.initIx start.initInfos start.initSg start.initB start.initA
              start.initOk start.initBody rfl start.hInitProg actual src)
        have hOk30 : ∀ e ∈ log30, EntryCpiOk e := fun e he => by
          have h32 := (AspisE2E.PortH.M1.processTraceAt7S_cpiOk (sp := solanaSpec) env0 pool
            start.initInfos start.initIx.data.slice actual src) (liftEntry30 e)
            (by rw [hMap]; exact List.mem_map.mpr ⟨e, he, rfl⟩)
          cases e with
          | pool c => exact h32
          | verifier c => exact h32
          | WRITE _ _ _ _ _ => trivial
        have hRead : ProducerReadbackFor IndexedInitCopyRecord rowsH start.initRoot.pre log30 :=
          producerReadbackFor_indexedInitCopyRecord_of_readbackRow32 rowsH (hMap ▸ hCopySol)
        have hOwner' : EntryOwner8 start.initInfos start.initRoot.pre := by
          rw [start.hInitEq]; exact hOwner
        have hData' : AspisContracts.EntryData (cellBytes1 ∘ dc) start.initInfos start.initRoot := by
          rw [start.hInitEq]; exact hData
        exact init_copy_from_indexed_readback rowsH hOwner' hData' hZ30 hOk30 hRead

/-- **Refactored `pathLedger_of_deployed_history_clean`**: derives `Reached.PathLedger` from
`SourceStartClean`, `StdBoxArrayFromVec8Preserve Lane12` (V1), and
`SignedCopyOwnerAndAccountReadbackRow32` (V2) — ZERO `frameFacts`, ZERO `boxFromVec` unadopted
field, ZERO `hInitBody` / `indexedBodyRows` premise. -/
theorem pathLedger_of_deployed_history_clean {S : Type}
    (dc : DataCells) (lc : LamportCells)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (cellBytes1 : AspisX1.alloc.rc.Rc (AspisX1.core.cell.RefCell (Slice U8)) → Slice U8)
    (select : S → ShaHistory → Program Bytes State (ShaCall Unit))
    (step : S → (c : ShaCall Unit) → c.Answer → S)
    (nPre nCamp : Nat) (state : S) (padding : EntryContext)
    (k : Nat)
    (pool token system master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize)
    (cellLamports : PoolCellLamports)
    (rows : AspisE2E.Assembly.DS.DoubleSpendRowsE2E pool token system (cellBytes1 ∘ dc) cellLamports)
    (hBox8 : StdBoxArrayFromVec8Preserve Lane12)
    (deployState : PhysicalAccountState)
    (runner : CampaignValidatorRunner pool)
    (rootEnv : (Bytes → State) → Execution21 → InvocationSyscalls7)
    (natives : List NativeVaultSpec)
    (H : Bytes → State)
    (pre : List ObservedTransaction13) (initTx : ObservedTransaction13) (rest : List ObservedTransaction13) :
    let driver := canonicalShaCampaign dc lc select step (nPre + nCamp) state []
    let contexts := receiptContexts (R := Unit) dc lc padding
    let adv := replayAdversary (project driver contexts) padding
    let fullTs := visibleTransactions (campaignTxLog pool runner deployState) (eval H driver).2
    fullTs = pre ++ initTx :: rest →
    ((eval H driver).2.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ k →
    (∀ t ∈ fullTs, AdoptedTxRows pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.unsigned rows.signed rows.verifier rows.writePost rows.lamportPost (rootEnv H) t) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AgaveExecutesPoolEntrypointRow pool (rootEnv H r) r) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        OnReplies log (CpiReturnDataAttributionRow dc lc)) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyCpiReadbackRow32 rows.createExecute rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    (∀ t ∈ fullTs, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ ix infos sg b a ok body, r = .call ix infos sg b a ok body → ix.program_id = pool →
      ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8] →
      ∀ log, processTraceAt7S solanaSpec (rootEnv H r) pool infos ix.data.slice [] = .ok (.Ok (), log) →
        SignedCopyOwnerAndAccountReadbackRow32 rows.unsigned rows.signed rows.verifier
          rows.writePost rows.lamportPost r.pre log) →
    SourceStartClean pool master masterBytes initTx →
    Nonempty { L : Reached.PathLedger D d adv k dc lc cellBytes1 pool token system
        (cellBytes1 ∘ dc) cellLamports H //
      L.master = master ∧ L.masterBytes = masterBytes ∧ L.initTx = initTx ∧ L.rest = rest } := by
  intro driver contexts adv fullTs hSplit hCalls adoptedTx hPoolExec hRetAttr hCopyVis hInitCopyVis hStart
  let fullProject := campaignTxLog pool runner deployState
  let rowsH := rowsAtOracle rows dc lc H
  have hMemInit : initTx ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hSeq : Transactions13 (pre ++ initTx :: rest) deployState
      (campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible)) := by
    rw [← hSplit]
    exact campaignTxLog_transactions13 pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hCov : receiptCoverage pool fullTs ((eval H driver).2.map ShaFrame.visible) :=
    campaignTxLog_receiptCoverage pool runner deployState ((eval H driver).2.map ShaFrame.visible)
  have hSource : ∀ t ∈ fullTs, ConcreteTx dc lc pool system (cellBytes1 ∘ dc) cellLamports natives
      rows.createExecute rows.unsigned rows.signed rows.verifier
      rows.writePost rows.lamportPost t := fun t ht =>
    concreteTx_of_adopted_and_proposed (adoptedTx t ht)
      (campaignTxLog_committed_thread_and_success pool runner deployState
        ((eval H driver).2.map ShaFrame.visible) t ht)
      (hPoolExec t ht) (hRetAttr t ht) (hCopyVis t ht)
  have hShared : ∀ t ∈ initTx :: rest, TxClassSharedE2ENoG3 (oracleSpec dc lc H) pool system
      (cellBytes1 ∘ dc) cellLamports rowsH.createExecute rowsH.unsigned rowsH.signed
      rowsH.verifier rowsH.writePost rowsH.lamportPost t := by
    intro t ht
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact (concrete_tx rowsH (concreteTx_at_oracle rows H (hSource t hMemFull))
      (frame_from_coverage select step (nPre + nCamp) state fullProject hCov t hMemFull)).1
  have hFacts : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      frameFacts cellBytes1 rowsH r := by
    intro t ht hc r hr
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact (concrete_tx rowsH (concreteTx_at_oracle rows H (hSource t hMemFull))
      (frame_from_coverage select step (nPre + nCamp) state fullProject hCov t hMemFull)).2.1 hc r hr
  have hIdentify : ∀ t ∈ initTx :: rest, t.1.committed = true → ∀ r ∈ t.1.instructions,
      ∀ env, RootCallIdentifiedAt dc lc H (campaignRunsV D d adv k H) env pool r := by
    intro t ht hc r hr env
    have hMemFull : t ∈ fullTs := by rw [hSplit]; exact List.mem_append_right _ ht
    exact identify_any_slot (dc := dc) (lc := lc) (H := H) (pool := pool) (env := env) r
      select step (nPre + nCamp) state padding D d k hCalls
      (fun hMagic => covered_success hCov hMemFull hc hr hMagic)
  obtain ⟨hF16⟩ := source_sequence_of_adopted_20261219 rows hBox8 (rootEnv H) hStart hSeq hIdentify
    (adoptedTx initTx hMemInit)
    (campaignTxLog_committed_thread_and_success pool runner deployState
      ((eval H driver).2.map ShaFrame.visible) initTx hMemInit)
    (hPoolExec initTx hMemInit) (hRetAttr initTx hMemInit) (hInitCopyVis initTx hMemInit)
    (frame_from_coverage select step (nPre + nCamp) state fullProject hCov initTx hMemInit)
    hShared hFacts
  exact ⟨⟨⟨master, masterBytes, initTx, rest, initTx.1.before,
    campaignFinalState pool runner deployState ((eval H driver).2.map ShaFrame.visible),
    hF16.toNoG2.toNoG4⟩, rfl, rfl, rfl, rfl⟩⟩

#print axioms stdBoxArrayFromVec8Preserve_sat
#print axioms stdBoxArrayFromVec8Preserve_refutable
#print axioms signedCopyOwnerAndAccountReadbackRow32_sat
#print axioms signedCopyOwnerAndAccountReadbackRow32_refutable
#print axioms producerReadbackFor_indexedInitCopyRecord_of_readbackRow32
#print axioms source_sequence_of_adopted_20261219
#print axioms pathLedger_of_deployed_history_clean

end AspisE2E.Adopted20261219
