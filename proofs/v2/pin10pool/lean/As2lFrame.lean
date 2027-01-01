/-
  V2-PIN-10-POOL `AS2L` (`deposit_limits.process_set_deposit_limits_w24`) account-state frame,
  System-CPI enumeration, payer/vault disjointness, and protected-account preservation.

  Uses the exact `AdoptedV1SdkRows24` / `AtomPoolOwnerWriteRow24` / `WriteAccountDataEffect24`
  account-and-CPI model shared with the deposit and spend custody theorems (`f10.Links`,
  `f10.Processor`, `funds11.RuntimeLinks`). Zero new axioms, zero `sorry`.
-/
import AspisV2Pool.Funs
import funds2.RuntimeRows24
import f10.Writes
import f10.Calls
import f10.Processor
import funds11.RuntimeLinks

namespace V2.Pin10Pool.As2lFrame

open Aeneas Aeneas.Std Aeneas.Std.Result
open AspisV2Pool
open V2.Funds2.RuntimeRows24
open V2.Funds2.MarkerUniqueness24
open V2.Funds5
open V2.Funds5P
open V2.Funds10
open V2.Funds11

private abbrev PK := solana_pubkey.Pubkey
private abbrev AI := solana_account_info.AccountInfo
private abbrev State := PhysicalAccountState24
private noncomputable abbrev rt :=
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

private theorem bind_eq_ok_inv {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  (std_bind_eq_ok_iff x f b).mp h

/-- Exact helper: unpacking a succeeding `require_payer_owner_and_system_program_v1`. -/
theorem require_payer_owner_and_system_program_v1_ok
    {payer sysAcc : AI} {payerOwner sys : PK}
    (hEq : PoolPubkeyEqRow)
    (hSysId : solana_sdk_ids.system_program.id = .ok sys)
    (h : processor.require_payer_owner_and_system_program_v1 payer payerOwner sysAcc = .ok (.Ok ())) :
    payer.is_signer = true ∧
    payer.is_writable = true ∧
    payer.executable = false ∧
    payerOwner = sys ∧
    sysAcc.key = sys ∧
    sysAcc.executable = true ∧
    sysAcc.is_signer = false ∧
    sysAcc.is_writable = false := by
  unfold processor.require_payer_owner_and_system_program_v1 at h
  cases hSig : payer.is_signer with
  | false =>
    rw [hSig] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
  | true =>
    rw [hSig] at h; simp only [↓reduceIte] at h
    cases hWr : payer.is_writable with
    | false =>
      rw [hWr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
    | true =>
      rw [hWr] at h; simp only [↓reduceIte] at h
      cases hEx : payer.executable with
      | true =>
        rw [hEx] at h; simp only [↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
      | false =>
        rw [hEx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [hSysId, bind_ok] at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok_inv h
        cases b with
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hOwn : payerOwner = sys := by
            by_contra hNe
            have := pubkey_shared_ne_of_ne hEq payerOwner sys hNe
            have := Result.ok_injective (hb.symm.trans this)
            cases this
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok_inv h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            have hSysKey : sysAcc.key = sys := by
              by_contra hNe
              have := pubkey_shared_ne_of_ne hEq sysAcc.key sys hNe
              have := Result.ok_injective (hb1.symm.trans this)
              cases this
            obtain ⟨_, _, h⟩ := bind_eq_ok_inv h
            obtain ⟨b2, _, h⟩ := bind_eq_ok_inv h
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              cases hSysEx : sysAcc.executable with
              | false =>
                rw [hSysEx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
              | true =>
                rw [hSysEx] at h; simp only [↓reduceIte] at h
                cases hSysSig : sysAcc.is_signer with
                | true =>
                  rw [hSysSig] at h; simp only [↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
                | false =>
                  rw [hSysSig] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
                  cases hSysWr : sysAcc.is_writable with
                  | true =>
                    rw [hSysWr] at h; simp only [↓reduceIte] at h
                    obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
                  | false =>
                    exact ⟨rfl, rfl, rfl, hOwn, hSysKey, rfl, rfl, rfl⟩

/-- Exact helper: unpacking a succeeding `fresh_account_creation_amounts_v1`. -/
theorem fresh_account_creation_amounts_v1_ok
    {payer account sysAcc : AI} {payerOwner sys : PK}
    {exactBytes : Usize} {rent : solana_rent.Rent} {reqLam accLam : U64}
    (hEq : PoolPubkeyEqRow)
    (hSysId : solana_sdk_ids.system_program.id = .ok sys)
    (h : processor.fresh_account_creation_amounts_v1 payer payerOwner account sysAcc exactBytes rent =
      .ok (.Ok (reqLam, accLam))) :
    payer.is_signer = true ∧
    payer.is_writable = true ∧
    payer.executable = false ∧
    payerOwner = sys ∧
    account.owner = sys ∧
    solana_account_info.AccountInfo.data_is_empty account = .ok true ∧
    sysAcc.key = sys := by
  unfold processor.fresh_account_creation_amounts_v1 at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok_inv h
  cases r with
  | Err e =>
    rw [try_branch_err, bind_ok] at h
    exact False.elim (from_residual_err_ne_ok _ e _ h)
  | Ok u =>
    cases u
    rw [try_branch_ok, bind_ok] at h
    have hPayer := require_payer_owner_and_system_program_v1_ok hEq hSysId hr
    rw [hSysId, bind_ok] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok_inv h
    cases b with
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hAccOwn : account.owner = sys := (pubkey_ne_false_iff hEq account.owner sys).mp hb
      obtain ⟨bEmpty, hEmpty, h⟩ := bind_eq_ok_inv h
      cases bEmpty with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_eq_ok_inv h; cases Result.ok_injective h
      | true =>
        exact ⟨hPayer.1, hPayer.2.1, hPayer.2.2.1, hPayer.2.2.2.1, hAccOwn, hEmpty, hPayer.2.2.2.2.1⟩

/-- The three exact System-program CPI sequences that `create_or_allocate_pda_copy_v1` can execute
for a PDA `(payer, account, sysAcc, exactBytes, owner, seeds)`. Every lamport transfer source is
`payer.key` and every target is `account.key`. -/
inductive CreateOrAllocateCpiSequence
    (payer account sysAcc : AI) (exactBytes : Usize) (owner : PK)
    (seeds : Slice (Slice U8)) (created : account_write.AccountCopyV1) : Prop where
  | createAccount
      (reqLam : U64) (ixCreate : solana_instruction.Instruction)
      (hIx : solana_system_interface.instruction.create_account
        payer.key account.key reqLam (UScalar.cast .U64 exactBytes) owner = .ok ixCreate)
      (hCpi : rt.invoke_signed_copy_v1 () ixCreate
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc]))
        (Array.to_slice (Array.make 1#usize [seeds])) 1#usize = .ok (.Ok created, ()))
  | transferAllocateAssign
      (reqLam accLam : U64)
      (ixXfer ixAlloc ixAssign : solana_instruction.Instruction)
      (hAccPos : accLam ≠ 0#u64)
      (hDefPos : core.num.U64.saturating_sub reqLam accLam ≠ 0#u64)
      (hIxXfer : solana_system_interface.instruction.transfer
        payer.key account.key (core.num.U64.saturating_sub reqLam accLam) = .ok ixXfer)
      (hCpiXfer : rt.invoke () ixXfer
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc])) = .ok (.Ok (), ()))
      (hIxAlloc : solana_system_interface.instruction.allocate
        account.key (UScalar.cast .U64 exactBytes) = .ok ixAlloc)
      (hCpiAlloc : rt.invoke_signed () ixAlloc
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc]))
        (Array.to_slice (Array.make 1#usize [seeds])) = .ok (.Ok (), ()))
      (hIxAssign : solana_system_interface.instruction.assign
        account.key owner = .ok ixAssign)
      (hCpiAssign : rt.invoke_signed_copy_v1 () ixAssign
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc]))
        (Array.to_slice (Array.make 1#usize [seeds])) 1#usize = .ok (.Ok created, ()))
  | allocateAssign
      (reqLam accLam : U64)
      (ixAlloc ixAssign : solana_instruction.Instruction)
      (hAccPos : accLam ≠ 0#u64)
      (hDefZero : core.num.U64.saturating_sub reqLam accLam = 0#u64)
      (hIxAlloc : solana_system_interface.instruction.allocate
        account.key (UScalar.cast .U64 exactBytes) = .ok ixAlloc)
      (hCpiAlloc : rt.invoke_signed () ixAlloc
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc]))
        (Array.to_slice (Array.make 1#usize [seeds])) = .ok (.Ok (), ()))
      (hIxAssign : solana_system_interface.instruction.assign
        account.key owner = .ok ixAssign)
      (hCpiAssign : rt.invoke_signed_copy_v1 () ixAssign
        (Array.to_slice (Array.make 3#usize [payer, account, sysAcc]))
        (Array.to_slice (Array.make 1#usize [seeds])) 1#usize = .ok (.Ok created, ()))

private theorem from_residual_pair_err_ne_ok {α ε : Type}
    (e : ε) (x : α)
    (h : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame ε) (.Err e)
      ok (r, ())) = .ok (.Ok x, ())) : False := by
  obtain ⟨r, hr, hOk⟩ := bind_eq_ok_inv h
  have hPair := Result.ok_injective hOk
  have hrOk : r = .Ok x := by cases hPair; rfl
  subst hrOk
  exact from_residual_err_ne_ok _ e x hr

/-- Exact System-CPI enumeration for `processor.create_or_allocate_pda_copy_v1`:
if it succeeds, then `payer.owner = sys`, `account.owner = sys`, `account` is empty, and the
execution followed one of the three `CreateOrAllocateCpiSequence` System-program sequences on
`[payer, account, sysAcc]`. -/
theorem create_or_allocate_pda_copy_cpis
    {payer account sysAcc : AI} {sys owner : PK}
    {exactBytes : Usize} {seeds : Slice (Slice U8)} {created : account_write.AccountCopyV1}
    (hEq : PoolPubkeyEqRow)
    (hClone : PoolAccountInfoCloneRow24)
    (hSysId : solana_sdk_ids.system_program.id = .ok sys)
    (h : processor.create_or_allocate_pda_copy_v1 rt () payer account sysAcc exactBytes owner seeds =
      .ok (.Ok created, ())) :
    payer.owner = sys ∧
    account.owner = sys ∧
    solana_account_info.AccountInfo.data_is_empty account = .ok true ∧
    sysAcc.key = sys ∧
    CreateOrAllocateCpiSequence payer account sysAcc exactBytes owner seeds created := by
  unfold processor.create_or_allocate_pda_copy_v1 at h
  obtain ⟨rRent, _, h⟩ := bind_eq_ok_inv h
  cases rRent with
  | Err e =>
    rw [try_branch_err, bind_ok] at h
    exact False.elim (from_residual_pair_err_ne_ok e created h)
  | Ok rent =>
    rw [try_branch_ok, bind_ok] at h
    obtain ⟨rAmt, hAmt, h⟩ := bind_eq_ok_inv h
    cases rAmt with
    | Err e =>
      rw [try_branch_err, bind_ok] at h
      exact False.elim (from_residual_pair_err_ne_ok e created h)
    | Ok val1 =>
      rcases val1 with ⟨reqLam, accLam⟩
      rw [try_branch_ok, bind_ok] at h
      have hFresh := fresh_account_creation_amounts_v1_ok hEq hSysId hAmt
      obtain ⟨p0, hCl0, h1⟩ := bind_eq_ok_inv h
      rcases p0 with ⟨ai, b0⟩
      have hAi : ai = payer := hClone payer ai b0 hCl0
      subst ai
      obtain ⟨p1, hCl1, h2⟩ := bind_eq_ok_inv h1
      rcases p1 with ⟨ai1, b1⟩
      have hAi1 : ai1 = account := hClone account ai1 b1 hCl1
      subst ai1
      obtain ⟨p2, hCl2, h3⟩ := bind_eq_ok_inv h2
      rcases p2 with ⟨ai2, b2⟩
      have hAi2 : ai2 = sysAcc := hClone sysAcc ai2 b2 hCl2
      subst ai2
      refine ⟨hFresh.2.2.2.1, hFresh.2.2.2.2.1, hFresh.2.2.2.2.2.1, hFresh.2.2.2.2.2.2, ?_⟩
      change (if accLam = 0#u64 then _ else _) = _ at h3
      split_ifs at h3 with hZero
      · obtain ⟨exactU64, hCast, h4⟩ := bind_eq_ok_inv h3
        have hCastEq : exactU64 = UScalar.cast .U64 exactBytes := (Result.ok_injective hCast).symm
        subst hCastEq
        obtain ⟨ixCr, hIxCr, h5⟩ := bind_eq_ok_inv h4
        obtain ⟨s, hs, h6⟩ := bind_eq_ok_inv h5
        have hsEq : s = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
          (Result.ok_injective hs).symm
        subst hsEq
        obtain ⟨s1, hs1, h7⟩ := bind_eq_ok_inv h6
        have hs1Eq : s1 = Array.to_slice (Array.make 1#usize [seeds]) :=
          (Result.ok_injective hs1).symm
        subst hs1Eq
        exact .createAccount reqLam ixCr hIxCr h7
      · obtain ⟨deficit, hDef, h4⟩ := bind_eq_ok_inv h3
        have hDefEq : deficit = core.num.U64.saturating_sub reqLam accLam :=
          (Result.ok_injective hDef).symm
        subst hDefEq
        split_ifs at h4 with hDefNe
        · have hDefPos : core.num.U64.saturating_sub reqLam accLam ≠ 0#u64 := by
            simpa only [bne_iff_ne, decide_eq_true_eq] using hDefNe
          obtain ⟨ixXfer, hIxXfer, h5⟩ := bind_eq_ok_inv h4
          obtain ⟨s, hs, h6⟩ := bind_eq_ok_inv h5
          have hsEq : s = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
            (Result.ok_injective hs).symm
          subst hsEq
          obtain ⟨⟨r2, u2⟩, hCpiXfer, h7⟩ := bind_eq_ok_inv h6
          cases u2
          obtain ⟨cf2, hcf2, h8⟩ := bind_eq_ok_inv h7
          cases r2 with
          | Err e =>
            rw [try_branch_err] at hcf2
            have hcf2' : cf2 = .Break (.Err e) := (Result.ok_injective hcf2).symm
            subst hcf2'
            exact False.elim (from_residual_pair_err_ne_ok e created h8)
          | Ok u =>
            cases u
            rw [try_branch_ok] at hcf2
            have hcf2' : cf2 = .Continue () := (Result.ok_injective hcf2).symm
            subst hcf2'
            obtain ⟨exactU64, hCast, h9⟩ := bind_eq_ok_inv h8
            have hCastEq : exactU64 = UScalar.cast .U64 exactBytes := (Result.ok_injective hCast).symm
            subst hCastEq
            obtain ⟨ixAlloc, hIxAlloc, h10⟩ := bind_eq_ok_inv h9
            obtain ⟨s1, hs1, h11⟩ := bind_eq_ok_inv h10
            have hs1Eq : s1 = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
              (Result.ok_injective hs1).symm
            subst hs1Eq
            obtain ⟨s2, hs2, h12⟩ := bind_eq_ok_inv h11
            have hs2Eq : s2 = Array.to_slice (Array.make 1#usize [seeds]) :=
              (Result.ok_injective hs2).symm
            subst hs2Eq
            obtain ⟨⟨r3, u3⟩, hCpiAlloc, h13⟩ := bind_eq_ok_inv h12
            cases u3
            obtain ⟨cf3, hcf3, h14⟩ := bind_eq_ok_inv h13
            cases r3 with
            | Err e =>
              rw [try_branch_err] at hcf3
              have hcf3' : cf3 = .Break (.Err e) := (Result.ok_injective hcf3).symm
              subst hcf3'
              exact False.elim (from_residual_pair_err_ne_ok e created h14)
            | Ok u =>
              cases u
              rw [try_branch_ok] at hcf3
              have hcf3' : cf3 = .Continue () := (Result.ok_injective hcf3).symm
              subst hcf3'
              obtain ⟨ixAssign, hIxAssign, h15⟩ := bind_eq_ok_inv h14
              obtain ⟨s3, hs3, h16⟩ := bind_eq_ok_inv h15
              have hs3Eq : s3 = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
                (Result.ok_injective hs3).symm
              subst hs3Eq
              obtain ⟨s4, hs4, h17⟩ := bind_eq_ok_inv h16
              have hs4Eq : s4 = Array.to_slice (Array.make 1#usize [seeds]) :=
                (Result.ok_injective hs4).symm
              subst hs4Eq
              exact .transferAllocateAssign reqLam accLam ixXfer ixAlloc ixAssign
                hZero hDefPos hIxXfer hCpiXfer hIxAlloc hCpiAlloc hIxAssign h17
        · have hDefZero : core.num.U64.saturating_sub reqLam accLam = 0#u64 := by
            simpa only [bne_iff_ne, decide_eq_true_eq, not_not] using hDefNe
          obtain ⟨exactU64, hCast, h5⟩ := bind_eq_ok_inv h4
          have hCastEq : exactU64 = UScalar.cast .U64 exactBytes := (Result.ok_injective hCast).symm
          subst hCastEq
          obtain ⟨ixAlloc, hIxAlloc, h6⟩ := bind_eq_ok_inv h5
          obtain ⟨s, hs, h7⟩ := bind_eq_ok_inv h6
          have hsEq : s = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
            (Result.ok_injective hs).symm
          subst hsEq
          obtain ⟨s1, hs1, h8⟩ := bind_eq_ok_inv h7
          have hs1Eq : s1 = Array.to_slice (Array.make 1#usize [seeds]) :=
            (Result.ok_injective hs1).symm
          subst hs1Eq
          obtain ⟨⟨r2, u2⟩, hCpiAlloc, h9⟩ := bind_eq_ok_inv h8
          cases u2
          obtain ⟨cf2, hcf2, h10⟩ := bind_eq_ok_inv h9
          cases r2 with
          | Err e =>
            rw [try_branch_err] at hcf2
            have hcf2' : cf2 = .Break (.Err e) := (Result.ok_injective hcf2).symm
            subst hcf2'
            exact False.elim (from_residual_pair_err_ne_ok e created h10)
          | Ok u =>
            cases u
            rw [try_branch_ok] at hcf2
            have hcf2' : cf2 = .Continue () := (Result.ok_injective hcf2).symm
            subst hcf2'
            obtain ⟨ixAssign, hIxAssign, h11⟩ := bind_eq_ok_inv h10
            obtain ⟨s2, hs2, h12⟩ := bind_eq_ok_inv h11
            have hs2Eq : s2 = Array.to_slice (Array.make 3#usize [payer, account, sysAcc]) :=
              (Result.ok_injective hs2).symm
            subst hs2Eq
            obtain ⟨s3, hs3, h13⟩ := bind_eq_ok_inv h12
            have hs3Eq : s3 = Array.to_slice (Array.make 1#usize [seeds]) :=
              (Result.ok_injective hs3).symm
            subst hs3Eq
            exact .allocateAssign reqLam accLam ixAlloc ixAssign
              hZero hDefZero hIxAlloc hCpiAlloc hIxAssign h13

/-- Unpacking `plan_deposit_limits_account_v1`: `limits` is the derived PDA (`limits.key = expected`),
non-executable, non-signer, writable, and either (a) `create = false` with `limits.owner = p` and a
valid 64-byte `ASDL` record already stored in `limits`, or (b) `create = true` with
`limits.owner = sys` and empty data (`data_is_empty = .ok true`). -/
theorem plan_deposit_limits_account_v1_ok
    {p masterKey expected sys : PK} {limits : AI} {create : Bool}
    (hEq : PoolPubkeyEqRow)
    (hSysId : solana_sdk_ids.system_program.id = .ok sys)
    (h : deposit_limits.plan_deposit_limits_account_v1 p masterKey limits expected =
      .ok (.Ok create)) :
    limits.key = expected ∧
    limits.executable = false ∧
    limits.is_signer = false ∧
    limits.is_writable = true ∧
    ((create = false ∧ limits.owner = p ∧
        ∃ data back s v,
          AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data limits = .ok (.Ok data, back) ∧
          core.cell.Ref.Insts.CoreOpsDerefDeref.deref data = .ok s ∧
          deposit_limits.decode_deposit_limits_account_v1 s = .ok (.Ok v)) ∨
     (create = true ∧ limits.owner = sys ∧
        solana_account_info.AccountInfo.data_is_empty limits = .ok true)) := by
  unfold deposit_limits.plan_deposit_limits_account_v1 at h
  obtain ⟨b, hb, h⟩ := bind_eq_ok_inv h
  cases b with
  | true => simp only [↓reduceIte] at h; cases Result.ok_injective h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hKey : limits.key = expected := (pubkey_ne_false_iff hEq limits.key expected).mp hb
    cases hEx : limits.executable with
    | true => rw [hEx] at h; simp only [↓reduceIte] at h; cases Result.ok_injective h
    | false =>
      rw [hEx] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hSig : limits.is_signer with
      | true => rw [hSig] at h; simp only [↓reduceIte] at h; cases Result.ok_injective h
      | false =>
        rw [hSig] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hWr : limits.is_writable with
        | false => rw [hWr] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
        | true =>
          rw [hWr] at h; simp only [↓reduceIte] at h
          refine ⟨hKey, rfl, rfl, rfl, ?_⟩
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok_inv h
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h
            have hOwnP : limits.owner = p := (pubkey_eq_true_iff hEq limits.owner p).mp hb1
            obtain ⟨⟨r, back⟩, hBorr, h⟩ := bind_eq_ok_inv h
            cases r with
            | Err => cases Result.ok_injective h
            | Ok data =>
              obtain ⟨s, hDeref, h⟩ := bind_eq_ok_inv h
              obtain ⟨r1, hDec, h⟩ := bind_eq_ok_inv h
              cases r1 with
              | Err => cases Result.ok_injective h
              | Ok v =>
                rcases v with ⟨_, _, m, _, _⟩
                obtain ⟨_, _, h⟩ := bind_eq_ok_inv h
                obtain ⟨b2, _, h⟩ := bind_eq_ok_inv h
                cases b2 with
                | true => simp only [↓reduceIte] at h; cases Result.ok_injective h
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  have hCr : create = false := by
                    have := Result.ok_injective h; cases this; rfl
                  exact Or.inl ⟨hCr, hOwnP, data, back, s, _, hBorr, hDeref, hDec⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            rw [hSysId, bind_ok] at h
            obtain ⟨b2, hb2, h⟩ := bind_eq_ok_inv h
            cases b2 with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
            | true =>
              simp only [↓reduceIte] at h
              have hOwnSys : limits.owner = sys := (pubkey_eq_true_iff hEq limits.owner sys).mp hb2
              obtain ⟨b3, hb3, h⟩ := bind_eq_ok_inv h
              cases b3 with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h
              | true =>
                simp only [↓reduceIte] at h
                have hCr : create = true := by
                  have := Result.ok_injective h; cases this; rfl
                exact Or.inr ⟨hCr, hOwnSys, hb3⟩

/-- Every decoded `ASDL` record has exact byte length `64`. -/
theorem decode_deposit_limits_account_v1_len {s : Slice U8} {v}
    (h : deposit_limits.decode_deposit_limits_account_v1 s = .ok (.Ok v)) :
    s.val.length = 64 := by
  unfold deposit_limits.decode_deposit_limits_account_v1
    deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES at h
  dsimp only at h
  split_ifs at h with hNe
  · cases Result.ok_injective h
  · have hEq : Slice.len s = 64#usize := by
      simpa only [bne_iff_ne, decide_eq_true_eq, not_not] using hNe
    have hVal : (Slice.len s).val = 64 := by
      rw [hEq]; rfl
    rwa [Slice.len_val] at hVal

private theorem slice_index_usize_eq_getElem {α : Type} {s : Slice α} {i : Usize} {x : α}
    (h : Slice.index_usize s i = .ok x) (hlt : i.val < s.val.length) :
    s.val[i.val]'hlt = x := by
  unfold Slice.index_usize at h
  have hSome : s[i]? = some (s.val[i.val]'hlt) := by
    change s.val[i.val]? = some (s.val[i.val]'hlt)
    exact List.getElem?_eq_getElem hlt
  rw [hSome] at h
  exact Result.ok_injective h

/-- **AS2L Payer-Vault Disjointness & CPI Inventory**:
whenever `AS2L` (`process_set_deposit_limits_w24`) succeeds with `create = true`, the funding
payer `authority` is System-owned (`authority.owner = sys`) and therefore disjoint from every
non-System-owned account in physical state (including the Pool-owned native SOL vault, any SPL
token vault or mint, master, lanes, root pages, checkpoints, and nullifier markers), and the
only CPIs performed are one of the three `CreateOrAllocateCpiSequence` System-program sequences
funding `limits` rent from `authority`. -/
theorem as2l_payer_never_vault_and_cpis
    {p sys : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {sPre : State} {a : Slice AI} {ix : Slice U8}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountsMatchState24 cb cl sPre a)
    (hOk : deposit_limits.process_set_deposit_limits_w24 rt p a ix () = .ok (.Ok (), ())) :
    ∃ master limits authority programdata system create,
      Slice.index_usize a 0#usize = .ok master ∧
      Slice.index_usize a 1#usize = .ok limits ∧
      Slice.index_usize a 2#usize = .ok authority ∧
      Slice.index_usize a 3#usize = .ok programdata ∧
      Slice.index_usize a 4#usize = .ok system ∧
      (create = true →
        authority.owner = sys ∧
        (sPre authority.key).copied_owner = sys ∧
        (∀ k, (sPre k).copied_owner ≠ sys → authority.key ≠ k) ∧
        ∃ seeds created,
          CreateOrAllocateCpiSequence authority limits system 64#usize p seeds created) := by
  obtain ⟨paused, md, mt, master, limits, authority, programdata, system, expected, bump, create,
    masterBytes, image, _, hLen, _, h0, h1, h2, h3, h4, _, _, _, _, _, _, hCreate, _⟩ :=
    setLimits_calls_exact hOk
  refine ⟨master, limits, authority, programdata, system, create, h0, h1, h2, h3, h4, ?_⟩
  intro hCr
  obtain ⟨_, sMaster, seeds, created, _, _, hCpi⟩ := hCreate hCr
  unfold deposit_limits.POOL_V24_DEPOSIT_LIMITS_ACCOUNT_BYTES at hCpi
  obtain ⟨hAuthOwn, _, _, _, hSeq⟩ :=
    create_or_allocate_pda_copy_cpis sdk.pubkeyEq sdk.accountClone sdk.systemId hCpi
  have hLen5 : a.val.length = 5 := by
    unfold deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT at hLen
    have hv : (Slice.len a).val = 5 := by rw [hLen]; rfl
    rwa [Slice.len_val] at hv
  have h2lt : (2#usize).val < a.val.length := by rw [hLen5]; decide
  have hAuthAt : a.val[(2#usize).val]'h2lt = authority := slice_index_usize_eq_getElem h2 h2lt
  have hAuthMatch := hMatch (2#usize).val h2lt
  rw [hAuthAt] at hAuthMatch
  have hPreOwn : (sPre authority.key).copied_owner = sys := hAuthMatch.1.symm.trans hAuthOwn
  refine ⟨hAuthOwn, hPreOwn, ?_, seeds, created, hSeq⟩
  intro k hk hEqK
  rw [hEqK] at hPreOwn
  exact hk hPreOwn

/-- **AS2L Limits Account Disjointness**:
whenever `AS2L` succeeds on physical state `sPre`, the target `limits = a[1]` is disjoint from:
1. every account whose pre-state owner is neither `p` nor `sys` (in particular every SPL token
   vault and mint, when `token ≠ p` and `token ≠ sys`);
2. every Pool-owned account whose pre-state data length is `≠ 64` (native SOL vault `0` B,
   nullifier marker `48` B, checkpoint `200` B, master `384` B, lane `928` B, root page `5,184` B). -/
theorem as2l_limits_disjoint_from_protected_accounts
    {p sys : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {sPre : State} {a : Slice AI} {ix : Slice U8}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountsMatchState24 cb cl sPre a)
    (hOk : deposit_limits.process_set_deposit_limits_w24 rt p a ix () = .ok (.Ok (), ())) :
    ∃ limits,
      Slice.index_usize a 1#usize = .ok limits ∧
      ((sPre limits.key).copied_owner = p ∧ (sPre limits.key).copied_data.val.length = 64 ∨
       (sPre limits.key).copied_owner = sys ∧ (sPre limits.key).copied_data.val.length = 0) ∧
      (∀ k, (sPre k).copied_owner ≠ p → (sPre k).copied_owner ≠ sys → k ≠ limits.key) ∧
      (∀ k, (sPre k).copied_owner = p → (sPre k).copied_data.val.length ≠ 64 → k ≠ limits.key) := by
  obtain ⟨_, _, _, master, limits, _, _, _, expected, _, create, _, _, _, hLen, _, _, h1, _, _, _,
    _, _, _, hPlan, _, _, _, _⟩ := setLimits_calls_exact hOk
  have hLen5 : a.val.length = 5 := by
    unfold deposit_limits.POOL_V24_SET_DEPOSIT_LIMITS_ACCOUNT_COUNT at hLen
    have hv : (Slice.len a).val = 5 := by rw [hLen]; rfl
    rwa [Slice.len_val] at hv
  have h1lt : (1#usize).val < a.val.length := by rw [hLen5]; decide
  have hLimAt : a.val[(1#usize).val]'h1lt = limits := slice_index_usize_eq_getElem h1 h1lt
  have hLimMatch := hMatch (1#usize).val h1lt
  rw [hLimAt] at hLimMatch
  obtain ⟨_, _, _, _, hCases⟩ := plan_deposit_limits_account_v1_ok sdk.pubkeyEq sdk.systemId hPlan
  have hShape :
      (sPre limits.key).copied_owner = p ∧ (sPre limits.key).copied_data.val.length = 64 ∨
      (sPre limits.key).copied_owner = sys ∧ (sPre limits.key).copied_data.val.length = 0 := by
    rcases hCases with ⟨_, hOwnP, data, back, s, v, hBorr, hDeref, hDec⟩ | ⟨_, hOwnSys, hEmpty⟩
    · left
      have hOwn : (sPre limits.key).copied_owner = p := hLimMatch.1.symm.trans hOwnP
      have hBytes : s.val = (sPre limits.key).copied_data.val := by
        have h1 := sdk.borrowCarried.1 limits data back hBorr
        have h2 := sdk.borrowCarried.2.1 data s hDeref
        rw [h2, h1, hLimMatch.2.2]
      have hLen64 : s.val.length = 64 := decode_deposit_limits_account_v1_len hDec
      exact ⟨hOwn, hBytes ▸ hLen64⟩
    · right
      have hOwn : (sPre limits.key).copied_owner = sys := hLimMatch.1.symm.trans hOwnSys
      have hZero : (sPre limits.key).copied_data.val.length = 0 := by
        have hEmp := (sdk.dataIsEmpty limits true hEmpty).mp rfl
        rwa [hLimMatch.2.2] at hEmp
      exact ⟨hOwn, hZero⟩
  refine ⟨limits, h1, hShape, ?_, ?_⟩
  · intro k hNp hNs hEqK
    subst hEqK
    rcases hShape with ⟨hp, _⟩ | ⟨hs, _⟩
    · exact hNp hp
    · exact hNs hs
  · intro k hOp hLenNe hEqK
    subst hEqK
    rcases hShape with ⟨_, h64⟩ | ⟨hs, _⟩
    · exact hLenNe h64
    · exact sdk.hPoolNeSys (hOp.symm.trans hs)

/-- **AS2L Protected-Account Frame Theorem**:
under the exact same `setLimitsLink` account/CPI contract used by `processAtW24` (and hence by
`funds_pin5_w24`, `physical_custody_w24`, `pool8_code`, and `single8_code`), a succeeding `AS2L`
instruction:
1. leaves the vault balance (`cash v`) unchanged;
2. leaves every pre-existing Pool-owned account whose data length is `≠ 64` (native vault `0` B,
   nullifier markers `48` B, checkpoints `200` B, master `384` B, lanes `928` B, root pages
   `5,184` B) with identical owner, identical data bytes, and non-decreasing lamports;
3. preserves every occupied nullifier marker (`MarkerOccupied24`). -/
theorem as2l_preserves_protected_accounts
    {p sys : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {v : Vault} {sPre sPost : State} {a : Slice AI} {ix : Slice U8} {e : Event}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hMatch : AccountsMatchState24 cb cl sPre a)
    (hOk : deposit_limits.process_set_deposit_limits_w24 rt p a ix () = .ok (.Ok (), ()))
    (hLink : setLimitsLink p v sPre sPost a ix e) :
    e = .setLimits ∧
    cash v sPost = cash v sPre ∧
    (∀ k, MarkerOccupied24 p sPre k → MarkerOccupied24 p sPost k) ∧
    (∀ k, (sPre k).copied_owner = p → (sPre k).copied_data.val.length ≠ 64 →
      (sPost k).copied_owner = p ∧
      (sPost k).copied_data = (sPre k).copied_data ∧
      (sPre k).copied_lamports.val ≤ (sPost k).copied_lamports.val) := by
  obtain ⟨paused, md, mt, master, limits, auth, pd, sysAI, exp, bump, cr, mb, img, calls⟩ :=
    setLimits_calls_exact hOk
  obtain ⟨he, kl, prep, atom, same, lw⟩ :=
    hLink paused md mt master limits auth pd sysAI exp bump cr mb img calls
  obtain ⟨limits', h1', _, _, hPoolDisj⟩ :=
    as2l_limits_disjoint_from_protected_accounts sdk hMatch hOk
  have hLimEq : limits' = limits := Result.ok_injective (h1'.symm.trans calls.2.2.2.2.1)
  subst limits'
  refine ⟨he, ?_, ?_, ?_⟩
  · rw [write_frame lw kl, cash, cash, same]
  · intro k hk
    exact (setLimits_effect hOk hLink).2.1 k hk
  · intro k hOwn hLenNe
    have hNe : k ≠ limits.key := hPoolDisj k hOwn hLenNe
    have hAtom := atom k hOwn
    have hFr := lw.2.2.2.2.2.2 k hNe
    rw [hFr]
    exact hAtom

#print axioms create_or_allocate_pda_copy_cpis
#print axioms as2l_payer_never_vault_and_cpis
#print axioms as2l_limits_disjoint_from_protected_accounts
#print axioms as2l_preserves_protected_accounts

end V2.Pin10Pool.As2lFrame
