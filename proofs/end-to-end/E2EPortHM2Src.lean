import E2EPortHM2TermShape

/-!
# E2EPortHM2Src: root source with the zero-assign row

`ZRowS` (the adopted row `ZeroAssignCpiLog32` on a Pool root's own run), `PoolRootSourceF16SZ` (`PoolRootSourceF16S` with
`hZ : ZeroAssignCpiLog … log` and `hOk` next to `hBounds`) and `poolRootSourceF16_of_entrypointSZ` (the same discharge as
`poolRootSourceF16_of_entrypointS`, with the row converted from the `Entry32` log to the `Entry` log; the terminal case through
`run32_to_run30_data_owner_rowS`, the others through `zeroAssignCpiLog32_map_lift`, and `hOk` from `processTraceAt7S_cpiOk`).
No `sorry`, no `native_decide`, no new axiom.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.CheckpointRoots.PortS
set_option autoImplicit false
open Aeneas Aeneas.Std AspisX2
open AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.Pool.Combined32 AspisRefine.Pool.Faithful32
open AspisRefine.Pool.InvocationEnv7
open AspisSequenceInvariants.NativeBounds32
open AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Write6
open AspisRefine.Pool.VaultConfig.Handlers12 AspisRefine.Pool.VaultConfig.Prefix8
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix43 AspisRefine.BorrowFix44
open AspisRefine.State.Log5 AspisRefine.State.Runtime6 AspisRefine.State.Fold8
open AspisRefine.State.MarkerFold33
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash3.Cert
open AspisRefine.PoolHash4 AspisRefine.PoolHash27 AspisRefine.PoolHash30
open AspisE2E.MerkleForest AspisE2E.ForestBase AspisE2E.PoolDispatch32
attribute [local instance] Classical.propDecidable
local notation "solana" =>
  processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisE2E.PortH AspisE2E.OracleRow AspisE2E.PortH.G3 AspisE2E.PortH.M1 AspisE2E.PortH.M2
open AspisRefine.Pool.Combined30.PortS AspisRefine.State.MarkerFold33.PortS AspisRefine.Pool.VaultConfig.Write6.PortS AspisRefine.Pool.Combined32.PortS AspisX2.PortS AspisRefine.Pool.InvocationEnv7.PortS AspisE2E.ForestBase.PortS AspisE2E.PoolDispatch32.PortS
variable {sp : TerminalSpec}

/-- The zero-assign row of a Pool root, on the `Entry32` log of the root's own run (`processTraceAt7S`): the adopted
row `ZeroAssignCpiLog32`, pinned to the root's own call (`root = .call ix infos …`), its own entry state `root.pre`, and the
log of its own forward run.  It is stated as the `poolExtra` predicate of `RootClassF16PS`. -/
def ZRowS (sp : TerminalSpec) (pool : solana_pubkey.Pubkey) (u : InvocationPostState)
    (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState) (env : InvocationSyscalls7)
    (root : Execution21) : Prop :=
  ∀ (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21),
    root = .call ix infos sg b a ok body → ix.program_id = pool →
    ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      ZeroAssignCpiLog32 pool u s v w lamportPost root.pre log

/-- Internal 4-way dispatched Pool handler classification (`PoolRootSourceF16`), **DISCHARGED**
from `PoolRootEntrypointF16` by `poolRootSourceF16_of_entrypoint` via
`processAt7_dispatch_faithful_f16` and `run32_to_run30_data_owner`. -/
inductive PoolRootSourceF16SZ (sp : TerminalSpec)
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (root : Execution21) : Prop where
  | initialize
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : initializeTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, initializeTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
      (hOk : ∀ e ∈ log, EntryCpiOk e)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (header : ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
  | checkpoint
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : checkpointTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, checkpointTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
      (hOk : ∀ e ∈ log, EntryCpiOk e)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (header : ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 67#u8])
  | deposit
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (rent : solana_rent.Rent)
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : depositTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulLogs
        (fun l => ∃ st, depositTrace solana pool infos ix.data.slice rent r0 [] = .ok ((.Ok (), st), l))
        u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
      (hOk : ∀ e ∈ log, EntryCpiOk e)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (header : ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
  | terminal
      (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hClock : env.clock = .ok (.Ok clock))
      (hRent : env.rent = .ok (.Ok rent))
      (r0 r1 : Unit) (log : List (Entry Unit))
      (hSrc : runS (sp := sp) solana pool infos ix.data.slice clock.slot rent r0 [] = .ok ((.Ok (), r1), log))
      (hFaithful : DataOwnerFaithfulTerminalS (sp := sp) solana pool infos ix.data.slice clock.slot rent r0 u s v w root)
      (hBounds : WriteLogInBounds u s v w root.pre log)
      (hZ : ZeroAssignCpiLog pool u s v w root.pre log)
      (hOk : ∀ e ∈ log, EntryCpiOk e)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (header : ix.data.slice.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])

private theorem dataOwnerFaithfulLogs_of_faithfulLogs6Z {R : Type}
    {successLogs : List (Entry R) → Prop}
    {u : InvocationPostState} {s : SignedInvocationPostState}
    {v : InvocationPostState} {w : WriteDataPostState}
    {root : Execution21}
    (h : FaithfulLogs6 successLogs u s v w root) :
    DataOwnerFaithfulLogs successLogs u s v w root := by
  intro hSucc log hLog k
  have hEnd := h hSucc log hLog
  unfold Endpoint at hEnd
  rw [hEnd]
  exact ⟨rfl, rfl⟩


private theorem bind_plain32_inv_c {R α β : Type}
    (m : Result α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind (plain32 m) f s = .ok (b, sOut)) :
    ∃ a, m = .ok a ∧ f a s = .ok (b, sOut) := by
  unfold StateT.bind plain32 at h
  obtain ⟨⟨a, s'⟩, hm, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  obtain ⟨a', hm', heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hm
  cases Result.ok_injective heq
  exact ⟨a, hm', hf⟩

-- source proofs/end-to-end/E2ECheckpointRootInvariant.lean:654-661 (AspisE2E.CheckpointRoots.bind_trace32_inv_c)
private theorem bind_trace32_inv_c {R α β : Type}
    (t : Trace32 R α) (f : α → Trace32 R β)
    (s : List (Entry32 R)) (b : β) (sOut : List (Entry32 R))
    (h : StateT.bind t f s = .ok (b, sOut)) :
    ∃ a s', t s = .ok (a, s') ∧ f a s' = .ok (b, sOut) := by
  unfold StateT.bind at h
  obtain ⟨⟨a, s'⟩, ht, hf⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  exact ⟨a, s', ht, hf⟩

-- source proofs/end-to-end/E2ECheckpointRootInvariant.lean:663-668 (AspisE2E.CheckpointRoots.plain32_ok_inv_c)
private theorem plain32_ok_inv_c {R α : Type} (m : Result α) (s s' : List (Entry32 R)) (a : α)
    (h : plain32 m s = .ok (a, s')) : m = .ok a ∧ s' = s := by
  unfold plain32 at h
  obtain ⟨a', hm, heq⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ h
  cases Result.ok_injective heq
  exact ⟨hm, rfl⟩


-- Adapt the dispatch inversion in E2EPortH8Native to preserve raw header bytes.
-- source proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:1122-1151 (AspisE2E.FaithfulVaultEffect.DispatchedWithMagic)
inductive DispatchedWithMagicS (sp : TerminalSpec)
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1)) : Prop where
  | init (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : data.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8])
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : initializeTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagicS (sp := sp) env program_id accounts data log
  | checkpoint (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : data.val.take 4 = [65#u8, 83#u8, 56#u8, 67#u8])
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : checkpointTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagicS (sp := sp) env program_id accounts data log
  | deposit (rent : solana_rent.Rent) (log30 : List (Entry processor.SolanaPoolCpiRuntimeV1))
      (hM : data.val.take 4 = [65#u8, 83#u8, 56#u8, 68#u8])
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : depositTrace solana program_id accounts data rent () [] = .ok ((.Ok (), ()), log30))
      (hMap : log = log30.map liftEntry30) :
      DispatchedWithMagicS (sp := sp) env program_id accounts data log
  | terminal (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (hM : data.val.take 4 = [65#u8, 83#u8, 81#u8, 56#u8])
      (hClock : env.clock = .ok (.Ok clock))
      (hRent : env.rent = .ok (.Ok rent))
      (hTr : run32S (sp := sp) solana program_id accounts data clock.slot rent () [] = .ok ((.Ok (), ()), log)) :
      DispatchedWithMagicS (sp := sp) env program_id accounts data log

-- source proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:1153-1316 (AspisE2E.FaithfulVaultEffect.processTraceAt7_with_magic)
theorem processTraceAt7_with_magicS
    (env : InvocationSyscalls7)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8)
    (log : List (Entry32 processor.SolanaPoolCpiRuntimeV1))
    (hTr : processTraceAt7S (sp := sp) env program_id accounts data [] = .ok (.Ok (), log)) :
    DispatchedWithMagicS (sp := sp) env program_id accounts data log := by
  have hMkMagic : ∀ (magic sArr : Slice U8) (c0 c1 c2 c3 : U8),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        data { «end» := 4#usize } = .ok magic →
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8))
        (Array.make 4#usize [c0, c1, c2, c3]) () = .ok sArr →
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 magic sArr = .ok true →
      data.val.take 4 = [c0, c1, c2, c3] := by
    intro magic sArr c0 c1 c2 c3 hM hs hEq
    have hsVal : sArr.val = [c0, c1, c2, c3] := by
      have hs' : sArr = Array.to_slice (Array.make 4#usize [c0, c1, c2, c3]) := Result.ok_injective hs.symm
      rw [hs']; rfl
    have hDec : magic = sArr := by
      rw [byte_slice_eq3] at hEq
      exact of_decide_eq_true (Result.ok_injective hEq)
    have hMagVal : magic.val = data.val.take 4 := by
      simp only [core.slice.index.Slice.index] at hM
      unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hM
      dsimp only at hM
      split at hM
      · have he := Result.ok_injective hM
        rw [← he]
        simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
      · exact False.elim (fail_not_ok hM)
    rw [← hMagVal, hDec, hsVal]
  unfold processTraceAt7S at hTr
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
    SeqRight.seqRight] at hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
  obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
  obtain ⟨r, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
  obtain ⟨cf, hcf, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm; subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
  | Ok u =>
    have hcfEq : cf = .Continue u := Result.ok_injective hcf.symm; subst cf
    by_cases hLt : Slice.len data < 4#usize
    · simp only [hLt, ↓reduceIte] at hTr
      obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr; cases Result.ok_injective hBad
    · simp only [hLt, ↓reduceIte] at hTr
      obtain ⟨r1, log1, hDisp, hTr⟩ := bind_trace32_inv_c _ _ _ _ _ hTr
      cases r1 with
      | Err _ => obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr; cases Result.ok_injective hBad
      | Ok res =>
        cases res with
        | Err _ =>
          obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
          obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
          obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr; cases Result.ok_injective hBad
        | Ok u1 =>
          cases u1
          obtain ⟨_, hLogEq⟩ := plain32_ok_inv_c _ _ _ _ hTr; subst log1
          unfold dispatchTraceAt7S at hDisp
          dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
          obtain ⟨magic, hMag, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
          obtain ⟨s0, hs0, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
          obtain ⟨b0, hb0, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
          cases b0 with
          | true =>
            simp only [↓reduceIte] at hDisp
            obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
            obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
            cases rr with
            | Err e =>
              have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
              obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
              unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
              obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
            | Ok rent =>
              have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
              obtain ⟨⟨r2, rtOut⟩, log2, hInit32, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
              obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv_c _ _ _ _ hDisp
              have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
              subst r2; subst log2; cases rtOut
              obtain ⟨log30, hInit30, hMap⟩ := liftTrace30_inv _ [] log _ hInit32
              simp only [List.nil_append] at hMap
              exact .init rent log30 (hMkMagic magic s0 _ _ _ _ hMag hs0 hb0) hrr hInit30 hMap
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
            obtain ⟨s1, hs1, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
            obtain ⟨b1, hb1, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
            cases b1 with
            | true =>
              simp only [↓reduceIte] at hDisp
              obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
              obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
              cases rr with
              | Err e =>
                have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
              | Ok rent =>
                have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                obtain ⟨⟨r2, rtOut⟩, log2, hChk32, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
                obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                subst r2; subst log2; cases rtOut
                obtain ⟨log30, hChk30, hMap⟩ := liftTrace30_inv _ [] log _ hChk32
                simp only [List.nil_append] at hMap
                exact .checkpoint rent log30 (hMkMagic magic s1 _ _ _ _ hMag hs1 hb1) hrr hChk30 hMap
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
              obtain ⟨s2, hs2, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
              obtain ⟨b2, hb2, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
              cases b2 with
              | true =>
                simp only [↓reduceIte] at hDisp
                obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                cases rr with
                | Err e =>
                  have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                  obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                  obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                | Ok rent =>
                  have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                  obtain ⟨⟨r2, rtOut⟩, log2, hDep32, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
                  obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                  have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                  subst r2; subst log2; cases rtOut
                  obtain ⟨log30, hDep30, hMap⟩ := liftTrace30_inv _ [] log _ hDep32
                  simp only [List.nil_append] at hMap
                  exact .deposit rent log30 (hMkMagic magic s2 _ _ _ _ hMag hs2 hb2) hrr hDep30 hMap
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
                obtain ⟨s3, hs3, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                obtain ⟨b3, hb3, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                cases b3 with
                | true =>
                  simp only [↓reduceIte] at hDisp
                  obtain ⟨rc, hrc, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                  obtain ⟨cfc, hcfc, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                  cases rc with
                  | Err e =>
                    have : cfc = .Break (.Err e) := Result.ok_injective hcfc.symm; subst cfc
                    obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                  | Ok clock =>
                    have : cfc = .Continue clock := Result.ok_injective hcfc.symm; subst cfc
                    obtain ⟨rr, hrr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                    obtain ⟨cfr, hcfr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
                    cases rr with
                    | Err e =>
                      have : cfr = .Break (.Err e) := Result.ok_injective hcfr.symm; subst cfr
                      obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
                      obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad; cases Result.ok_injective hBad
                    | Ok rent =>
                      have : cfr = .Continue rent := Result.ok_injective hcfr.symm; subst cfr
                      obtain ⟨⟨r2, rtOut⟩, log2, hRun, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
                      obtain ⟨hOk, hLogEq2⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                      have hr2 : r2 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
                      subst r2; subst log2; cases rtOut
                      exact .terminal clock rent (hMkMagic magic s3 _ _ _ _ hMag hs3 hb3) hrc hrr hRun
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hDisp
                  obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
                  cases core.result.Result.Ok.inj (Result.ok_injective hBad)

#print axioms processTraceAt7_with_magicS

theorem poolRootSourceF16_of_entrypointSZ
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (invoke : InvocationSemantics)
    (verifierBoundary : VRBoundary sp.vr invoke)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame s)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (lamportsCarried : PoolLamportsCarried cellLamports)
    (root : Execution21)
    (hEp : PoolRootEntrypointF16S (sp := sp) env pool cellBytes cellLamports u s v w lamportPost root)
    (hZRow : ZRowS (sp := sp) pool u s v w lamportPost env root) :
    PoolRootSourceF16SZ (sp := sp) env pool cellBytes u s v w root := by
  cases hEp with
  | mk ix infos sg b a ok body hEq hProg hProc hFaith hBounds32 hEO hED hEL =>
    have hZ32 := hZRow ix infos sg b a ok body hEq hProg
    obtain ⟨log32, hTr32⟩ := (processAt7_success_loggedS (sp := sp)) env pool infos ix.data.slice hProc
    rcases (processTraceAt7_with_magicS (sp := sp)) env pool infos ix.data.slice log32 hTr32 with
      ⟨rent, log30, header, hRent, hInit, hMap⟩ |
      ⟨rent, log30, header, hRent, hChk, hMap⟩ |
      ⟨rent, log30, header, hRent, hDep, hMap⟩ |
      ⟨clock, rent, header, hClock, hRent, hRun32⟩
    · subst log32
      have hF6 : FaithfulLogs6
          (fun l => ∃ st, initializeTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), st), l))
          u s v w root := by
        intro succ l hl
        obtain ⟨st, run⟩ := hl
        cases st
        have eq : l = log30 := congrArg Prod.snd (Result.ok_injective (run.symm.trans hInit))
        rw [eq]
        have en := hFaith succ _ hTr32
        unfold Endpoint32 at en
        unfold Endpoint
        rw [en, fold32_map_liftEntry30]
      exact PoolRootSourceF16SZ.initialize ix infos sg b a ok body hEq hProg rent hRent () () log30 hInit
        (dataOwnerFaithfulLogs_of_faithfulLogs6Z hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        ((zeroAssignCpiLog32_map_lift pool u s v w lamportPost log30 root.pre).mp (hZ32 _ hTr32))
        (fun e he => cpiOk_of_lift ((processTraceAt7S_cpiOk (sp := sp) env pool infos ix.data.slice _ hTr32) (liftEntry30 e) (List.mem_map.mpr ⟨e, he, rfl⟩)))
        hEO hED header
    · subst log32
      have hF6 : FaithfulLogs6
          (fun l => ∃ st, checkpointTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), st), l))
          u s v w root := by
        intro succ l hl
        obtain ⟨st, run⟩ := hl
        cases st
        have eq : l = log30 := congrArg Prod.snd (Result.ok_injective (run.symm.trans hChk))
        rw [eq]
        have en := hFaith succ _ hTr32
        unfold Endpoint32 at en
        unfold Endpoint
        rw [en, fold32_map_liftEntry30]
      exact PoolRootSourceF16SZ.checkpoint ix infos sg b a ok body hEq hProg rent hRent () () log30 hChk
        (dataOwnerFaithfulLogs_of_faithfulLogs6Z hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        ((zeroAssignCpiLog32_map_lift pool u s v w lamportPost log30 root.pre).mp (hZ32 _ hTr32))
        (fun e he => cpiOk_of_lift ((processTraceAt7S_cpiOk (sp := sp) env pool infos ix.data.slice _ hTr32) (liftEntry30 e) (List.mem_map.mpr ⟨e, he, rfl⟩)))
        hEO hED header
    · subst log32
      have hF6 : FaithfulLogs6
          (fun l => ∃ st, depositTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), st), l))
          u s v w root := by
        intro succ l hl
        obtain ⟨st, run⟩ := hl
        cases st
        have eq : l = log30 := congrArg Prod.snd (Result.ok_injective (run.symm.trans hDep))
        rw [eq]
        have en := hFaith succ _ hTr32
        unfold Endpoint32 at en
        unfold Endpoint
        rw [en, fold32_map_liftEntry30]
      exact PoolRootSourceF16SZ.deposit ix infos sg b a ok body hEq hProg rent hRent () () log30 hDep
        (dataOwnerFaithfulLogs_of_faithfulLogs6Z hF6)
        ((writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp (hBounds32 _ hTr32))
        ((zeroAssignCpiLog32_map_lift pool u s v w lamportPost log30 root.pre).mp (hZ32 _ hTr32))
        (fun e he => cpiOk_of_lift ((processTraceAt7S_cpiOk (sp := sp) env pool infos ix.data.slice _ hTr32) (liftEntry30 e) (List.mem_map.mpr ⟨e, he, rfl⟩)))
        hEO hED header
    · have hF32 : RuntimeFaithful32S (sp := sp) solana pool infos ix.data.slice clock.slot rent ()
          u s v w lamportPost root := by
        intro succ st l run
        have eq : l = log32 := congrArg Prod.snd (Result.ok_injective (run.symm.trans hRun32))
        rw [eq]
        exact hFaith succ _ hTr32
      obtain ⟨log30, hRun30, hBnd30, hDataOwn, hZ30, hOk30⟩ :=
        (AspisE2E.PortH.M2.TS.run32_to_run30_data_owner_rowS (sp := sp)) pool eqRow clone metas createExecute createBoundary
          createMeta allocateMeta assignMeta transferMeta invoke verifierBoundary
          u s v w lamportPost unsignedFrame signedFrame createFrame verifierFrame
          writeData lamportBoundary cellLamports lamportsCarried
          infos ix.data.slice clock.slot rent log32 root hEL hRun32 hF32 (hBounds32 _ hTr32)
          (hZ32 _ hTr32) (processTraceAt7S_cpiOk (sp := sp) env pool infos ix.data.slice _ hTr32)
      exact PoolRootSourceF16SZ.terminal ix infos sg b a ok body hEq hProg clock rent hClock hRent
        () () log30 hRun30 hDataOwn hBnd30 hZ30 hOk30 hEO hED header


-- source proofs/end-to-end/E2ECheckpointRootInvariant.lean:670-792 (AspisE2E.CheckpointRoots.initialize_of_entrypoint_magic)
/-- If a `PoolRootEntrypointF16` root carries the `AS8I` initialize 4-byte magic prefix
(`[65#u8, 83#u8, 56#u8, 73#u8]`), per-invocation `processAt7 env` MUST dispatch to
`initializeTrace` under `env.rent` (not checkpoint/deposit/terminal). -/
theorem initialize_of_entrypoint_magicSZ
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (hProc : (processAt7V sp.host) env pool infos ix.data.slice = .ok (.Ok ()))
    (hFaith : RuntimeFaithfulPool33S (sp := sp) env pool infos ix.data.slice u s v w lamportPost root)
    (hBounds : ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      WriteLogInBounds32 u s v w lamportPost root.pre log)
    (hZ32 : ∀ log, processTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (), log) →
      ZeroAssignCpiLog32 pool u s v w lamportPost root.pre log)
    (hMagic : ix.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]) :
    ∃ rent log30,
      env.rent = .ok (.Ok rent) ∧
      initializeTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), ()), log30) ∧
      DataOwnerFaithfulLogs
        (fun l => ∃ st, initializeTrace solana pool infos ix.data.slice rent () [] = .ok ((.Ok (), st), l))
        u s v w root ∧
      WriteLogInBounds u s v w root.pre log30 ∧
      ZeroAssignCpiLog pool u s v w root.pre log30 ∧ (∀ e ∈ log30, EntryCpiOk e) := by
  obtain ⟨log, hTr⟩ := (processAt7_success_loggedS (sp := sp)) env pool infos ix.data.slice hProc
  have hDisp : dispatchTraceAt7S (sp := sp) env pool infos ix.data.slice [] = .ok (.Ok (.Ok ()), log) := by
    unfold processTraceAt7S at hTr
    dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift,
      SeqRight.seqRight] at hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨r0, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    obtain ⟨cf, hcf, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
    cases r0 with
    | Err e =>
      have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
      subst cf
      obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
      obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
      cases Result.ok_injective hBad
    | Ok u0 =>
      have hcfEq : cf = .Continue u0 := Result.ok_injective hcf.symm
      subst cf
      by_cases hLt : Slice.len ix.data.slice < 4#usize
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
        cases Result.ok_injective hBad
      · simp only [hLt, ↓reduceIte] at hTr
        obtain ⟨r1, log1, hD, hTr⟩ := bind_trace32_inv_c _ _ _ _ _ hTr
        cases r1 with
        | Err e =>
          obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
          cases Result.ok_injective hBad
        | Ok res =>
          cases res with
          | Ok u2 =>
            cases u2
            obtain ⟨_, hLogEq⟩ := plain32_ok_inv_c _ _ _ _ hTr
            subst hLogEq; exact hD
          | Err e =>
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
            obtain ⟨_, _, hTr⟩ := bind_plain32_inv_c _ _ _ _ _ hTr
            obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hTr
            cases Result.ok_injective hBad
  unfold dispatchTraceAt7S at hDisp
  dsimp only [StateT.instMonad, Bind.bind, MonadLift.monadLift, liftM, MonadLiftT.monadLift] at hDisp
  obtain ⟨magic, hMagicSlice, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨s0, hs0Slice, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨b, hbEq, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  have hMagVal : magic.val = ix.data.slice.val.take 4 := by
    simp only [core.slice.index.Slice.index] at hMagicSlice
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at hMagicSlice
    dsimp only at hMagicSlice
    split at hMagicSlice
    · have he := Result.ok_injective hMagicSlice
      rw [← he]
      simp [Slice.val, Slice.from, List.slice, Data.ListN.ListN.from_to_inverse]
    · exact False.elim (fail_not_ok hMagicSlice)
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
    rw [byte_slice_eq3, hMagEqS0] at hbEq
    simpa using (Result.ok_injective hbEq).symm
  subst hbTrue
  simp only [↓reduceIte] at hDisp
  obtain ⟨r, hr, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  obtain ⟨cf, hcf, hDisp⟩ := bind_plain32_inv_c _ _ _ _ _ hDisp
  cases r with
  | Err e =>
    have hcfEq : cf = .Break (.Err e) := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨hBad, _⟩ := plain32_ok_inv_c _ _ _ _ hDisp
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hBad
    obtain ⟨_, _, hBad⟩ := AspisRefine.Pool.bind_ok_inv _ _ _ hBad
    cases Result.ok_injective hBad
  | Ok rent =>
    have hcfEq : cf = .Continue rent := Result.ok_injective hcf.symm
    subst cf
    obtain ⟨⟨r1, rtOut⟩, log1, hInit32, hDisp⟩ := bind_trace32_inv_c _ _ _ _ _ hDisp
    obtain ⟨hOk, hLogEq⟩ := plain32_ok_inv_c _ _ _ _ hDisp
    have hr1 : r1 = .Ok () := core.result.Result.Ok.inj (Result.ok_injective hOk)
    subst hr1; subst hLogEq
    cases rtOut
    obtain ⟨log30, hInit30, hMap⟩ := liftTrace30_inv _ [] log _ hInit32
    simp only [List.nil_append] at hMap
    refine ⟨rent, log30, hr, hInit30, ?_,
      (writeLogInBounds32_map_liftEntry30 u s v w lamportPost root.pre log30).mp
        (hMap ▸ hBounds log hTr),
      (zeroAssignCpiLog32_map_lift pool u s v w lamportPost log30 root.pre).mp (hMap ▸ hZ32 log hTr),
      fun e he => cpiOk_of_lift ((processTraceAt7S_cpiOk (sp := sp) env pool infos ix.data.slice log hTr) (liftEntry30 e)
        (by rw [hMap]; exact List.mem_map.mpr ⟨e, he, rfl⟩))⟩
    intro hSucc log30' ⟨outR, hInit'⟩ k
    have hSame : log30' = log30 := congrArg Prod.snd (Result.ok_injective (hInit'.symm.trans hInit30))
    rw [hSame]
    have hEnd := hFaith hSucc log hTr
    unfold Endpoint32 at hEnd
    rw [hEnd, hMap, fold32_map_liftEntry30]
    exact ⟨rfl, rfl⟩


#print axioms poolRootSourceF16_of_entrypointSZ

end AspisE2E.CheckpointRoots.PortS
