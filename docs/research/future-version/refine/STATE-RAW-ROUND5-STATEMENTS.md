# STATE-RAW round 5 — full compiled statements and audits

## AspisStateRawWriteStage5.lean

Attempt `STATE-RAW-r5-AspisStateRawWriteStage5-1794989714290792000`, SHA256 `eb2625f21e989e990c8c59911b7ced7b79a95deb8ebffdfe8cbcce361e28df1e`.

```text
@AspisRefine.State.RawWriteStage5.checked_from_entry5 : ∀ {R : Type} (_u : AspisX2.InvocationPostState)
  (_s : AspisX2.SignedInvocationPostState) (_v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (xs : List (AspisRefine.Pool.Combined30.Entry R))
  (facts :
    ∀ e ∈ xs,
      ∃ a start stop bytes,
        e = AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes (Aeneas.Std.core.result.Result.Ok ()) ∧
          ↑start ≤ ↑stop ∧
            ↑stop - ↑start = (↑bytes).length ∧
              ↑stop ≤ (↑(before a.key).copied_data.deref).length ∧
                AspisX2.account_write.write_account_data_v1 a start stop bytes =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  AspisRefine.State.Fold9.CheckedWrites9 w before xs
@AspisRefine.State.RawWriteStage5.write_position5 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (before : AspisX2.PhysicalAccountState) (prior tail : List (AspisRefine.Pool.Combined30.Entry R))
  (a : AspisX2.solana_account_info.AccountInfo) (start stop : Aeneas.Std.Usize) (bytes : Aeneas.Std.Slice Aeneas.Std.U8)
  (answer : Aeneas.Std.core.result.Result Unit AspisX2.solana_program_error.ProgramError),
  AspisRefine.Pool.Faithful31.fold u s v w before
      (prior ++ AspisRefine.Pool.Combined30.Entry.WRITE a start stop bytes answer :: tail) =
    AspisRefine.Pool.Faithful31.fold u s v w
      (w a start stop bytes (AspisRefine.Pool.Faithful31.fold u s v w before prior)) tail
@AspisRefine.State.RawWriteStage5.initialize_stage5 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (created : AspisX2.pair_forest.InitializeCreatedV1) (master : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (lanes : Aeneas.Std.Slice (Aeneas.Std.Array Aeneas.Std.U8 768#usize))
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (lengths :
    ∀ (slot index : Aeneas.Std.Usize) (a : AspisX2.solana_account_info.AccountInfo) (len : Aeneas.Std.Usize),
      ↑slot < 9 →
        AspisX2.pair_forest.initialize_created_account_index_v1 slot = Aeneas.Std.Result.ok index →
          accounts.index_usize index = Aeneas.Std.Result.ok a →
            AspisX2.pair_forest.initialize_data_len_v1 accounts created slot =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len) →
              ↑len = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial a.key).copied_data.deref).length)
  (h :
    AspisRefine.State.Log5.initializeWrites accounts created master lanes initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ xs,
    out = initial ++ xs ∧
      xs.length = 9 ∧
        AspisRefine.State.Fold9.CheckedWrites9 w (AspisRefine.Pool.Faithful31.fold u s v w before initial) xs
@AspisRefine.State.RawWriteStage5.checkpoint_stage5 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (borrow :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key =>
      (AspisRefine.Pool.Faithful31.fold u s v w before initial key).copied_data.deref)
  (checkpoint master : AspisX2.solana_account_info.AccountInfo) (len : Aeneas.Std.Usize)
  (ci : Aeneas.Std.Array Aeneas.Std.U8 192#usize) (mi : Aeneas.Std.Array Aeneas.Std.U8 384#usize)
  (length : ↑len = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial checkpoint.key).copied_data.deref).length)
  (h :
    AspisRefine.State.Log5.checkpointWrites checkpoint master len ci mi initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ xs,
    out = initial ++ xs ∧
      xs.length = 2 ∧
        AspisRefine.State.Fold9.CheckedWrites9 w (AspisRefine.Pool.Faithful31.fold u s v w before initial) xs
@AspisRefine.State.RawWriteStage5.deposit_stage5 : ∀ {R : Type} (u : AspisX2.InvocationPostState)
  (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState) (w : AspisX2.WriteDataPostState)
  (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w) (before : AspisX2.PhysicalAccountState)
  (initial out : List (AspisRefine.Pool.Combined30.Entry R))
  (borrow :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key =>
      (AspisRefine.Pool.Faithful31.fold u s v w before initial key).copied_data.deref)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (writable : Aeneas.Std.Usize)
  (created : Option Aeneas.Std.Usize) (mode : AspisX2.pair_forest.PairForestDepositPageModeV1)
  (inputs : AspisX2.pair_forest.DepositInputsV1)
  (shortcut :
    ∀ (a : AspisX2.solana_account_info.AccountInfo) (n index : Aeneas.Std.Usize)
      (la : AspisX2.solana_account_info.AccountInfo) (pw : AspisX2.pair_forest.RootPageWriteV1)
      (pe : AspisX2.error.PoolV1ProgramError),
      accounts.index_usize AspisX2.pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = Aeneas.Std.Result.ok la →
        AspisX2.pair_forest.deposit_page_write_v1 mode writable la.key inputs = Aeneas.Std.Result.ok (index, pw, pe) →
          accounts.index_usize index = Aeneas.Std.Result.ok a →
            created = Option.some n →
              ↑n = (↑(AspisRefine.Pool.Faithful31.fold u s v w before initial a.key).copied_data.deref).length)
  (h :
    AspisRefine.State.Log5.depositWrites accounts writable created mode inputs initial =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (), out)),
  ∃ xs,
    out = initial ++ xs ∧
      AspisRefine.State.Fold9.CheckedWrites9 w (AspisRefine.Pool.Faithful31.fold u s v w before initial) xs
'AspisRefine.State.RawWriteStage5.checked_from_entry5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawWriteStage5.write_position5' depends on axioms: [propext,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.State.RawWriteStage5.initialize_stage5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawWriteStage5.checkpoint_stage5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawWriteStage5.deposit_stage5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawOccurrence4
import AspisStateTerminalBounds9
import AspisVaultWriteLogRanges6
import AspisStateLogAudit5

/-! Source WRITE stages on their ordered physical predecessors. These local
lemmas retain refreshed-length obligations; they are not the raw F3 result. -/
noncomputable section
namespace AspisRefine.State.RawWriteStage5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6 AspisRefine.State.Fold9

/-- Transport source checks over a WRITE-only suffix. Lengths are supplied
at the stage entry; the boundary proves their preservation through every
previous WRITE, including aliases. -/
theorem checked_from_entry5 {R : Type}
    (_u : InvocationPostState) (_s : SignedInvocationPostState) (_v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (xs : List (Entry R))
    (facts : ∀ e ∈ xs, ∃ a start stop bytes,
      e = .WRITE a start stop bytes (.Ok ()) ∧
      start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
      stop.val ≤ (before a.key).copied_data.deref.val.length ∧
      account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) :
    CheckedWrites9 w before xs := by
  induction xs generalizing before with
  | nil => trivial
  | cons e rest ih =>
    obtain ⟨a,start,stop,bytes,rfl,hs,hz,he,ok⟩ := facts e (by simp)
    refine ⟨rfl,hs,hz,he,ok,?_⟩
    have fields := AspisRefine.State.MarkerSize32.write_fields w boundary a start stop bytes before hs hz he ok
    apply ih (w a start stop bytes before)
    intro e member
    obtain ⟨b,i,j,bs,eq,hi,hj,hk,hb⟩ := facts e (by simp [member])
    exact ⟨b,i,j,bs,eq,hi,hj,by rwa [(fields b.key).2],hb⟩

/-- Exact prefix equation for any WRITE of any handler, retaining its full
AccountCopy predecessor and suffix endpoint, not just its entry length. -/
theorem write_position5 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (before : PhysicalAccountState)
    (prior tail : List (Entry R)) (a : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8)
    (answer : core.result.Result Unit solana_program_error.ProgramError) :
    fold u s v w before (prior ++ .WRITE a start stop bytes answer :: tail) =
      fold u s v w (w a start stop bytes (fold u s v w before prior)) tail := by
  simp only [fold,List.foldl_append,List.foldl_cons,effect]

/-- AS8I's complete nine-WRITE suffix. The source length equations here are
local composition obligations, explicitly retained for the creation join. -/
theorem initialize_stage5 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (lengths : ∀ slot index a len, slot.val < 9 →
      pair_forest.initialize_created_account_index_v1 slot = .ok index →
      Slice.index_usize accounts index = .ok a →
      pair_forest.initialize_data_len_v1 accounts created slot = .ok (.Ok len) →
      len.val = (fold u s v w before initial a.key).copied_data.deref.val.length)
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out)) :
    ∃ xs, out = initial ++ xs ∧ xs.length = 9 ∧
      CheckedWrites9 w (fold u s v w before initial) xs := by
  obtain ⟨xs,eq,facts⟩ := initialize_log_ranges accounts created master lanes initial out h
  obtain ⟨ys,eq',size,allWrites⟩ := initialize_writes_log accounts created master lanes initial out h
  have same : xs = ys := List.append_cancel_left (eq.symm.trans eq')
  refine ⟨xs,eq,by simpa only [same] using size,?_⟩
  apply checked_from_entry5 u s v w boundary
  intro e member
  have shape : e.isWrite = true := by
    rw [← same] at allWrites
    exact List.all_eq_true.mp allWrites e member
  cases e with
  | pool c => cases shape
  | verifier c => cases shape
  | WRITE a start stop bytes answer =>
    obtain ⟨slot,index,len,bound,idx,input,read,range,ha,ok⟩ := facts a start stop bytes answer member
    subst answer
    exact ⟨a,start,stop,bytes,rfl,range.1,range.2.1,
      by rw [← lengths slot index a len bound idx input read]; exact range.2.2,ok⟩

/-- AS8C's two WRITEs, with the master applied to the checkpoint's post even
if the account keys alias. The checkpoint shortcut is not assumed at root. -/
theorem checkpoint_stage5 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (initial out : List (Entry R))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (fold u s v w before initial key).copied_data.deref))
    (checkpoint master : solana_account_info.AccountInfo) (len : Usize)
    (ci : Array U8 192#usize) (mi : Array U8 384#usize)
    (length : len.val = (fold u s v w before initial checkpoint.key).copied_data.deref.val.length)
    (h : checkpointWrites checkpoint master len ci mi initial = .ok (.Ok (),out)) :
    ∃ xs, out = initial ++ xs ∧ xs.length = 2 ∧
      CheckedWrites9 w (fold u s v w before initial) xs := by
  obtain ⟨ms,read,fc,fm,wc,wm,eq⟩ := checkpoint_suffix checkpoint master len ci mi initial out h
  have ml := account_data_length _ borrow master ms read
  refine ⟨_,eq,rfl,?_⟩
  apply checked_from_entry5 u s v w boundary
  intro e member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · have range := range_facts _ _ _ _ fc
    exact ⟨checkpoint,_,_,_,rfl,range.1,range.2.1,by rw [← length]; exact range.2.2,wc⟩
  · have range := range_facts _ _ _ _ fm
    exact ⟨master,_,_,_,rfl,range.1,range.2.1,by rw [← ml]; exact range.2.2,wm⟩

/-- AS8D's lane and all three root-page variants. The shortcut equation is
retained here for the separate preparation/settlement composition. -/
theorem deposit_stage5 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (initial out : List (Entry R))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (fold u s v w before initial key).copied_data.deref))
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1)
    (shortcut : ∀ a n index la pw pe,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
      pair_forest.deposit_page_write_v1 mode writable la.key inputs = .ok (index,pw,pe) →
      Slice.index_usize accounts index = .ok a → created = some n →
      n.val = (fold u s v w before initial a.key).copied_data.deref.val.length)
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
    ∃ xs, out = initial ++ xs ∧ CheckedWrites9 w (fold u s v w before initial) xs := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    have sourceFacts : ∃ la le pa pw ll pl,
        rootWrites pa pw (initial ++ [.WRITE la 0#usize le
          (Array.to_slice inputs.next_lane_image) (.Ok ())]) = .ok (.Ok (),out) ∧
        pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
        pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
        pair_forest.write_range_fits_v1 ll 0#usize le
          (Slice.len (Array.to_slice inputs.next_lane_image)) = .ok true ∧
        pair_forest.root_page_write_fits_v1 pw pl = .ok true ∧
        account_write.write_account_data_v1 la 0#usize le
          (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
        (∀ n, created = some n → n.val =
          (fold u s v w before initial pa.key).copied_data.deref.val.length) := by
      refine ⟨_,_,_,_,_,_,h,by assumption,by assumption,by assumption,by assumption,by assumption,?_⟩
      intro n hn
      exact shortcut _ n _ _ _ _ (by assumption) (by assumption) (by assumption) hn
    obtain ⟨la,le,a,pw,ll,pl,rootCall9,read,pageRead,fit,pageFit,laneOk,short⟩ := sourceFacts
    have len := account_data_length _ borrow la ll read
    have laneCheck := checked_singleton9 (R := R) w _ la 0#usize le _ ll len fit laneOk
    have fields := AspisRefine.State.MarkerSize32.write_fields w boundary la 0#usize le
      (Array.to_slice inputs.next_lane_image) _ laneCheck.2.1 laneCheck.2.2.1 laneCheck.2.2.2.1 laneOk
    have plen := created_or_read_length _ borrow a created pl short pageRead
    have nextLen : pl.val = (w la 0#usize le (Array.to_slice inputs.next_lane_image)
        (fold u s v w before initial) a.key).copied_data.deref.val.length :=
      plen.trans (fields a.key).2.symm
    obtain ⟨pages,pageEq,pageCheck⟩ := rootWrites_checked9 w boundary _ a pw pl nextLen
      pageFit _ _ rootCall9
    refine ⟨.WRITE la 0#usize le (Array.to_slice inputs.next_lane_image) (.Ok ()) :: pages,?_,
      laneCheck.1,laneCheck.2.1,laneCheck.2.2.1,laneCheck.2.2.2.1,laneCheck.2.2.2.2.1,pageCheck⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using pageEq

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checked_from_entry5
#check @write_position5
#check @initialize_stage5
#check @checkpoint_stage5
#check @deposit_stage5
#print axioms checked_from_entry5
#print axioms write_position5
#print axioms initialize_stage5
#print axioms checkpoint_stage5
#print axioms deposit_stage5
end AspisRefine.State.RawWriteStage5
end
```

## AspisStateRawPdaCopy5.lean

Attempt `STATE-RAW-r5-AspisStateRawPdaCopy5-1794989246207884000`, SHA256 `9ae8ea3937119a02529b6a4bf7d81dd54cef5044405ba49daca966cd589ea5f0`.

```text
AspisRefine.State.RawPdaCopy5.pda_copy_endpoint5 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (initial out : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (payer target system : AspisX2.solana_account_info.AccountInfo) (size : Aeneas.Std.Usize)
  (pool : solana_pubkey.Pubkey) (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))
  (copy : AspisX2.account_write.AccountCopyV1)
  (h :
    AspisX2.processor.create_or_allocate_pda_copy_v1 (AspisRefine.Pool.Logged28.logged solana) (r, initial) payer target
        system size pool seeds =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok copy, a, out)),
  AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool out) target.key =
    copy
'AspisRefine.State.RawPdaCopy5.pda_copy_endpoint5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get]
```

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawOccurrence4
import AspisPoolSeedCreationPhysical

/-! The unseeded creation helper's final refreshed copy on the SAME ordered
source fold. No length or account-type conclusion is made a hypothesis. -/
noncomputable section
namespace AspisRefine.State.RawPdaCopy5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open Lean Meta Elab Tactic in
elab "copy_clone_subst5" row:ident : tactic => withMainContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      unless ty.isAppOfArity ``Eq 3 do continue
      let lhs := ty.getAppArgs[1]!
      unless lhs.isAppOf ``AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone do continue
      let proof ← Term.exprToSyntax (mkFVar d.fvarId)
      evalTactic (← `(tactic| have := $row _ _ _ $proof))
  evalTactic (← `(tactic| subst_vars))

/-- The final source operation is a signed copy of index one. Its returned
AccountCopy equals the physical target at that operation's actual post-state.
The initial log is retained and every prior primitive is folded before it. -/
theorem pda_copy_endpoint5
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (r a : processor.SolanaPoolCpiRuntimeV1) (initial out : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (payer target system : solana_account_info.AccountInfo) (size : Usize)
    (pool : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_pda_copy_v1 (logged solana) (r,initial)
      payer target system size pool seeds = .ok (.Ok copy,(a,out))) :
    fold u s v w before (out.map Entry.pool) target.key = copy := by
  have raw (r a : processor.SolanaPoolCpiRuntimeV1) (ix infos seeds index copy)
      (call : processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 r ix infos seeds index = .ok (.Ok copy,a)) :
      account_write.invoke_signed_copy_v1 ix infos seeds index = .ok (.Ok copy) := by
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_v1 at call
    obtain ⟨answer,hr,he⟩ := bind_ok_inv _ _ _ call
    have eq := congrArg Prod.fst (Result.ok_injective he)
    simp only at eq
    rwa [eq] at hr
  unfold processor.create_or_allocate_pda_copy_v1 at h
  trace_steps h
  all_goals
    try casesm* _ × _
    trace_steps h
    copy_clone_subst5 clone
    unfold logged appendCall at h
    dsimp only at h
    trace_steps h
    all_goals
      have he := Result.ok_injective h
      try casesm* _ × _
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      simp only [List.map_append,List.map_singleton,fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,poolEffect]
      change s _ _ _ _ _ = copy
      apply visible _ _ _ 1#usize copy _ _
      · rw [← boundary]
        apply raw
        assumption
      · simp [Array.to_slice,Array.make,Slice.index_usize]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @pda_copy_endpoint5
#print axioms pda_copy_endpoint5
end AspisRefine.State.RawPdaCopy5
end
```

## AspisStateRawCheckpoint5.lean

Attempt `STATE-RAW-r5-AspisStateRawCheckpoint5-1794989630118815000`, SHA256 `75c6715492f762b545fa31ac89cc922131a97f1fe84f2abd411dacc5dba9cdd8`.

```text
AspisRefine.State.RawCheckpoint5.checkpoint_length5 : ∀ (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
  (execute : AspisX2.SignedCopyOneSemantics)
  (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
  (u : AspisX2.InvocationPostState) (s : AspisX2.SignedInvocationPostState) (v : AspisX2.InvocationPostState)
  (w : AspisX2.WriteDataPostState) (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
  (before : AspisX2.PhysicalAccountState) (pool : solana_pubkey.Pubkey)
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (plan : AspisX2.pair_forest.PlannedPairForestCheckpointAccountsV1) (prep : AspisX2.processor.FreshPdaPreparationV1)
  (r a : AspisX2.processor.SolanaPoolCpiRuntimeV1)
  (calls : List (AspisRefine.Pool.Logged28.CallRecord AspisX2.processor.SolanaPoolCpiRuntimeV1))
  (created : Option AspisX2.account_write.AccountCopyV1) (checkpoint : AspisX2.solana_account_info.AccountInfo)
  (input :
    accounts.index_usize AspisX2.pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = Aeneas.Std.Result.ok checkpoint)
  (rent : AspisX2.solana_rent.Rent) (len : Aeneas.Std.Usize)
  (borrow :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key =>
      (AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
            key).copied_data.deref)
  (creation :
    AspisX2.pair_forest.create_checkpoint_account_if_needed_v1 (AspisRefine.Pool.Logged28.logged solana) pool accounts
        plan prep (r, []) =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok created, a, calls))
  (zeroed :
    AspisX2.pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok len)),
  ↑len =
    (↑(AspisRefine.Pool.Faithful31.fold u s v w before (List.map AspisRefine.Pool.Combined30.Entry.pool calls)
              checkpoint.key).copied_data.deref).length
'AspisRefine.State.RawCheckpoint5.checkpoint_length5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.solana_rent.Rent,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source (including every hypothesis and proof):

```lean
import AspisStateRawPdaCopy5
import AspisStateRawWriteStage5

/-! AS8C creation-to-WRITE length join. All equations retain the actual
source log prefix; no created-length equality is a hypothesis. -/
noncomputable section
namespace AspisRefine.State.RawCheckpoint5
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.State.RawPdaCopy5 AspisRefine.State.RawWriteStage5
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- The absent-copy branch reads the physical SDK state. The present-copy
branch reads the refreshed CPI copy proved at its exact folded post-state. -/
theorem checkpoint_length5
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute s)
    (before : PhysicalAccountState)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (plan : pair_forest.PlannedPairForestCheckpointAccountsV1)
    (prep : processor.FreshPdaPreparationV1)
    (r a : processor.SolanaPoolCpiRuntimeV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (created : Option account_write.AccountCopyV1)
    (checkpoint : solana_account_info.AccountInfo)
    (input : Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok checkpoint)
    (rent : solana_rent.Rent) (len : Usize)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (fold u s v w before (calls.map Entry.pool) key).copied_data.deref))
    (creation : pair_forest.create_checkpoint_account_if_needed_v1 (logged solana) pool accounts
      plan prep (r,[]) = .ok (.Ok created,(a,calls)))
    (zeroed : pair_forest.checkpoint_zeroed_data_len_v1 pool checkpoint created rent = .ok (.Ok len)) :
    len.val = (fold u s v w before (calls.map Entry.pool) checkpoint.key).copied_data.deref.val.length := by
  cases created with
  | none =>
    unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
    trace_steps zeroed
    all_goals exact account_data_length _ borrow checkpoint len (by assumption)
  | some copy =>
    unfold pair_forest.create_checkpoint_account_if_needed_v1 at creation
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at creation
    trace_steps creation
    all_goals
      try casesm* _ × _
      have he := Result.ok_injective creation
      cases he
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      have same : ∃ payer target system size seeds answer,
          Slice.index_usize accounts pair_forest.FOREST_MINT_OR_CHECKPOINT_ACCOUNT_INDEX = .ok target ∧
          processor.create_or_allocate_pda_copy_v1 (logged solana) (r,[]) payer target system size pool seeds =
            .ok (answer,(a,calls)) ∧
          core.result.Result.Insts.CoreOpsTry.branch answer = .ok (.Continue copy) := by
        exact ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption⟩
      obtain ⟨payer,target,system,size,seeds,answer,index,call,branch⟩ := same
      have answerEq : answer = .Ok copy := by
        cases answer with
        | Ok c =>
          have eq : c = copy := by simpa only [core.result.Result.Insts.CoreOpsTry.branch,Result.ok.injEq,
            core.ops.control_flow.ControlFlow.Continue.injEq] using branch
          exact congrArg core.result.Result.Ok eq
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
      rw [answerEq] at call
      have eq := Result.ok_injective (index.symm.trans input)
      subst target
      have copied := pda_copy_endpoint5 clone execute boundary u s v w visible before r a [] calls
        payer checkpoint system size pool seeds copy call
      unfold pair_forest.checkpoint_zeroed_data_len_v1 at zeroed
      trace_steps zeroed
      all_goals
        have he := Result.ok_injective zeroed
        cases he
        rw [copied]
        simp only [alloc.vec.Vec.len,alloc.vec.Vec.deref,Usize.ofNatCore_val_eq,Slice.from_val]

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @checkpoint_length5
#print axioms checkpoint_length5
end AspisRefine.State.RawCheckpoint5
end
```
