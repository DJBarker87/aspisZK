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
