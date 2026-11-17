import AspisMarkerCpiFold33
import AspisPoolTerminalWritePhysical

noncomputable section
namespace AspisRefine.State.MarkerFold33
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.MarkerSize32

/-- Erasure of actual successful WRITE records into their ordered physical
interpretation. The initial priorLog is retained, rather than reset. -/
theorem rootWrites_fold {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (before : PhysicalAccountState)
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    fold u s v w before out = rootPagePost w page pw (fold u s v w before initial) := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals simp only [root_prefix_sizes.1,root_prefix_sizes.2] at h
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect,rootPagePost]
    simp_all only []

theorem rootWrites_source {R : Type} (page : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    pair_forest.write_root_page_v1 page pw = .ok (.Ok ()) := by
  have sim := rootWrites_simulation page pw initial
  unfold Projects at sim
  rw [h] at sim
  simpa only [bind_ok] using sim.symm

open Lean Meta Elab Tactic in
elab "select_write_witnesses" : tactic => withMainContext do
  let mut la := none
  let mut ma := none
  let mut pa := none
  let mut pi := none
  let mut pw := none
  let mut pe := none
  let mut le := none
  let mut ml := none
  let mut reads : Array (Expr × Expr) := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let ty ← instantiateMVars decl.type
      if ty.isAppOfArity ``Eq 3 then
        let lhs := ty.getAppArgs[1]!
        let rhs := ty.getAppArgs[2]!
        if rhs.isAppOf ``Aeneas.Std.Result.ok then
          let val := rhs.getAppArgs.back!
          match lhs.getAppFn.constName? with
          | some ``AspisX2.pair_forest.terminal_page_write_v1 =>
            pi := some (← mkAppM ``Prod.fst #[val])
            let tail ← mkAppM ``Prod.snd #[val]
            pw := some (← mkAppM ``Prod.fst #[tail])
            pe := some (← mkAppM ``Prod.snd #[tail])
            la := some lhs.getAppArgs[1]!
          | some ``AspisX2.pair_forest.account_data_len_v1 =>
            reads := reads.push (lhs.getAppArgs.back!,val.getAppArgs.back!)
          | some ``AspisX2.pair_forest.created_or_account_data_len_v1 =>
            ma := some lhs.getAppArgs.back!
            ml := some val.getAppArgs.back!
          | some ``AspisX2.aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES =>
            le := some val
          | _ => pure ()
        if lhs.isAppOf ``AspisRefine.Pool.Combined30.rootWrites then
          pa := some lhs.getAppArgs[1]!
  let some page := pa | throwError "missing page"
  let some marker := ma | throwError "missing marker"
  let some index := pi | throwError "missing page index"
  let some plan := pw | throwError "missing page plan"
  let some err := pe | throwError "missing page error"
  let some laneEnd := le | throwError "missing lane end"
  let some markerLen := ml | throwError "missing marker len"
  let mut lane := none
  let mut laneLen := none
  let mut pageLen := none
  for (account,len) in reads do
    if ← isDefEq account page then pageLen := some len
    else
      lane := some account
      laneLen := some len
  let some laneAccount := lane | throwError "missing lane account"
  let some ll := laneLen | throwError "missing lane len"
  let some pl := pageLen | throwError "missing page len"
  let vals := [laneAccount,page,marker,index,plan,err,laneEnd,ll,pl,markerLen]
  let mut syn : List (TSyntax `term) := []
  for e in vals do
    let stx ← Term.exprToSyntax e
    syn := syn ++ [stx]
  evalTactic (← `(tactic| refine ⟨$(syn[0]!),$(syn[1]!),$(syn[2]!),$(syn[3]!),$(syn[4]!),$(syn[5]!),$(syn[6]!),$(syn[7]!),$(syn[8]!),$(syn[9]!),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩))

/-- Includes the lane WRITE, both possible page WRITEs, and final marker
WRITE, with the exact supplied primitive interpretation at every entry. -/
theorem terminalWrites_fold {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (before : PhysicalAccountState)
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ la pa ma pi pw pe le ll pl ml,
      Slice.index_usize accounts 2#usize = .ok la ∧
      Slice.index_usize accounts pi = .ok pa ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root
        verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe) ∧
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
      pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
      pair_forest.write_range_fits_v1 ll 0#usize le
        (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 pw pl = .ok true ∧
      pair_forest.write_range_fits_v1 ml 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice image)) = .ok true ∧
      account_write.write_account_data_v1 la 0#usize le
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) ∧
      fold u s v w before out = terminalWritePost w la pa ma le verified image pw
        (fold u s v w before initial) ∧
      ∃ priorLog, out = priorLog ++ [.WRITE ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
        fold u s v w before priorLog = rootPagePost w pa pw
          (w la 0#usize le (Array.to_slice verified.next_lane_image) (fold u s v w before initial)) := by
  unfold terminalWrites write emit at h
  simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    have page := rootWrites_fold u s v w before _ _ _ _ (by assumption)
    have sourcePage := rootWrites_source _ _ _ _ (by assumption)
    select_write_witnesses
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · constructor
      · unfold terminalWritePost
        rw [fold_append,page]
        simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect]
      · refine ⟨_,rfl,?_⟩
        rw [page]
        simp only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect]

/-- Owner preservation is needed as well as byte-length preservation. -/
theorem checked_write_fields
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_owner = (before key).copied_owner ∧
      (post account start stop bytes before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length := by
  obtain ⟨hs,hz,he⟩ := write_range_checked len start stop (Slice.len bytes) fit
  exact write_fields post row account start stop bytes before hs (by simpa using hz)
    (by simpa only [hlen] using he) success

theorem root_page_fields
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    ∀ key, (rootPagePost post account write before key).copied_owner = (before key).copied_owner ∧
      (rootPagePost post account write before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length := by
  cases write with
  | TwoRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.2,
      Aeneas.Std.lift,bind_ok] at fit
    simp only [pair_forest.write_root_page_v1,root_prefix_sizes.2,
      Aeneas.Std.lift,bind_ok] at h
    have fields := checked_write_fields post boundary account 0#usize 128#usize
      (Array.to_slice bytes) before len hlen fit h
    exact fields
  | OneRootPrefix bytes =>
    simp only [pair_forest.root_page_write_fits_v1,root_prefix_sizes.1,
      Aeneas.Std.lift,bind_ok] at fit
    simp only [pair_forest.write_root_page_v1,root_prefix_sizes.1,
      Aeneas.Std.lift,bind_ok] at h
    have fields := checked_write_fields post boundary account 0#usize 96#usize
      (Array.to_slice bytes) before len hlen fit h
    exact fields
  | AppendOne a =>
    simp only [pair_forest.root_page_write_fits_v1,Aeneas.Std.lift,bind_ok] at fit
    obtain ⟨b,hfit1,fit⟩ := bind_ok_inv _ _ _ fit
    cases b with
    | false => simp at fit
    | true =>
      simp only [ite_true] at fit
      simp only [pair_forest.write_root_page_v1,Aeneas.Std.lift,bind_ok] at h
      obtain ⟨r,hfirst,h⟩ := bind_ok_inv _ _ _ h
      cases r with
      | Err e => simp at h
      | Ok u =>
        cases u
        have first := checked_write_fields post boundary account a.root_start a.root_end
          (Array.to_slice a.root_bytes) before len hlen hfit1 hfirst
        have hlen2 : len.val =
            (post account a.root_start a.root_end (Array.to_slice a.root_bytes) before account.key).copied_data.deref.val.length :=
          hlen.trans (first account.key).2.symm
        have second := checked_write_fields post boundary account a.filled_start a.filled_end
          (Array.to_slice a.filled_bytes) _ len hlen2 fit h
        intro key
        exact ⟨(second key).1.trans (first key).1,(second key).2.trans (first key).2⟩


#print axioms rootWrites_source
#print axioms rootWrites_fold
#print axioms terminalWrites_fold
#print axioms checked_write_fields
#print axioms root_page_fields
theorem terminal_post_fields
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (la pa ma : solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (pw : pair_forest.RootPageWriteV1) (le ll pl ml : Usize)
    (hl : ll.val = (before la.key).copied_data.deref.val.length)
    (hp : pl.val = (before pa.key).copied_data.deref.val.length)
    (hm : ml.val = (before ma.key).copied_data.deref.val.length)
    (fl : pair_forest.write_range_fits_v1 ll 0#usize le
      (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true)
    (fp : pair_forest.root_page_write_fits_v1 pw pl = .ok true)
    (fm : pair_forest.write_range_fits_v1 ml 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Slice.len (Array.to_slice image)) = .ok true)
    (wl : account_write.write_account_data_v1 la 0#usize le
      (Array.to_slice verified.next_lane_image) = .ok (.Ok ()))
    (wp : pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()))
    (wm : account_write.write_account_data_v1 ma 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    (∀ key, (terminalWritePost post la pa ma le verified image pw before key).copied_owner =
      (before key).copied_owner ∧
      (terminalWritePost post la pa ma le verified image pw before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, (rootPagePost post pa pw (post la 0#usize le (Array.to_slice verified.next_lane_image) before) key).copied_owner =
      (before key).copied_owner ∧
      (rootPagePost post pa pw (post la 0#usize le (Array.to_slice verified.next_lane_image) before) key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) := by
  have first := checked_write_fields post boundary la 0#usize le
    (Array.to_slice verified.next_lane_image) before ll hl fl wl
  have second := root_page_fields post boundary pa pw
    (post la 0#usize le (Array.to_slice verified.next_lane_image) before) pl
    (hp.trans (first pa.key).2.symm) fp wp
  have third := checked_write_fields post boundary ma 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image) _ ml
    (hm.trans ((second ma.key).2.trans (first ma.key).2).symm) fm wm
  exact ⟨fun key => ⟨(third key).1.trans ((second key).1.trans (first key).1),
      (third key).2.trans ((second key).2.trans (first key).2)⟩,
    fun key => ⟨(second key).1.trans (first key).1,(second key).2.trans (first key).2⟩⟩

#print axioms terminal_post_fields
end AspisRefine.State.MarkerFold33
end
