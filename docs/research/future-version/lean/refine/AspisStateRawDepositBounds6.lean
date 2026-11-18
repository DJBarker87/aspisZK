import AspisStateRawDeposit6
import AspisStateRawWriteStage5
noncomputable section
namespace AspisRefine.State.RawDeposit6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
theorem deposit_stage_lengths6 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (boundary : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (before : PhysicalAccountState) (initial out : List (Entry R))
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1)
    (laneLength : ∀ la ll,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) →
      ll.val = (fold u s v w before initial la.key).copied_data.deref.val.length)
    (pageLength : ∀ a n index la pw pe,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la →
      pair_forest.deposit_page_write_v1 mode writable la.key inputs = .ok (index,pw,pe) →
      Slice.index_usize accounts index = .ok a →
      pair_forest.created_or_account_data_len_v1 created a = .ok (.Ok n) →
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
        pl.val = (fold u s v w before initial pa.key).copied_data.deref.val.length ∧
        Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la := by
      refine ⟨_,_,_,_,_,_,h,by assumption,by assumption,by assumption,by assumption,by assumption,?_,by assumption⟩
      exact pageLength _ _ _ _ _ _ (by assumption) (by assumption) (by assumption) (by assumption)
    obtain ⟨la,le,a,pw,ll,pl,rootCall9,read,pageRead,fit,pageFit,laneOk,plen,hla⟩ := sourceFacts
    have len := laneLength la ll hla read
    have laneCheck := checked_singleton9 (R := R) w _ la 0#usize le _ ll len fit laneOk
    have fields := AspisRefine.State.MarkerSize32.write_fields w boundary la 0#usize le
      (Array.to_slice inputs.next_lane_image) _ laneCheck.2.1 laneCheck.2.2.1 laneCheck.2.2.2.1 laneOk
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
#check @deposit_stage_lengths6
#print axioms deposit_stage_lengths6
end AspisRefine.State.RawDeposit6
end
