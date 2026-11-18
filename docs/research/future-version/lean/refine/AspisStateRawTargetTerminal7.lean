import AspisStateRawTargetStages7
import AspisStateRawTargetMarker7

noncomputable section
namespace AspisRefine.State.RawTargets7
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open Logged28 Combined30 Faithful31 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
open aspis_statement.pool_v1.pair_forest_accounts

/-- Includes the final WRITE to the selected fresh marker. Admission excludes
that account from the old-marker set; the required new WRITE is retained. -/
theorem terminal_targets7 {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (owners : Fold8.EntryOwner8 accounts before)
    (inst : processor.PoolCpiRuntimeV1 R) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : run inst pool accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out → Safe7 pool before a := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,marker,plan,created,r1,verified,host1,master,image,l1,l2,l3,hload,hp,hv,hs,hw⟩ :=
      terminal_source_stages inst pool accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    simp only [List.nil_append] at hl1
    have layoutSource := prepare_layout_call (logged inst) pool accounts inputs rent (r,[]) (r1,pre)
      layout marker plan created hprep
    obtain ⟨markerInput,markerPosition,markerSafe,markerSeeded⟩ :=
      prepare_marker_safe_seeded7 eqRow before borrow (logged inst) pool accounts owners inputs rent
        (r,[]) (r1,pre) layout marker plan created hprep
    obtain ⟨pageInput,pagePosition,pageSafe⟩ := terminal_page_safe7 before borrow pool accounts inputs.lane
      inputs.withdrawal inputs.hints layout layoutSource
    obtain ⟨laneInput,lanePosition,laneSafe⟩ := terminal_lane_safe7 before borrow pool accounts layout inputs.lane
      verified image created l3 _ hw
    obtain ⟨la,pi,pw,pe,pa,ma,ll,pl,ml,hla,hpage,hpa,hma,hll,hpl,hml,facts⟩ :=
      terminal_log_ranges accounts layout inputs.lane verified image created l3 _ hw
    have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
    have laneSafe' : Safe7 pool before la := by rw [← laneEq]; exact laneSafe
    have selected := terminal_page_selected_index layout la.key inputs.lane.tree.root
      verified.authenticated.value.verified_afterstate pi pw pe hpage
    have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
    have pageEq := Result.ok_injective (pagePosition'.symm.trans hpa)
    have pageSafe' : Safe7 pool before pa := by rw [← pageEq]; exact pageSafe
    have markerEq := Result.ok_injective (markerPosition.symm.trans hma)
    have markerSafe' : Safe7 pool before ma := by rw [← markerEq]; exact markerSafe
    obtain ⟨ix,infos,p,d,hi,hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    intro a start stop bytes answer member
    rcases facts a start stop bytes answer member with old | good
    · rw [hl3,hl2,hl1] at old
      simp only [List.mem_append,List.mem_singleton] at old
      rcases old with (old | bad) | old
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
      · cases bad
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
    · rcases good.1 with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact laneSafe'
      · exact pageSafe'
      · exact markerSafe'

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_targets7
#print axioms terminal_targets7
end AspisRefine.State.RawTargets7
end
