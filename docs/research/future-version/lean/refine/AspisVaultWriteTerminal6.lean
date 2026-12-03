import AspisCombinedLog30
import AspisVaultWriteLoads6
import AspisVaultWriteLogRanges6
import AspisStateMarkerAdmission
import AspisPoolHandlerSourceChecks
import AspisPoolWriteKeyDisjoint

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30

/-- Source phase equations, including the loader omitted from the earlier
terminal_stages projection. All endpoints belong to this computed log. -/
theorem terminal_source_stages {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (),s,hostOut),out)) :
    ∃ inputs layout marker plan feePlan created r1 r2 verified host1 master image l1 l2 l3 l4,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      prepareTrace inst program accounts inputs rent r [] = .ok ((.Ok (layout,marker,plan,feePlan,created),r1),l1) ∧
      verifyTrace program accounts inputs layout slot () l1 = .ok ((.Ok verified,host1),l2) ∧
      settleTrace inst r1 accounts master layout.token_start plan l2 = .ok ((.Ok (),r2),l3) ∧
      (match feePlan with
       | none => r2 = s ∧ l4 = l3
       | some p => feeTrace inst r2 accounts master layout.token_start inputs.withdrawal p l3 =
           .ok ((.Ok (),s),l4)) ∧
      terminalWrites accounts layout inputs.lane verified image created l4 = .ok (.Ok (),out) := by
  unfold terminalTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,?_,by assumption⟩
    first
    | exact ⟨rfl,rfl⟩
    | assumption
    | (cases ‹core.result.Result Unit solana_program_error.ProgramError› with
       | Ok u => assumption
       | Err e =>
         dsimp only at *
         simp only [Result.ok.injEq, reduceCtorEq] at *)

/-- Every WRITE in the COMPUTED successful ASQ8 log: lane, current/next
page, and marker. The verifier record and both Pool-call portions contain
no WRITE constructors. Both AppendOne writes are included. -/
theorem terminal_source_facts {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8) (slot : U64)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (la pa ma : solana_account_info.AccountInfo) (pi markerIndex ll pl ml : Usize) (created : Option Usize),
      Slice.index_usize accounts 2#usize = .ok la ∧
      Slice.index_usize accounts pi = .ok pa ∧
      Slice.index_usize accounts markerIndex = .ok ma ∧
      (pi.val = 3 ∨ pi.val = 4) ∧ (markerIndex.val = 4 ∨ markerIndex.val = 5) ∧
      la.owner = program ∧ pa.owner = program ∧ (ma.owner = program ∨ ma.owner = system) ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
      pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
        (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes) ∨
          (a = ma ∧ Checked ml start stop bytes)) ∧ answer = .Ok () ∧
          account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,marker,plan,feePlan,created,r1,r2,verified,host1,master,image,l1,l2,l3,l4,hload,hp,hv,hs,hf,hw⟩ :=
      terminal_source_stages inst program accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    simp only [List.nil_append] at hl1
    obtain ⟨is_native, _, layoutSource⟩ := prepare_layout_call (logged inst) program accounts inputs rent (r,[]) (r1,pre)
      layout marker plan feePlan created hprep
    obtain ⟨markerInput,markerPrep,markerPosition,markerClassified⟩ :=
      AspisRefine.State.prepare_has_classifier (logged inst) program accounts inputs rent (r,[]) (r1,pre)
        layout marker plan feePlan created hprep
    have markerOwner := marker_input_owner eqRow program system markerInput markerPrep systemId markerClassified
    obtain ⟨pageInput,pagePosition,pageOwner⟩ := terminal_page_input_owner eqRow program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints layout layoutSource
    obtain ⟨laneInput,lanePosition,laneOwner⟩ := terminal_loaded_lane_owner eqRow program accounts data inputs hload
    obtain ⟨la,pi,pw,pe,pa,ma,ll,pl,ml,hla,hpage,hpa,hma,hll,hpl,hml,facts⟩ :=
      terminal_log_ranges accounts layout inputs.lane verified image created l4 _ hw
    have laneEq := Result.ok_injective (lanePosition.symm.trans hla)
    have laneOwned : la.owner = program := by rw [← laneEq]; exact laneOwner
    have selected := terminal_page_selected_index layout la.key inputs.lane.tree.root
      verified.authenticated.value.verified_afterstate pi pw pe hpage
    have pagePosition' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pagePosition
    have pageEq := Result.ok_injective (pagePosition'.symm.trans hpa)
    have pageOwned : pa.owner = program := by rw [← pageEq]; exact pageOwner
    have markerEq := Result.ok_injective (markerPosition.symm.trans hma)
    have markerOwned : ma.owner = program ∨ ma.owner = system := by rw [← markerEq]; exact markerOwner
    have pageIndices := terminal_page_index_source program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints layout
      layoutSource la.key verified.authenticated.value.verified_afterstate pi pw pe hpage
    have layoutChecks := spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints layout layoutSource
    obtain ⟨ix,infos,p,d,hi,hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    obtain ⟨post2,hl4⟩ : ∃ post2 : List (CallRecord R), l4 = l3 ++ post2.map Entry.pool := by
      cases feePlan with
      | none => exact ⟨[],by simp [hf.2]⟩
      | some fp =>
        unfold feeTrace at hf
        obtain ⟨post2,_,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
        exact ⟨post2,h4⟩
    refine ⟨la,pa,ma,pi,layout.marker_index,ll,pl,ml,created,hla,hpa,hma,pageIndices.1,
      layoutChecks.2.1,laneOwned,pageOwned,markerOwned,hll,hpl,hml,?_⟩
    intro a start stop bytes answer member
    rcases facts a start stop bytes answer member with old | good
    · rw [hl4,hl3,hl2,hl1] at old
      simp only [List.mem_append,List.mem_singleton] at old
      rcases old with ((old | bad) | old) | old
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
      · cases bad
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
      · obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
    · exact good

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @terminal_source_stages
#check @terminal_source_facts
#print axioms terminal_source_stages
#print axioms terminal_source_facts
end AspisRefine.Pool.VaultConfig.Write6
end
