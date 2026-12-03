import AspisStateWriteBounds9
import AspisMarkerFullFold33

/-! Status: target not yet established. Bounds on the actual terminal WRITE suffix.
EntryOwner8 and RuntimeAtomic6 remain named UNADOPTED hypotheses, unused. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31
open AspisRefine.State.MarkerSize32 AspisRefine.State.MarkerFold33
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem checked_append9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState) (xs ys : List (Entry R))
    (first : CheckedWrites9 post before xs)
    (second : CheckedWrites9 post (fold u s v post before xs) ys) :
    CheckedWrites9 post before (xs ++ ys) := by
  induction xs generalizing before with
  | nil => exact second
  | cons e rest ih =>
    cases e with
    | pool _ => exact False.elim first
    | verifier _ => exact False.elim first
    | WRITE a start stop bytes answer =>
      exact ⟨first.1,first.2.1,first.2.2.1,first.2.2.2.1,first.2.2.2.2.1,
        ih (post a start stop bytes before) first.2.2.2.2.2 second⟩

theorem emitted_write_log9 {R : Type}
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (initial out : List (Entry R))
    (computed : emit (account_write.write_account_data_v1 a start stop bytes)
      (Entry.WRITE a start stop bytes) initial = .ok (.Ok (),out)) :
    out = initial ++ [.WRITE a start stop bytes (.Ok ())] := by
  unfold emit at computed
  obtain ⟨result,hr,computed⟩ := bind_ok_inv _ _ _ computed
  have he := Result.ok_injective computed
  cases he
  rfl

open Lean Meta Elab Tactic in
elab "name_root_occurrence9" : tactic => withMainContext do
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``Eq 3 then
        let lhs := ty.getAppArgs[1]!
        let rhs := ty.getAppArgs[2]!
        if lhs.isAppOf ``AspisRefine.Pool.Combined30.rootWrites && rhs.isAppOf ``Aeneas.Std.Result.ok then
          let prior := lhs.getAppArgs.back!
          let after ← mkAppM ``Prod.snd #[rhs.getAppArgs.back!]
          let p ← Term.exprToSyntax prior
          let a ← Term.exprToSyntax after
          let proof ← Term.exprToSyntax (mkFVar d.fvarId)
          let ln := mkIdent `lanePrior9
          let pn := mkIdent `pageOut9
          let hn := mkIdent `rootCall9
          evalTactic (← `(tactic| let $ln := $p))
          evalTactic (← `(tactic| let $pn := $a))
          evalTactic (← `(tactic| have $hn := $proof))
          return
  throwError "missing computed root-page occurrence"

/-- Boundary obligations for every actual WRITE occurrence in a complete log. -/
def AllWriteBounds9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState) (log : List (Entry R)) : Prop :=
  ∀ prior tail a start stop bytes answer,
    log = prior ++ .WRITE a start stop bytes answer :: tail →
    answer = .Ok () ∧ start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧
    stop.val ≤ (fold u s v post before prior a.key).copied_data.deref.val.length ∧
    account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())

theorem checked_suffix_bounds9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState)
    (initial suffix : List (Entry R))
    (noWrite : initial.all (fun e => !e.isWrite) = true)
    (checked : CheckedWrites9 post (fold u s v post before initial) suffix) :
    AllWriteBounds9 u s v post before (initial ++ suffix) := by
  induction initial generalizing before with
  | nil =>
    intro prior tail a start stop bytes answer eq
    simp only [List.nil_append] at eq
    rw [eq] at checked
    exact checked_write_predecessor9 u s v post before prior tail a start stop bytes answer checked
  | cons e rest ih =>
    have shape : (!e.isWrite) = true ∧ rest.all (fun e => !e.isWrite) = true := by
      simpa only [List.all_cons,Bool.and_eq_true] using noWrite
    intro prior tail a start stop bytes answer eq
    cases prior with
    | nil =>
      have he := (List.cons.inj eq).1
      rw [he] at shape
      simp [Entry.isWrite] at shape
    | cons first prior =>
      have he := List.cons.inj eq
      have same := he.1
      subst first
      exact ih (effect u s v post before e) shape.2 checked prior tail a start stop bytes answer he.2

theorem terminal_computed_write_bounds9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (invoke : InvocationSemantics) (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    ∃ (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
      (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
      (created : Option Usize) (prior suffix : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      terminalWrites accounts layout inputs.lane verified image created prior = .ok (.Ok (),out) ∧
      out = prior ++ suffix ∧ prior.all (fun e => !e.isWrite) = true ∧
      CheckedWrites9 writePost (fold unsigned signed verifier writePost before prior) suffix ∧
      AllWriteBounds9 unsigned signed verifier writePost before out := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,ready,plan,feePlan,created,r1,r2,verified,host1,settlementMaster,image,l1,l2,l3,l4,hp,hv,hs,hf,hw⟩ :=
      terminal_stages solana program accounts data slot rent runtime _ _ _ (by assumption)
    unfold prepareTrace at hp
    obtain ⟨pre,hprep,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    simp only [List.nil_append] at hl1
    obtain ⟨master,is_native,ma,payer,system,planned,hm,_,hma,hpayer,hsystem,hplan,hmake⟩ :=
      prepare_terminal_creation_exact (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
        layout ready plan feePlan created hprep
    obtain ⟨is_native',_,hLayout⟩ := prepare_layout_call (logged solana) program accounts inputs rent (runtime,[]) (r1,pre)
      layout ready plan feePlan created hprep
    obtain ⟨hunique,hmarker,hpayerIndex,htoken,pageShape⟩ :=
      spend_layout_checks program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints layout hLayout
    obtain ⟨markerLength,shortcut,existing,createdOwner⟩ := marker_log_fields eqRow clone createExecute
      createBoundary unsigned signed verifier writePost createVisible before borrow runtime r1 pre
      program master ma payer system (terminalMarkerSeeds inputs) planned ready rent created hmake
    have creationFrame := marker_log_frame clone createMeta allocateMeta assignMeta transferMeta createExecute
      createBoundary signed unsigned unsignedFrame signedFrame createFrame verifier writePost before
      runtime r1 pre program master ma payer system (terminalMarkerSeeds inputs) planned ready rent created hmake
    have hver := verifier_fold metas invoke verifierBoundary unsigned signed verifier writePost verifierFrame
      before program accounts inputs layout slot () host1 verified l1 l2 hv
    unfold settleTrace at hs
    obtain ⟨post,hsettle,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    have settleFrame := settlement_prefix_frame eqRow metas execute boundary unsigned signed verifier writePost frame
      (fold unsigned signed verifier writePost before l2) r1 _ program accounts inputs master settlementMaster
      layout.token_start is_native rent plan hunique hplan post hsettle
    have stable3 (i : Usize) (a : solana_account_info.AccountInfo)
        (hi : i.val < layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
        fold unsigned signed verifier writePost before l3 a.key =
          fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key := by
      rw [hl3,fold_append]
      exact (settleFrame i a hi ha).trans (congrFun (hver.trans (congrArg
        (fold unsigned signed verifier writePost before) hl1)) a.key)
    have hs12 : layout.token_start.val ≤ 12 := by omega
    obtain ⟨post2,hl4,feeFrame⟩ : ∃ post2 : List (CallRecord processor.SolanaPoolCpiRuntimeV1),
        l4 = l3 ++ post2.map Entry.pool ∧
        ∀ (i : Usize) (a : solana_account_info.AccountInfo), i.val < layout.token_start.val →
          Slice.index_usize accounts i = .ok a →
          fold unsigned signed verifier writePost (fold unsigned signed verifier writePost before l3)
            (post2.map Entry.pool) a.key = fold unsigned signed verifier writePost before l3 a.key := by
      cases hfp : feePlan with
      | none =>
        rw [hfp] at hf
        exact ⟨[],by simp [hf.2],fun _ _ _ _ => rfl⟩
      | some ftp =>
        cases ftp with
        | Native nfp =>
          rw [hfp] at hf
          unfold feeTrace at hf
          obtain ⟨post2,hfs,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          have he := fee_settlement_native_log solana _ _ [] post2 accounts settlementMaster
            layout.token_start inputs.withdrawal nfp hfs
          have hp2 : post2 = [] := congrArg Prod.snd he
          subst hp2
          exact ⟨[], h4, fun _ _ _ _ => rfl⟩
        | Spl fp =>
          rw [hfp] at hf hprep
          have hn : inputs.has_fee = true := by
            by_contra hne
            have hz : inputs.has_fee = false := by simpa using hne
            have := AspisRefine.Pool.FeeV2.zero_fee_preparation (logged solana) program accounts inputs rent
              (runtime,[]) (r1,pre) layout ready plan (some (.Spl fp)) created hz hprep
            cases this
          obtain ⟨master',raw,hm',hraw,hins,hvault,hdest⟩ :=
            AspisRefine.State.MarkerFold33.FeeV3.prepared_fee_plan_source eqRow (logged solana) program
              accounts inputs rent (runtime,[]) (r1,pre) layout ready plan fp created hn hprep
          unfold feeTrace at hf
          obtain ⟨post2,hfs,h4⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
          exact ⟨post2,h4,AspisRefine.State.MarkerFold33.FeeV3.fee_settlement_prefix_frame eqRow metas clone
            execute boundary unsigned signed verifier writePost frame
            (fold unsigned signed verifier writePost before l3) r2 _ program accounts inputs master'
            settlementMaster layout.token_start inputs.withdrawal rent fp raw hunique hs12 hraw hins hvault hdest
            post2 hfs⟩
    have stable (i : Usize) (a : solana_account_info.AccountInfo)
        (hi : i.val < layout.token_start.val) (ha : Slice.index_usize accounts i = .ok a) :
        fold unsigned signed verifier writePost before l4 a.key =
          fold unsigned signed verifier writePost before (pre.map Entry.pool) a.key := by
      rw [hl4,fold_append,feeFrame i a hi ha]
      exact stable3 i a hi ha
    have markerStable := stable layout.marker_index ma (by omega) hma
    have size3 : (fold unsigned signed verifier writePost before l4 ma.key).copied_data.deref.val.length = 208 := by
      rw [markerStable]
      exact markerLength
    obtain ⟨la,pa,ma',pi,pw,pe,le,ll,pl,ml,hla,hpa,hma',hpage,hle,hll,hpl,hml,fl,fp,fm,wl,wp,wm,hfold,writePrefix,writeLog,prefixFold⟩ :=
      terminalWrites_fold unsigned signed verifier writePost before accounts layout inputs.lane verified image
        created l4 _ hw
    have em := Result.ok_injective (hma'.symm.trans hma)
    subst ma'
    obtain ⟨hpi,hpiMarker⟩ := terminal_page_index_source program accounts inputs.lane inputs.withdrawal inputs.has_fee is_native' inputs.hints
      layout hLayout la.key verified.authenticated.value.verified_afterstate pi pw pe hpage
    have unique (i j : Usize) (a b : solana_account_info.AccountInfo)
        (ha : Slice.index_usize accounts i = .ok a) (hb : Slice.index_usize accounts j = .ok b)
        (hne : i.val ≠ j.val) : a.key ≠ b.key :=
      unique_accounts_disjoint eqRow accounts hunique i j a b
        (fun he => hne (congrArg UScalar.val he)) ha hb
    have stableLa : fold unsigned signed verifier writePost before l4 la.key = before la.key :=
      (stable 2#usize la (by simp; omega) hla).trans (creationFrame la.key
        (unique 2#usize layout.payer_index la payer hla hpayer (by simp; omega))
        (unique 2#usize layout.marker_index la ma hla hma (by simp; omega)))
    have stablePa : fold unsigned signed verifier writePost before l4 pa.key = before pa.key :=
      (stable pi pa (by omega) hpa).trans (creationFrame pa.key
        (unique pi layout.payer_index pa payer hpa hpayer (by omega))
        (unique pi layout.marker_index pa ma hpa hma (by omega)))
    have lenL : ll.val = (fold unsigned signed verifier writePost before l4 la.key).copied_data.deref.val.length := by
      rw [stableLa]
      exact account_data_length before borrow la ll hll
    have lenP : pl.val = (fold unsigned signed verifier writePost before l4 pa.key).copied_data.deref.val.length := by
      rw [stablePa]
      exact account_data_length before borrow pa pl hpl
    have lenM : ml.val = (fold unsigned signed verifier writePost before l4 ma.key).copied_data.deref.val.length := by
      cases hc : created with
      | none =>
        rw [hc] at hml
        rw [markerStable,(existing hc).1]
        exact account_data_length before borrow ma ml hml
      | some n =>
        rw [hc] at hml
        have he := core.result.Result.Ok.inj (Result.ok_injective hml)
        rw [← he,size3]
        exact shortcut n hc
    obtain ⟨vi,vinfos,vprogram,vdata,vcall,verLog,vreadonly⟩ :=
      verifyTrace_readonly metas program accounts inputs layout slot () verified host1 l1 l2 hv
    have noWritePrefix : l4.all (fun e => !e.isWrite) = true := by
      rw [hl4,hl3,verLog,hl1]
      simp [List.all_append,List.all_map,Entry.isWrite]
    have stage := hw
    unfold terminalWrites at stage
    dsimp only [StateT.instMonad,Bind.bind,StateT.run,StateT.bind,StateT.pure,
      MonadLift.monadLift,liftM,MonadLiftT.monadLift,plain,Aeneas.Std.uncurry,id_eq,write,emit] at stage
    simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,
      Aeneas.Std.lift,bind_ok,hla,hpage,hpa,hma',hll,hpl,hml,hle,fl,fp,fm,wl,wm,
      Bool.true_eq_false,ite_true] at stage
    trace_steps stage
    all_goals try unfold emit at stage
    all_goals trace_steps stage
    all_goals
      have he := Result.ok_injective stage
      try casesm* _ × _
      cases he
      try casesm* Unit
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      name_root_occurrence9
      change rootWrites pa pw lanePrior9 = .ok (.Ok (),pageOut9) at rootCall9
      have laneLog := emitted_write_log9 la 0#usize le
        (Array.to_slice verified.next_lane_image) l4 lanePrior9 (by assumption)
      rw [laneLog] at rootCall9
      have laneCheck := checked_singleton9 (R := processor.SolanaPoolCpiRuntimeV1)
        writePost (fold unsigned signed verifier writePost before l4) la 0#usize le
        (Array.to_slice verified.next_lane_image) ll lenL fl wl
      have laneFields := (checked_write_physical writePost writeBoundary la 0#usize le
        (Array.to_slice verified.next_lane_image) _ ll lenL fl wl).1
      have pageLength : pl.val =
          (writePost la 0#usize le (Array.to_slice verified.next_lane_image)
            (fold unsigned signed verifier writePost before l4) pa.key).copied_data.deref.val.length :=
        lenP.trans (laneFields pa.key).symm
      obtain ⟨pageLog,pageEq,pageCheck⟩ := rootWrites_checked9 writePost writeBoundary _ pa pw pl pageLength fp _ _ rootCall9
      have pageFold := MarkerFold33.rootWrites_fold unsigned signed verifier writePost before pa pw _ _ rootCall9
      have pageFields := root_page_physical writePost writeBoundary pa pw _ pl pageLength fp wp
      have markerLength : ml.val =
          (rootPagePost writePost pa pw (writePost la 0#usize le
            (Array.to_slice verified.next_lane_image)
            (fold unsigned signed verifier writePost before l4)) ma.key).copied_data.deref.val.length :=
        lenM.trans ((pageFields.1 ma.key).trans (laneFields ma.key)).symm
      have markerCheck := checked_singleton9 (R := processor.SolanaPoolCpiRuntimeV1)
        writePost _ ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) ml markerLength fm wm
      have pageInterpretation : fold unsigned signed verifier writePost
          (writePost la 0#usize le (Array.to_slice verified.next_lane_image)
            (fold unsigned signed verifier writePost before l4)) pageLog =
          rootPagePost writePost pa pw (writePost la 0#usize le
            (Array.to_slice verified.next_lane_image)
            (fold unsigned signed verifier writePost before l4)) := by
        rw [pageEq,fold_append] at pageFold
        simpa only [fold,List.foldl_append,List.foldl_cons,List.foldl_nil,effect] using pageFold
      let writes : List (Entry processor.SolanaPoolCpiRuntimeV1) :=
        .WRITE la 0#usize le (Array.to_slice verified.next_lane_image) (.Ok ()) ::
          (pageLog ++ [.WRITE ma 0#usize
            aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
            (Array.to_slice image) (.Ok ())])
      have outputLog : pageOut9 ++ [.WRITE ma 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) (.Ok ())] = l4 ++ writes := by
        rw [pageEq]
        simp only [writes,List.append_assoc,List.cons_append,List.nil_append]
      have suffixChecked : CheckedWrites9 writePost
          (fold unsigned signed verifier writePost before l4) writes := by
        refine ⟨laneCheck.1,laneCheck.2.1,laneCheck.2.2.1,laneCheck.2.2.2.1,
          laneCheck.2.2.2.2.1,?_⟩
        apply checked_append9 unsigned signed verifier writePost _ pageLog _ pageCheck
        rw [pageInterpretation]
        exact markerCheck
      refine ⟨inputs,layout,verified,image,created,l4,writes,hw,outputLog,noWritePrefix,suffixChecked,?_⟩
      rw [outputLog]
      exact checked_suffix_bounds9 unsigned signed verifier writePost before l4 writes noWritePrefix suffixChecked

set_option pp.fullNames true
set_option pp.piBinderNames true
#print AllWriteBounds9
#check @terminal_computed_write_bounds9
#print axioms checked_suffix_bounds9
#print axioms terminal_computed_write_bounds9
end AspisRefine.State.Fold9
end
