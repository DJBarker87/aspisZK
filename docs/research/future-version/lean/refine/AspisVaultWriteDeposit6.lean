import AspisVaultWriteLoads6
import AspisVaultWriteLogRanges6
import AspisStateHandlerLogs5

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

theorem deposit_page_write_index (mode : pair_forest.PairForestDepositPageModeV1)
    (writable : Usize) (key : solana_pubkey.Pubkey) (inputs : pair_forest.DepositInputsV1)
    (index : Usize) (write : pair_forest.RootPageWriteV1) (error : error.PoolV1ProgramError)
    (h : pair_forest.deposit_page_write_v1 mode writable key inputs = .ok (index,write,error)) :
    index = writable := by
  cases mode <;> unfold pair_forest.deposit_page_write_v1 at h
  all_goals
    trace_steps h
    have hi := congrArg Prod.fst (Result.ok_injective h)
    exact hi.symm

open Lean Meta Elab Tactic in
elab "name_deposit_stage6" wiName:ident crName:ident moName:ident inpName:ident iniName:ident finName:ident : tactic => withMainContext do
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    unless lhs.isAppOf ``depositWrites do continue
    let args := lhs.getAppArgs
    let wi ← Term.exprToSyntax args[2]!
    let cr ← Term.exprToSyntax args[3]!
    let mo ← Term.exprToSyntax args[4]!
    let inp ← Term.exprToSyntax args[5]!
    let ini ← Term.exprToSyntax args[6]!
    let ret := ty.getAppArgs[2]!.getAppArgs.back!
    let answer ← whnf (← mkAppM ``Prod.fst #[ret])
    unless answer.isAppOf ``core.result.Result.Ok do continue
    let fin ← Term.exprToSyntax (← mkAppM ``Prod.snd #[ret])
    evalTactic (← `(tactic|
      (let $wiName := $wi
       let $crName := $cr
       let $moName := $mo
       let $inpName := $inp
       let $iniName := $ini
       let $finName := $fin)))
    return
  throwError "no actual deposit WRITE stage"

/-- Every WRITE in the COMPUTED successful AS8D log targets its admitted
lane or selected page and carries the checked range and source length read. -/
theorem deposit_source_facts {R : Type}
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (program system : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (h : depositTrace inst program accounts data rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (la pa : solana_account_info.AccountInfo) (pi ll pl : Usize) (created : Option Usize),
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la ∧
      Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 2 ∨ pi.val = 3) ∧
      la.owner = program ∧ (pa.owner = program ∨ pa.owner = system) ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
        (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes)) ∧
          answer = .Ok () ∧ account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  unfold depositTrace at h
  repeat' (trace_steps h; casesm _ × _)
  all_goals trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    name_deposit_stage6 writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites
    obtain ⟨la,pi,pw,pe,pa,ll,pl,hla,hpage,hpa,hll,hpl,facts⟩ :=
      deposit_log_ranges accounts writtenIndex createdLength selectedMode loadedInputs initialWrites finalWrites (by assumption)
    obtain ⟨laneInput,laneIndex,laneOwner⟩ := deposit_loaded_lane_owner eqRow program accounts data loadedInputs (by assumption)
    have laneEq := Result.ok_injective (laneIndex.symm.trans hla)
    have laneOwned : la.owner = program := by rw [← laneEq]; exact laneOwner
    obtain ⟨pageInput,pageIndex,pageOwner⟩ := deposit_page_input_owner eqRow program system accounts
      _ _ loadedInputs.lane loadedInputs.append.root_sequence _ selectedMode _ _ systemId (by assumption) (by assumption)
    unfold prepare_deposit_writable_page_v1Trace settle_deposit_transfer_v1Trace at *
    obtain ⟨pre,prepareSource,preEq⟩ := collect_inv _ Entry.pool [] _ _ _ (by assumption)
    obtain ⟨post,settleSource,postEq⟩ := collect_inv _ Entry.pool _ initialWrites _ _ (by assumption)
    have preparedIndex := prepared_deposit_page_index (logged inst) program accounts _ _ selectedMode _ _ rent
      _ _ writtenIndex createdLength _ prepareSource
    have selected : pi = selected_deposit_page selectedMode :=
      (deposit_page_write_index selectedMode writtenIndex la.key loadedInputs pi pw pe hpage).trans preparedIndex
    have pageIndex' : Slice.index_usize accounts pi = .ok pageInput := by rw [selected]; exact pageIndex
    have pageEq : pageInput = pa := Result.ok_injective (pageIndex'.symm.trans hpa)
    have pageOwned : pa.owner = program ∨ pa.owner = system := by rw [← pageEq]; exact pageOwner
    have logPrefixEq : initialWrites = (pre ++ post).map Entry.pool := by
      rw [postEq,preEq]
      simp only [List.nil_append,List.map_append]
    refine ⟨la,pa,pi,ll,pl,createdLength,hla,hpa,?_,laneOwned,pageOwned,hll,hpl,?_⟩
    · rw [selected]
      cases selectedMode <;> simp [selected_deposit_page,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
    · intro a start stop bytes answer member
      rcases facts a start stop bytes answer member with old | good
      · rw [logPrefixEq] at old
        obtain ⟨call,_,bad⟩ := List.mem_map.mp old
        cases bad
      · exact good

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_page_write_index
#check @deposit_source_facts
#print axioms deposit_page_write_index
#print axioms deposit_source_facts
end AspisRefine.Pool.VaultConfig.Write6
end
