import AspisVaultWriteIndex6
import AspisPoolRootWritePhysical

set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.Pool.VaultConfig.Write6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool Logged28 Combined30
open AspisRefine.State.Log5

/-- A source-level range witness. The supplying source length is retained;
this does not assert its equality to an arbitrary physical state. -/
def Checked (len start stop : Usize) (bytes : Slice U8) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val

/-- All page WRITE occurrences, including BOTH AppendOne writes. -/
theorem page_log_ranges {R : Type}
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (len : Usize) (initial out : List (Entry R))
    (fit : pair_forest.root_page_write_fits_v1 pw len = .ok true)
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
      .WRITE a start stop bytes answer ∈ initial ∨
        (a = page ∧ Checked len start stop bytes ∧ answer = .Ok () ∧
          account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  cases pw <;> unfold rootWrites write emit at h
  all_goals unfold pair_forest.root_page_write_fits_v1 at fit
  all_goals simp only [Aeneas.Std.lift, bind_ok, root_prefix_sizes.1, root_prefix_sizes.2] at h fit
  all_goals trace_steps h
  all_goals trace_steps fit
  all_goals
    try casesm* Unit
    have he := Result.ok_injective h
    cases he
    simp only [List.append_assoc] at *
    intro a start stop bytes answer member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with old | added
    · exact Or.inl old
    · right
      first
      | (cases added; exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)
      | (rcases added with added | added <;> cases added <;>
          exact ⟨rfl,range_facts _ _ _ _ (by assumption),rfl,by assumption⟩)

/-- AS8D: lane and page, with the exact computed page selector, source
length reads, and every emitted WRITE (not only the final page write). -/
theorem deposit_log_ranges {R : Type}
    (accounts : Slice solana_account_info.AccountInfo) (writable : Usize)
    (created : Option Usize) (mode : pair_forest.PairForestDepositPageModeV1)
    (inputs : pair_forest.DepositInputsV1) (initial out : List (Entry R))
    (h : depositWrites accounts writable created mode inputs initial = .ok (.Ok (),out)) :
    ∃ la pi pw pe pa ll pl,
      Slice.index_usize accounts pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok la ∧
      pair_forest.deposit_page_write_v1 mode writable la.key inputs = .ok (pi,pw,pe) ∧
      Slice.index_usize accounts pi = .ok pa ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.created_or_account_data_len_v1 created pa = .ok (.Ok pl) ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
        .WRITE a start stop bytes answer ∈ initial ∨
          (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes)) ∧
            answer = .Ok () ∧
            account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  unfold depositWrites write emit at h
  trace_steps h
  all_goals
    try casesm* _ × _
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,?_⟩
    intro a start stop bytes answer member
    have pageFacts := page_log_ranges (R := R) _ _ _ _ _ (by assumption) (by assumption)
      a start stop bytes answer member
    rcases pageFacts with old | page
    · simp only [List.mem_append,List.mem_singleton] at old
      rcases old with old | lane
      · exact Or.inl old
      · cases lane
        exact Or.inr ⟨Or.inl ⟨rfl,range_facts _ _ _ _ (by assumption)⟩,rfl,by assumption⟩
    · exact Or.inr ⟨Or.inr ⟨page.1,page.2.1⟩,page.2.2⟩

/-- ASQ8: lane, page (one or two WRITEs), marker. The lengths and input
positions are source facts and no physical state is quantified here. -/
theorem terminal_log_ranges {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ la pi pw pe pa ma ll pl ml,
      Slice.index_usize accounts 2#usize = .ok la ∧
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root
        verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe) ∧
      Slice.index_usize accounts pi = .ok pa ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
      pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ out →
        .WRITE a start stop bytes answer ∈ initial ∨
          (((a = la ∧ Checked ll start stop bytes) ∨ (a = pa ∧ Checked pl start stop bytes) ∨
            (a = ma ∧ Checked ml start stop bytes)) ∧ answer = .Ok () ∧
            account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ())) := by
  unfold terminalWrites write emit at h
  simp only [bind_ok, pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value] at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    try casesm* Unit
    simp only [Aeneas.Std.lift,Result.ok.injEq] at *
    subst_vars
    refine ⟨_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,?_⟩
    intro a start stop bytes answer member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with prior | marker
    · have pageFacts := page_log_ranges (R := R) _ _ _ _ _ (by assumption) (by assumption)
        a start stop bytes answer prior
      rcases pageFacts with old | page
      · simp only [List.mem_append,List.mem_singleton] at old
        rcases old with old | lane
        · exact Or.inl old
        · cases lane
          exact Or.inr ⟨Or.inl ⟨rfl,range_facts _ _ _ _ (by assumption)⟩,rfl,by assumption⟩
      · exact Or.inr ⟨Or.inr (Or.inl ⟨page.1,page.2.1⟩),page.2.2⟩
    · cases marker
      exact Or.inr ⟨Or.inr (Or.inr ⟨rfl,range_facts _ _ _ _ (by assumption)⟩),rfl,by assumption⟩

open Lean Meta Elab Tactic in
elab "dedup_write_source6" : tactic => withMainContext do
  let mut seen : Array (Expr × Expr × Expr) := #[]
  for decl in ← getLCtx do
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    let rhs := ty.getAppArgs[2]!
    unless rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let val := rhs.getAppArgs.back!
    for (oldLhs,oldVal,oldProof) in seen do
      unless oldLhs.getAppFn == lhs.getAppFn do continue
      unless lhs.isAppOf ``Aeneas.Std.Slice.index_usize ||
          lhs.isAppOf ``aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES do continue
      unless ← withReducible (isDefEq oldLhs lhs) do continue
      if ← isDefEq oldVal val then continue
      let oldSyn ← Term.exprToSyntax oldProof
      let newSyn ← Term.exprToSyntax (mkFVar decl.fvarId)
      evalTactic (← `(tactic|
        have duplicate := Result.ok_injective (($oldSyn).symm.trans $newSyn)
        cases duplicate))
      return
    seen := seen.push (lhs,val,mkFVar decl.fvarId)
  throwError "no distinct repeated source result"

open Lean Meta Elab Tactic in
elab "clear_write_tails6" : tactic => withMainContext do
  let mut goal ← getMainGoal
  for decl in (← getLCtx).decls.toList.reverse do
    let some decl := decl | continue
    let ty := (← instantiateMVars decl.type).consumeMData
    unless ty.isAppOfArity ``Eq 3 do continue
    let lhs := ty.getAppArgs[1]!.consumeMData
    if lhs.isAppOf ``Aeneas.Std.Slice.index_usize ||
        lhs.isAppOf ``account_write.write_account_data_v1 ||
        lhs.isAppOf ``pair_forest.initialize_data_len_v1 ||
        lhs.isAppOf ``pair_forest.write_range_fits_v1 ||
        lhs.isAppOf ``aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES then continue
    goal ← goal.tryClear decl.fvarId
  replaceMainGoal [goal]

/-- AS8I: all nine actual WRITEs. Slot 0 is master; slots 1--8 are
lanes. The created-copy length route is retained in initialize_data_len_v1. -/
theorem initialize_log_ranges {R : Type}
    (accounts : Slice solana_account_info.AccountInfo)
    (created : pair_forest.InitializeCreatedV1) (master : Array U8 384#usize)
    (lanes : Slice (Array U8 768#usize)) (initial out : List (Entry R))
    (h : initializeWrites accounts created master lanes initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧
      ∀ a start stop bytes answer, .WRITE a start stop bytes answer ∈ writes →
        ∃ slot index len,
          slot.val < 9 ∧
          pair_forest.initialize_created_account_index_v1 slot = .ok index ∧
          Slice.index_usize accounts index = .ok a ∧
          pair_forest.initialize_data_len_v1 accounts created slot = .ok (.Ok len) ∧
          Checked len start stop bytes ∧ answer = .Ok () ∧
          account_write.write_account_data_v1 a start stop bytes = .ok (.Ok ()) := by
  unfold initializeWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    try casesm* Unit
    have fit : pair_forest.initialize_writes_fit_v1 accounts created master lanes = .ok (.Ok true) := by assumption
    unfold pair_forest.initialize_writes_fit_v1 at fit
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift, bind_ok] at fit
    trace_steps fit
    all_goals
      simp only [Aeneas.Std.lift,Result.ok.injEq] at *
      subst_vars
      clear_write_tails6
      simp only [pair_forest.FOREST_MASTER_ACCOUNT_INDEX,initialize_lane_index 0#usize 1#usize (by decide) (by rfl),
        initialize_lane_index 1#usize 2#usize (by decide) (by rfl),
        initialize_lane_index 2#usize 3#usize (by decide) (by rfl),
        initialize_lane_index 3#usize 4#usize (by decide) (by rfl),
        initialize_lane_index 4#usize 5#usize (by decide) (by rfl),
        initialize_lane_index 5#usize 6#usize (by decide) (by rfl),
        initialize_lane_index 6#usize 7#usize (by decide) (by rfl),
        initialize_lane_index 7#usize 8#usize (by decide) (by rfl)] at *
      simp only [List.append_assoc]
      refine ⟨_,rfl,?_⟩
      intro a start stop bytes answer member
      simp only [List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at member
      rcases member with member | member | member | member | member | member | member | member | member
      · cases member
        refine ⟨0#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨1#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨2#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨3#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨4#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨5#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨6#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨7#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])
      · cases member
        refine ⟨8#usize,_,_,by decide,by exact initialize_index _ (by decide),by assumption,by assumption,?_,rfl,by assumption⟩
        exact range_facts _ _ _ _ (by simp_all only [Result.ok.injEq])

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @initialize_log_ranges
#check @page_log_ranges
#check @deposit_log_ranges
#check @terminal_log_ranges
#print axioms initialize_log_ranges
#print axioms page_log_ranges
#print axioms deposit_log_ranges
#print axioms terminal_log_ranges
end AspisRefine.Pool.VaultConfig.Write6
end
