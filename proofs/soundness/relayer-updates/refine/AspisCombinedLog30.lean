import AspisCombinedOrder30

namespace AspisRefine.Pool.Combined30
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.Result Logged28
noncomputable section

/-- Exact primitive WRITE append, including a returned ProgramError. An outer
Aeneas abort/divergence remains an abort/divergence with no returned log. -/
theorem write_returned {R : Type} (account : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (initial : List (Entry R))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok answer) :
    write account start stop bytes initial =
      .ok (answer,initial ++ [.WRITE account start stop bytes answer]) := by
  simp only [write,emit,h,bind_ok]

def Entry.isWrite {R : Type} : Entry R → Bool
  | .WRITE _ _ _ _ _ => true
  | _ => false

theorem rootWrites_log {R : Type} (page : solana_account_info.AccountInfo)
    (w : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites page w initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.all Entry.isWrite = true := by
  unfold rootWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    try simp only [List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · apply congrArg (List.append initial)
      rfl
    · rfl

theorem terminalWrites_log {R : Type} (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified marker created initial = .ok (.Ok (),out)) :
    ∃ writes, out = initial ++ writes ∧ writes.all Entry.isWrite = true := by
  unfold terminalWrites write emit at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨writes,hl,hw⟩ := rootWrites_log _ _ _ _ (by assumption)
    rw [hl]
    try simp only [List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    rotate_left
    · apply congrArg (List.append initial)
      rfl
    · simp only [List.all_append,List.all_cons,List.all_nil,Entry.isWrite,hw,Bool.and_true,Bool.true_and]

/-- Source-derived phase equations and intermediate log endpoints. The fee
stage is present exactly when the prepared fee plan is. -/
theorem terminal_stages {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (hostOut : Unit) (out : List (Entry R))
    (h : terminalTrace inst program accounts data slot rent r () [] = .ok ((.Ok (),s,hostOut),out)) :
    ∃ inputs layout marker plan feePlan created r1 r2 verified host1 master image l1 l2 l3 l4,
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
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,?_,by assumption⟩
    first
    | exact ⟨rfl,rfl⟩
    | assumption
    | (cases ‹core.result.Result Unit solana_program_error.ProgramError› with
       | Ok u => assumption
       | Err e =>
         dsimp only at *
         simp only [Result.ok.injEq, reduceCtorEq] at *)

/-- Complete successful combined log: Pool preparation, EXACT form-6 verifier
record, optional Pool settlement, optional fee settlement, then non-invoking
direct WRITE entries. -/
theorem combined_log_exact {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R) (out : List (Entry R))
    (h : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),out)) :
    ∃ (pre post post2 : List (CallRecord R)), ∃ ix infos returnedProgram returnedBytes writes,
      account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (returnedProgram,returnedBytes))) ∧
      out = pre.map Entry.pool ++
        [.verifier (.invoke_for_return_data () () ix infos (.Ok (some (returnedProgram,returnedBytes))))] ++
        post.map Entry.pool ++ post2.map Entry.pool ++ writes ∧
      writes.all Entry.isWrite = true := by
  unfold run at h
  trace_steps h
  all_goals
    have he := Result.ok_injective h
    try casesm* _ × _
    cases he
    obtain ⟨inputs,layout,marker,plan,feePlan,created,r1,r2,verified,host1,master,image,l1,l2,l3,l4,hp,hv,hs,hf,hw⟩ :=
      terminal_stages inst program accounts data slot rent r _ _ _ (by assumption)
    unfold prepareTrace at hp
    unfold settleTrace at hs
    obtain ⟨pre,hpre,hl1⟩ := collect_inv _ Entry.pool [] l1 _ r1 hp
    obtain ⟨ix,infos,p,d,hi,hl2⟩ := verifyTrace_log _ _ _ _ _ _ _ _ _ _ hv
    obtain ⟨post,hpost,hl3⟩ := collect_inv _ Entry.pool l2 l3 _ _ hs
    obtain ⟨writes,hl4,hwrite⟩ := terminalWrites_log _ _ _ _ _ _ _ _ hw
    cases feePlan with
    | none =>
      obtain ⟨-,hl34⟩ := hf
      exact ⟨pre,post,[],ix,infos,p,d,writes,hi,
        by simpa only [hl4,hl34,hl3,hl2,hl1,List.nil_append,List.append_assoc,List.map_nil],hwrite⟩
    | some plan' =>
      unfold feeTrace at hf
      obtain ⟨post2,hpost2,hl34⟩ := collect_inv _ Entry.pool l3 l4 _ _ hf
      exact ⟨pre,post,post2,ix,infos,p,d,writes,hi,
        by simpa only [hl4,hl34,hl3,hl2,hl1,List.nil_append,List.append_assoc],hwrite⟩

#print axioms write_returned
#print axioms rootWrites_log
#print axioms terminalWrites_log
#print axioms terminal_stages
#print axioms combined_log_exact
end
end AspisRefine.Pool.Combined30
