import compose4.Plans

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace V2.Compose.Step3
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample

/-- The exact account check and the parser and delta check are internal
Pool computations. Their success still requires separate evidence. -/
structure Transfer (m : AI) (a : Slice AI) (x : vault.LegacyWithdrawalTransferPlanV1)
    (t : State) : Prop where
  source : ∃ v, Slice.index_usize a 1#usize = .ok v ∧ v.key = x.vault ∧
    v.is_writable = true ∧ v.executable = false
  readback : SignedReadback m a x t
  copies : ∃ infos back key v d,
    vault.exact_withdrawal_transfer_account_infos_v1 a = .ok (.Ok infos,back) ∧
    AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m.key = .ok key ∧
    (let bump := Array.to_slice (Array.make 1#usize [x.authority_bump])
     let seeds := Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED,key,bump])
     account_write.invoke_signed_copy_two_v1 x.instruction (Array.to_slice infos)
       (Array.to_slice (Array.make 1#usize [seeds])) 0#usize 2#usize = .ok (.Ok (v,d))) ∧
    vault.validate_exact_withdrawal_delta_v1 a x v.copied_data.deref d.copied_data.deref =
      .ok (.Ok ())

theorem Transfer.settle {m a x t} (h : Transfer m a x t) :
    settle_spl_plan_w24 m a x = .ok (.Ok ()) := by
  obtain ⟨_,_,_,_,_,infos,key,copies,check⟩ := h.copies
  unfold settle_spl_plan_w24
  dsimp only at copies
  simp only [infos,key,bind_ok,lift]
  refine Eq.trans ?_ check
  let consume := fun (r : Result (core.result.Result
      (account_write.AccountCopyV1 × account_write.AccountCopyV1) solana_program_error.ProgramError)) => do
    let r1 ← r
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (vault_after, dest_after) := val
      vault.validate_exact_withdrawal_delta_v1 a x
        (account_write.AccountCopyV1.copied_data vault_after).deref
        (account_write.AccountCopyV1.copied_data dest_after).deref
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
  have hc := congrArg consume copies
  simp only [consume,bind_tc_ok,try_branch_ok] at hc
  exact hc

theorem leg {p m a k dst n vb va db da s t amt}
    (h : Transfer m a (spl k dst n vb va db da) t)
    (frame : AtomPoolOwnerWriteRow24 p s t)
    (before : vb.val = cash ⟨k.vault,false⟩ s)
    (plan : vault.withdrawal_plan_from_checked_values_v1 k.mint k.vault dst k.authority
      amt vb db 6#u8 254#u8 = .ok (.Ok (spl k dst n vb va db da))) :
    Leg p m ⟨k.vault,false⟩ s t (some (.Spl (spl k dst n vb va db da))) := by
  obtain ⟨v,hv,key,write,exec⟩ := h.source
  refine ⟨rfl,frame,a,amt,?_,?_,?_,h.readback,h.settle,before,plan⟩
  all_goals
    intro ai hi
    cases Result.ok_injective (hv.symm.trans hi)
  · exact key
  · exact ⟨write,⟨k.vault,false,true⟩,List.mem_cons_self,key.symm,rfl⟩
  · exact exec

theorem legs {p m a b k s mid t}
    (eq : PoolPubkeyEqRow) (clone : PoolAccountInfoCloneRow24)
    (recipient : metadata k k.recipient) (payout : metadata k k.payout)
    (first : Transfer m a (firstPlan k) mid) (second : Transfer m b (secondPlan k) t)
    (f : AtomPoolOwnerWriteRow24 p s mid) (g : AtomPoolOwnerWriteRow24 p mid t)
    (start : cash ⟨k.vault,false⟩ s = 970000) :
    Leg p m ⟨k.vault,false⟩ s mid (withdrawal k).withdrawal ∧
    Leg p m ⟨k.vault,false⟩ mid t (withdrawal k).fee ∧
    cash ⟨k.vault,false⟩ mid = 720000 ∧ cash ⟨k.vault,false⟩ t = 683000 := by
  obtain ⟨x,y,hx,hy,_⟩ := plans recipient payout
  have one := leg first f start.symm x
  have delta := (debit eq clone one).1
  change cash _ mid + 250000 = _ at delta
  have inter : cash ⟨k.vault,false⟩ mid = 720000 := by omega
  have two := leg second g inter.symm y
  have fee := (debit eq clone two).1
  change cash _ t + 37000 = _ at fee
  rw [hx,hy]
  exact ⟨one,two,inter,by omega⟩

#print axioms Transfer.settle
#print axioms leg
#print axioms legs
end V2.Compose.Step3
