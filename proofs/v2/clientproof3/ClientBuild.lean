import ClientOutputs
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)

open f5w24_prover.client_wallet
theorem transferSuccess (p : PrivateTransferPublic24) (x : Input) (r c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : Send p x r c s) :
    ∃ t st, transfer p x r c s l n = .ok (.Ok (t,st)) ∧ Good t ∧ Occupancy t x := by
  obtain ⟨nz,bx,ny,by',bz,bf⟩ := h.amounts.bounds
  obtain ⟨j,add,fee⟩ := h.amounts.add
  have pub := transferValid p h.fields bf h.recipient
  obtain ⟨cx,cy,cz,_⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀,h₀,g₀⟩ := Matrix.init
  obtain ⟨state,t₁,h₁,g₁,cs,es⟩ := common x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)

  obtain ⟨_,_,v,d,setD,writeD,getD,gv,cd,ed⟩ := salt t₁ 29#usize state DOMAIN_CHANGE_SALT
    g₁ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed
  obtain ⟨_,_,w,e,setE,writeE,getE,gw,ce,ee⟩ := salt v 32#usize state DOMAIN_RECIPIENT_SALT
    gv (by decide) cs (by unfold DOMAIN_RECIPIENT_SALT; decide)
  rw [es] at ee
  obtain ⟨_,m,inR,writeR,gm⟩ := writeOutput h.payment w 27#usize e gw (by decide)
    ca cy h.recipient ce ee
  obtain ⟨_,u,inC,writeC,gu⟩ := writeOutput h.change m 30#usize d gm (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  have recipient := cleanPublic h.recipient
  obtain ⟨_,_,_,_,_,out,pair,values,occupy,append,g⟩ := finishPayment x _ _ _ s u _ _
    true gu recipient change h.amounts h.opening.canonical h.live
  unfold zeroRate at setD setE
  simp only [transfer,build_transfer_trace_24,pub,core.result.Result.Insts.CoreOpsTry.branch,
    nz,bx,ny,by',bz,valueLimit,ite_false,add,core.option.Option.and_then,
    build_transfer_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
    fee,optionSame,Bool.false_eq_true,h₀,h₁,equal,setD,writeD,getD,setE,writeE,getE,inR,writeR,
    inC,writeC,PairLeafWitness24.two_outputs,checked change,checked recipient,
    ite_true,pair,values,occupy,append,lift,bind_ok,uncurry]
  exact ⟨out,_,rfl,g⟩

theorem withdrawalSuccess (p : WithdrawalPublic24) (x : Input) (c : Output) (s : Snapshot)
    (l : U8) (n : U64) (h : Withdraw p x c s) :
    ∃ t st, withdrawal p x c s l n = .ok (.Ok (t,st)) ∧ Good t ∧ Occupancy t x := by
  obtain ⟨nz,bx,ny,by',bz,bf⟩ := h.amounts.bounds
  obtain ⟨j,add,fee⟩ := h.amounts.add
  have pub := withdrawalValid p h.fields bf ny by' h.destination
  obtain ⟨cx,cy,cz,_⟩ := amountsSmall h.amounts
  have ca : p.asset_id.val < P24 := h.fields.assetBound
  obtain ⟨t₀,h₀,g₀⟩ := Matrix.init
  obtain ⟨state,t₁,h₁,g₁,cs,es⟩ := common x _ _ _ h.opening t₀ g₀ cx ca
    (cleanPublic h.fields.nullifierBound)
  obtain ⟨_,t₂,h₂,g₂⟩ := padding t₁ 27#usize g₁ (by decide)
  obtain ⟨_,t₃,h₃,g₃⟩ := padding t₂ 28#usize g₂ (by decide)
  obtain ⟨_,_,v,d,setD,writeD,getD,gv,cd,ed⟩ := salt t₃ 29#usize state DOMAIN_CHANGE_SALT
    g₃ (by decide) cs (by unfold DOMAIN_CHANGE_SALT; decide)
  rw [es] at ed

  obtain ⟨_,u,inC,writeC,gu⟩ := writeOutput h.change v 30#usize d gv (by decide)
    ca cz h.fields.changeBound cd ed
  have change := cleanPublic h.fields.changeBound
  obtain ⟨_,w,h₄,gw⟩ := padding u 32#usize gu (by decide)
  have empty : DigestCanonical (Array.repeat 10#usize aspis_core.field.M31.ZERO) := by
    intro i
    simp only [Array.repeat,Array.from_val,List.getElem_replicate,aspis_core.field.M31.ZERO]
    decide
  unfold zeroState zeroRate at h₂ h₃ h₄
  obtain ⟨_,_,_,_,_,out,pair,values,occupy,append,g⟩ := finishPayment x _ _ _ s w _ _
    false gw change empty h.amounts h.opening.canonical h.live
  unfold zeroRate at setD
  simp only [withdrawal,build_withdrawal_trace_24,pub,core.result.Result.Insts.CoreOpsTry.branch,
    nz,bx,bz,valueLimit,ite_false,add,core.option.Option.and_then,
    build_withdrawal_trace_24.closure.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32.call_once,
    fee,optionSame,Bool.false_eq_true,h₀,h₁,equal,h₂,h₃,setD,writeD,getD,
    inC,writeC,h₄,PairLeafWitness24.single_output,checked change,
    ite_true,pair,values,occupy,append,lift,bind_ok,uncurry]
  exact ⟨out,_,rfl,g⟩

def witnessInput : Args → Input
  | .send _ x _ _ _ _ _ => x
  | .withdraw _ x _ _ _ _ => x

theorem build (a : Args) (h : ValidInput a) :
    ∃ t st, call a = .ok (.Ok (t,st)) ∧ Runtime.Columns t ∧ Origin a t st ∧ Occupancy t (witnessInput a) := by
  have run : ∃ t st, call a = .ok (.Ok (t,st)) ∧ Good t ∧ Occupancy t (witnessInput a) := by
    cases a with
    | send => exact transferSuccess _ _ _ _ _ _ _ h
    | withdraw => exact withdrawalSuccess _ _ _ _ _ _ h
  obtain ⟨t,st,e,g,o⟩ := run
  exact ⟨t,st,e,columns _ g,origin _ _ _ e,o⟩

#print axioms transferSuccess
#print axioms withdrawalSuccess
#print axioms build
end V2.ClientProof.Construction
