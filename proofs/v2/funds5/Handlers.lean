import funds5.Outer
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}


macro "rejectPair " h:ident : tactic =>
  `(tactic| (takeCall $h pe hp
             cases Result.ok_injective $h))

macro "takeTryPair " h:ident x:ident hx:ident : tactic =>
  `(tactic| (
    takePair $h r $hx
    takeCall $h cf hcf
    rcases r with $x | e
    case Err =>
      rw [try_branch_err] at hcf
      rw [(Result.ok_injective hcf).symm] at $h:ident
      takeCall $h z hz
      exact False.elim (from_residual_err_ne_ok _ e () (by finishPair $h hz))
    rw [try_branch_ok] at hcf
    rw [(Result.ok_injective hcf).symm] at $h:ident))

open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_calls
    (h : process_pair_forest_checkpoint_w24 rt p a ix rent () = .ok (.Ok (), ())) :
    ∃ m c len bytes masterImage ref back s master lanes, ∃ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
      Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
      AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref,back) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
      decode_pool_v1_pair_forest_master_v1 s = .ok (.Ok master) ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
        { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
      read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root,ck.lane_sequences)) ∧
      ck.sequence = master.next_checkpoint_sequence ∧
      encode_checkpoint_24 ck = .ok bytes ∧
      write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) := by
  unfold process_pair_forest_checkpoint_w24 at h
  takeTry h req hr
  takeTry h count hcount
  takeTry h unique hu
  takeCall h m hm
  takeCall h c hc
  takeCall h payer hp
  takeCall h sys hs
  takeTry h pay hpay
  takeTry h prog hprog
  try dsimp only at h
  split at h
  · cases Result.ok_injective h
  takeCall h data hd
  obtain ⟨r, back⟩ := data
  rcases r with ref | err
  case Err => cases Result.ok_injective h
  takeCall h s hdata
  takeCall h decoded hdecoded
  takeTry h master hmaster
  unfold core.result.Result.map_err at hmaster
  rcases decoded with val | error
  case Err =>
    rw [result_bind_eq_ok_iff] at hmaster
    obtain ⟨_,_,he⟩ := hmaster
    cases Result.ok_injective he
  cases core.result.Result.Ok.inj (Result.ok_injective hmaster)
  takeCall h s1 hs1
  takeCall h s2 hs2
  takeCall h s3 hs3
  takeCall h b hb
  split at h
  case isFalse => rejectPair h
  takeCall h key hk
  takeCall h ne hne
  split at h
  · rejectPair h
  split at h
  · rejectPair h
  takeCall h lanes hl
  takeCall h read hr8
  rcases read with ⟨root, seqs⟩ | err
  case Err => cases Result.ok_injective h
  takeCall h next hnext
  cases next
  case none => rejectPair h
  takeCall h address ha
  obtain ⟨addr,bump⟩ := address
  takeTry h plan hplan
  takeCall h bytes hbytes
  takeCall h enc he
  takeTry h image him
  takeCall h fresh hf
  split at h
  · takeCall h seq hseq
    takeCall h seed hseed
    takeCall h s6 hs6
    takeCall h s7 hs7
    takeCall h seeds hseeds
    takeTryPair h created hcr
    takeCall h checked hcheck
    rcases checked with len | err
    case Err => cases Result.ok_injective h
    takeCall h w hw
    refine ⟨m,c,len,bytes,image,ref,back,s,_,lanes,
      ⟨key,_,_,root,seqs,bump⟩,hm,hc,hd,hdata,hdecoded,hl,hr8,rfl,hbytes,?_⟩
    finishPair h hw
  · takeCall h checked hcheck
    rcases checked with len | err
    case Err => cases Result.ok_injective h
    takeCall h w hw
    refine ⟨m,c,len,bytes,image,ref,back,s,_,lanes,
      ⟨key,_,_,root,seqs,bump⟩,hm,hc,hd,hdata,hdecoded,hl,hr8,rfl,hbytes,?_⟩
    finishPair h hw

def TerminalCalls (p : PK) (a : Slice AI) (ix : Slice U8) (rent : solana_rent.Rent) : Prop :=
  ∃ reqBytes n req master lane native withdrawal layout masterAI marker payer sys hints
    wd fee nf nfBytes len ret laneBytes root idx,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok reqBytes ∧
    aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
    vault.is_native_sol_identity_v1 master.identity = .ok native ∧
    is_withdrawal_24 req.payment = .ok withdrawal ∧
    Slice.index_usize a 0#usize = .ok masterAI ∧
    Slice.index_usize a (layout : SpendLayout24).marker_index = .ok marker ∧
    Slice.index_usize a layout.payer_index = .ok payer ∧
    Slice.index_usize a layout.system_index = .ok sys ∧
    plan_custody_transfers_w24 p a masterAI master req layout.token_start hints native rent =
      .ok (.Ok (wd, fee)) ∧
    aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf ∧
    aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
    prepare_marker_account_24 rt () p masterAI master.identity.asset_mint master.bump
      nfBytes payer marker sys rent = .ok (.Ok len, ()) ∧
    verify_return_data_w24 req masterAI.key lane ret = .ok (.Ok (laneBytes, root, idx)) ∧
    settle_custody_w24 a masterAI layout.token_start withdrawal wd fee = .ok (.Ok ()) ∧
    write_terminal_state_w24 a lane.tree.root laneBytes root idx layout.page nfBytes
      layout.marker_index len = .ok (.Ok ())

theorem terminal_calls {slot}
    (h : process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ())) :
    TerminalCalls p a ix rent := by
  unfold process_pair_forest_terminal_w24 at h
  takeCall h n hn
  takeCall h total ht
  try dsimp only at h
  split at h
  · cases Result.ok_injective h
  takeCall h bytes hb
  takeCall h hints hh
  takeCall h current hc
  takeCall h next hnxt
  takeCall h auth ha
  takeCall h vaultKey hv
  takeCall h decoded hd
  takeTry h req hreq
  have hdecode : decoded = .Ok req := by
    cases decoded with
    | Ok => unfold core.result.Result.map_err at hreq; cases core.result.Result.Ok.inj (Result.ok_injective hreq); rfl
    | Err =>
      unfold core.result.Result.map_err at hreq
      rw [result_bind_eq_ok_iff] at hreq
      obtain ⟨_, _, he⟩ := hreq
      cases Result.ok_injective he
  takeTry h inputs hi
  obtain ⟨master, lane⟩ := inputs
  takeCall h withdrawal hw
  takeCall h amount hamt
  takeTry h hasFee hf
  takeCall h native hnat
  takeTry h layout hl
  takeCall h m hm
  takeCall h ck hck
  takeCall h l hla
  takeCall h marker hmarker
  takeCall h payer hp
  takeCall h sys hs
  takeCall h registry hr
  takeCall h j hj
  takeCall h r2 hr2
  takeCall h verifier hver
  takeCall h proof hproof
  takeCall h vcheck hvc
  takeCall h sysvar hsv
  takeTry h check hcheck
  takeCall h delivery hdel
  takeTry h carrier hcar
  takeTry h plans hplan
  obtain ⟨wd, fee⟩ := plans
  takeCall h nf hnf
  takeCall h nfBytes hnb
  takeTryPair h len hprep
  takeCall h stop hstop
  takeCall h registrySlice hrsl
  takeTry h valid hvalid
  -- Seven read-only metas, the instruction payload and eight cloned account handles.
  takeCall h arg0 harg0
  takeCall h arg1 harg1
  takeCall h arg2 harg2
  takeCall h arg3 harg3
  takeCall h arg4 harg4
  takeCall h arg5 harg5
  takeCall h arg6 harg6
  takeCall h arg7 harg7
  takeCall h arg8 harg8
  takeCall h arg9 harg9
  takeCall h arg10 harg10
  takeCall h arg11 harg11
  takeCall h arg12 harg12
  takeCall h arg13 harg13
  takeCall h arg14 harg14
  takeCall h arg15 harg15
  takeCall h arg16 harg16
  takeCall h arg17 harg17
  takeTry h result hresult
  takeTry h response hresponse
  obtain ⟨prog, ret⟩ := response
  takeCall h wrong hwrong
  split at h
  · rejectPair h
  takeTry h afterState hafter
  obtain ⟨laneBytes, root, idx⟩ := afterState
  takeTry h paid hpaid
  cases paid
  takeTry h written hwrite
  cases written
  exact ⟨bytes,n,req,master,lane,native,withdrawal,layout,m,marker,payer,sys,_,wd,fee,nf,
    nfBytes,len,_,laneBytes,root,idx,hb,hd.trans (congrArg Result.ok hdecode),hi,hnat,
    hw,hm,hmarker,hp,hs,hplan,hnf,hnb,hprep,hafter,hpaid,hwrite⟩

#print axioms checkpoint_calls
#print axioms terminal_calls
end V2.Funds5
