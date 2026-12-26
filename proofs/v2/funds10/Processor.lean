import Links

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
namespace V2.Funds10
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds3.WholeDispatch24
open V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P V2.Funds5P.Pin5VerifierCpi

-- Execution relation scoped directly to the ASQ2 w24 verifier branch.
def processAtW24 (p : PK) (v : Vault) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (s t : State) (e : Event) : Prop :=
  ∃ a ix, processor.process_instruction p a ix = .ok (.Ok ()) ∧
    AccountsMatchState24 cb cl s a ∧
    match classifyPoolMagic ix with
    | .as2i => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        initLink p v s t a ix r e
    | .as2c => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        checkpointLink p v s t a ix r e
    | .as2d => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        depositLink p v s t a ix r e
    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        terminalW24Link p v s t a ix r e
    | _ => False

-- Execution relation through the full verifier entrypoint (bridges into processAtW24).
def processAt (p : PK) (v : Vault) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (s t : State) (e : Event) : Prop :=
  ∃ a ix, processor.process_instruction p a ix = .ok (.Ok ()) ∧
    AccountsMatchState24 cb cl s a ∧
    match classifyPoolMagic ix with
    | .as2i => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        initLink p v s t a ix r e
    | .as2c => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        checkpointLink p v s t a ix r e
    | .as2d => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        depositLink p v s t a ix r e
    | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
        terminalLink p v s t a ix r e
    | _ => False

theorem processAtW24_of_processAt {p v cb cl s t e}
    (run : processAt p v cb cl s t e) : processAtW24 p v cb cl s t e := by
  obtain ⟨a,ix,top,entry,link⟩ := run
  refine ⟨a,ix,top,entry,?_⟩
  cases tag : classifyPoolMagic ix <;> rw [tag] at link <;> try exact link
  case asq2 =>
    intro r hr n data hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
      m marker payer system w f nf serial len ret bytes root idx calls
    obtain ⟨he,dispatch,rest⟩ := link r hr n data hints b0 b1 b2 b3 req master lane native wd amt hasFee
      layout m marker payer system w f nf serial len ret bytes root idx calls
    exact ⟨he,dispatchLinkW24_of_entrypoint dispatch,rest⟩

def Spent (p : PK) (s : State) (id : PK × NF) : Prop :=
  ∃ k, IsDerivedMarker24 p id.1 id.2 k ∧ MarkerOccupied24 p s k

def ident (q : Query) := (q.master,q.serial)

def LocalW24 (p : PK) (v : Vault) (s t : State) (e : Event) : Prop :=
  cash v t + outgoing e = cash v s + incoming e ∧ Keeps p s t ∧
  ∀ q ∈ queries e, AcceptedW24 p q ∧ ¬ Spent p s (ident q) ∧ Spent p t (ident q)

def Local (p : PK) (v : Vault) (s t : State) (e : Event) : Prop :=
  cash v t + outgoing e = cash v s + incoming e ∧ Keeps p s t ∧
  ∀ q ∈ queries e, Accepted p q ∧ ¬ Spent p s (ident q) ∧ Spent p t (ident q)

variable {p sys : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb : PoolRefBytes24}
    {v : Vault} {s t : State} {a : Slice AI} {ix : Bytes} {e : Event} {rent : solana_rent.Rent}

theorem deposit_effect
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (h : process_pair_forest_deposit_w24 rt p a ix rent () = .ok (.Ok (), ()))
    (eff : depositLink p v s t a ix rent e) : LocalW24 p v s t e := by
  obtain ⟨inp,l,c,native,mode,i,expected,plan,page,len,upd,adj,calls⟩ := deposit_calls_exact h
  obtain ⟨rfl,prep,settled,hp,hs,read,write⟩ := eff _ _ _ _ _ _ _ _ _ _ _ _ calls
  obtain ⟨_,_,_,_,_,pl,_,ad,st,wr⟩ := calls
  have plus := credit sdk pl ad st read
  obtain ⟨ai,pg,j,w,hl,hj,hpg,_,_,keep⟩ :=
    write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ wr
  obtain ⟨kl,kp,u,lw,pw⟩ := write _ _ _ _ hl hj hpg
  refine ⟨(page_frame pw kp).trans ((write_frame lw kl).trans plus),?_,by simp [queries]⟩
  intro k occ
  exact (keep _ _ _ lw pw).1 k (markerOccupied_preserved_nonPool hs
    (markerOccupied_preserved_nonPool hp occ))

theorem checkpoint_effect
    (h : process_pair_forest_checkpoint_w24 rt p a ix rent () = .ok (.Ok (), ()))
    (eff : checkpointLink p v s t a ix rent e) : LocalW24 p v s t e := by
  obtain ⟨m,c,len,bytes,image,ref,back,buf,master,lanes,ck,calls⟩ := checkpoint_calls_exact h
  obtain ⟨rfl,kc,km,prep,mid,atom,same,cw,mw⟩ := eff _ _ _ _ _ _ _ _ _ _ _ calls
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,wr⟩ := calls
  have keep := (write_checkpoint_accounts_24_unfold_and_preserve
    (program_id := p) _ _ _ _ _ wr).2.2 _ _ _ cw mw
  refine ⟨?_,fun k hk => keep.1 k (markerOccupied_preserved_nonPool atom hk),by simp [queries]⟩
  change cash v t = cash v s
  rw [write_frame mw km, write_frame cw kc, cash, cash, same]

theorem spend_effect_w24 {slot}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (top : processor.process_instruction p a ix = .ok (.Ok ()))
    (entry : AccountsMatchState24 cb cl s a)
    (h : process_pair_forest_terminal_w24 rt p a ix slot rent () = .ok (.Ok (), ()))
    (eff : terminalW24Link p v s t a ix rent e) : LocalW24 p v s t e := by
  obtain ⟨n,data,hints,b0,b1,b2,b3,req,master,lane,native,wd,amt,hasFee,layout,
    m,marker,payer,system,w,f,nf,serial,len,ret,bytes,root,idx,calls⟩ := terminal_calls_exact h
  obtain ⟨rfl,dispatch,prep,mid,settled,atom,same,first,second,writes⟩ :=
    eff n data hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
      m marker payer system w f nf serial len ret bytes root idx calls
  obtain ⟨hn,slice,_,_,_,_,_,decode,inputs,withdraw,_,_,_,_,hm,mark,_,_,plan,
    nullifier,encode,prepare,cpi,result,settle,write⟩ := calls
  obtain ⟨derived,_,fresh⟩ := prepare_marker_account_24_sound rt sdk.pubkeyEq sdk.borrowCarried
    s () () p m _ _ serial payer marker system rent len (indexed_match entry mark) prepare
  obtain ⟨hit,keep,finalCash⟩ := marker_write mark write writes
  obtain ⟨dw,kw⟩ := debit sdk.pubkeyEq sdk.accountClone first
  obtain ⟨df,kf⟩ := debit sdk.pubkeyEq sdk.accountClone second
  have preCash : cash v prep = cash v s := by unfold cash; rw [same]
  refine ⟨?_,fun k hk => keep k (kf k (kw k (markerOccupied_preserved_nonPool atom hk))),?_⟩
  · change cash v t + (paid w + paid f) = cash v s
    omega
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  refine ⟨?_,?_,⟨marker.key,derived,hit⟩⟩
  · obtain ⟨verifier,accounts,vec,select,forwarded,run,set,back⟩ := dispatch cpi
    exact ⟨a,ix,n,req,master,lane,nf,m,layout,verifier,accounts,vec,bytes,root,idx,wd,
      top,hn,slice,decode,inputs,nullifier,encode,hm,rfl,cpi,select,forwarded,run,set,
      pin5_process_w24_sound _ _ _ _ run,back,result,withdraw,⟨_,_,_,plan⟩,settle⟩
  · rintro ⟨k,derived',old⟩
    exact fresh (isDerivedMarker24_unique derived' derived ▸ old)

theorem processAtW24_sound (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAtW24 p v cb cl s t e) : LocalW24 p v s t e := by
  obtain ⟨accounts,data,top,entry,link⟩ := run
  obtain ⟨_,length,dispatched⟩ := process_instruction_complete_dispatch _ _ _ top
  have route := dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  cases tag : classifyPoolMagic data <;> rw [tag] at link route <;> try exact False.elim link
  case as2i =>
    obtain ⟨r,⟨⟩,hr,h⟩ := route
    obtain ⟨amount,rfl,keep,bal⟩ := init_effect (initializeAt h) (link r hr)
    exact ⟨bal,keep,by simp [queries]⟩
  case as2d =>
    obtain ⟨r,⟨⟩,hr,h⟩ := route
    exact deposit_effect sdk h (link r hr)
  case as2c =>
    obtain ⟨r,⟨⟩,hr,h⟩ := route
    exact checkpoint_effect h (link r hr)
  case asq2 =>
    obtain ⟨clk,r,⟨⟩,_,hr,h⟩ := route
    exact spend_effect_w24 sdk top entry h (link r hr)

-- Entrypoint corollary bridging AspisV2.process_r1_cost_probe_instruction into
-- processAtW24_sound. Pulls the 4 unreachable r1_pool_adapter.* axioms only
-- through process_r1_cost_probe_instruction's else branch.
theorem processAt_sound_w24 (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAt p v cb cl s t e) : LocalW24 p v s t e :=
  processAtW24_sound sdk (processAtW24_of_processAt run)

#print axioms processAtW24_sound
#print axioms processAt_sound_w24
end V2.Funds10
