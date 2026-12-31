import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes_split,flow_change_split,flow_deposit,keys_auth_secret_split,keys_note_nk_split,keys_change_nk_split,keys_pick_uniform,keys_owner_table_split,opfs_seal,opfs_open,BrowserPayment,c1_subtrees_range,c2_subtrees_range,folded_subtrees_range,self_submit_registry_v2_pda,self_submit_init,self_submit_build_open,self_submit_build_chunk,self_submit_build_settle,self_submit_build_close,self_submit_build_sweep,kora_init,kora_build_open,kora_build_chunk,kora_build_settle,kora_build_close} from './pkg/v2_browser_wallet.js';
import {scanBalance} from './balance.js';
import {expirySlot} from './expiry.js';
import {planSplit,maxPayable,newJournal,journalView,journalDone,remainingAmount,settledParts,unknownParts,checkPart,markSubmitted,markSettled,revertSubmitted,reconcile} from './split.js';
import {filterSpendableNotes,heldAfterSpend,pickReceivedNote,pickSpendableNote,withdrawChangeFor,settleWithdrawChange,storedWithdrawChanges} from './dupnf.js';
import {createRpcBridge} from './rpc_bridge.js';
import {base58,hex,transferMessage} from './ordinary.js';
import {pollRelayerStatus,DEFAULT_POLL_TIMEOUT_MS} from './relayer-poll.js';
import {reconcilePendingDeposit,clearPendingDepositRecords,shouldClearDepositOnError} from './deposit-reconcile.js';

let approve;
const amountOk=n=>Number.isSafeInteger(n)&&n>=1&&n<2**30;
const ui=e=>{try{postMessage({ui:e});}catch{}};
const NATIVE_MINTS=new Set(['7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd','11111111111111111111111111111111','So11111111111111111111111111111111111111112']);
// Steps of payment splitting (client R13) that read the wallet and send nothing.
const SPLIT_STEPS=['plan','split-status','split-abandon'];
const isNativeMint=m=>!m||NATIVE_MINTS.has(m);

function decodeTokenAccount(b64){
 const raw=Uint8Array.from(atob(b64),c=>c.charCodeAt(0));
 if(raw.length!==165)return null;
 const mint=base58(raw.subarray(0,32));
 const owner=base58(raw.subarray(32,64));
 let amt=0n;for(let i=7;i>=0;i--)amt=(amt<<8n)|BigInt(raw[64+i]);
 return {mint,owner,amount:Number(amt)};
}

const CTRL_PHASE=0,CTRL_GEN=1,CTRL_NEXT=2,CTRL_TOTAL=3,CTRL_CHUNK=4,CTRL_DONE=5,CTRL_ERR=6,CTRL_JOB_LEN=7;
const SALT_OFFSET=64,OUT_OFFSET=96,TOP_LEAVES_BYTES=8192*32,JOB_OFFSET=OUT_OFFSET+TOP_LEAVES_BYTES,SAB_BYTES=JOB_OFFSET+131072;
let cachedWasmModule=null;
function pickProverThreads(requested,forceSingle){
 if(forceSingle)return 1;
 if(typeof SharedArrayBuffer!=='function'||self.crossOriginIsolated!==true||typeof Worker!=='function')return 1;
 const hw=Number(self.navigator?.hardwareConcurrency)||1;
 const target=Number.isFinite(requested)&&requested>0?Math.trunc(requested):Math.min(8,hw);
 return Math.max(1,Math.min(16,target));
}
export const WASM_INTEGRITY='sha256-9eIE1w1dlO6ax51sg5KsnSsSHYaeYK4ze9q3NeR0fy0=';
export async function getWasmModule(){
 if(!cachedWasmModule){
  cachedWasmModule=fetch('./pkg/v2_browser_wallet_bg.wasm',{integrity:WASM_INTEGRITY}).then(r=>{if(!r.ok)throw Error(`wasm fetch ${r.status}`);return r.arrayBuffer();}).then(b=>WebAssembly.compile(b));
 }
 return cachedWasmModule;
}
export async function createSabPool(threads){
 const mod=await getWasmModule();
 const sab=new SharedArrayBuffer(SAB_BYTES);
 const ctrl=new Int32Array(sab,0,16);
 const subworkers=[];
 const numHelpers=threads-1;
 try{
  for(let i=0;i<numHelpers;i++){
   subworkers.push(new Worker('./prove-subworker.js',{type:'module'}));
  }
  await Promise.all(subworkers.map(w=>new Promise((resolve,reject)=>{
   w.onmessage=e=>{if(e.data?.ready)resolve();else reject(Error(e.data?.error||'subworker init failed'));};
   w.onerror=e=>reject(Error(e.message||'subworker error'));
   w.postMessage({op:'init',module:mod,sab});
  })));
  return {sab,ctrl,subworkers,numHelpers};
 }catch(err){
  Atomics.store(ctrl,CTRL_PHASE,99);
  Atomics.add(ctrl,CTRL_GEN,1);
  Atomics.notify(ctrl,CTRL_GEN,numHelpers);
  for(const w of subworkers){try{w.terminate();}catch{}}
  throw err;
 }
}
export function withSabPool(pool,prove){
 const {sab,ctrl,subworkers,numHelpers}=pool;
 const saltView=new Uint8Array(sab,SALT_OFFSET,32);
 const outView=new Uint8Array(sab,OUT_OFFSET,TOP_LEAVES_BYTES);
 const jobView=new Uint8Array(sab,JOB_OFFSET,131072);
 try{
  const runPhase=(phase,packed,salt,total,chunk)=>{
   saltView.set(salt);
   jobView.set(packed);
   Atomics.store(ctrl,CTRL_ERR,0);
   Atomics.store(ctrl,CTRL_DONE,0);
   Atomics.store(ctrl,CTRL_NEXT,0);
   Atomics.store(ctrl,CTRL_TOTAL,total);
   Atomics.store(ctrl,CTRL_CHUNK,chunk);
   Atomics.store(ctrl,CTRL_JOB_LEN,packed.length);
   Atomics.store(ctrl,CTRL_PHASE,phase);
   Atomics.add(ctrl,CTRL_GEN,1);
   Atomics.notify(ctrl,CTRL_GEN,numHelpers);
   try{
    while(true){
     const start=Atomics.add(ctrl,CTRL_NEXT,chunk);
     if(start>=total)break;
     const end=Math.min(start+chunk,total);
     if(phase===1)outView.set(c1_subtrees_range(packed,salt,start,end),start*4*32);
     else if(phase===2)outView.set(c2_subtrees_range(packed,salt,start,end),start*4*32);
     else outView.set(folded_subtrees_range(packed,salt,start,end),start*32);
    }
   }catch(err){Atomics.store(ctrl,CTRL_ERR,1);throw err;}
   finally{
    let cur=Atomics.load(ctrl,CTRL_DONE);
    while(cur<numHelpers){
     Atomics.wait(ctrl,CTRL_DONE,cur);
     cur=Atomics.load(ctrl,CTRL_DONE);
    }
   }
   if(Atomics.load(ctrl,CTRL_ERR)!==0)throw Error(`subworker failed in phase ${phase}`);
   return outView.slice();
  };

  const times = {c1_ms:0,c2_ms:0,folded_ms:0};
  self.aspisSweep = (phase, packed, salt) => {
   const start = performance.now();
   // Copy both views before a reentrant wasm allocation can grow memory.
   const roots = runPhase(phase, packed.slice(), salt.slice(),
                          phase === 3 ? 8192 : 2048, [0,16,32,64][phase]);
   times[['','c1_ms','c2_ms','folded_ms'][phase]] += performance.now()-start;
   return roots;
  };
  return {payment:prove(), times};
 }finally{
  delete self.aspisSweep;
  for(const w of subworkers)w.terminate();
 }
}

function stripSpendingKey(obj){
 if(!obj||typeof obj!=='object')return obj;
 if(Array.isArray(obj))return obj.map(stripSpendingKey);
 const out={};
 for(const [k,v] of Object.entries(obj)){
  if(k==='key'||k==='auth_secret')continue;
  out[k]=stripSpendingKey(v);
 }
 return out;
}

export async function handleFlow(data){
 if(data.op==='signed-approval'){approve?.(data);return;}
 try{
  postMessage({phase:'initializing'});await init({module_or_path:await getWasmModule()});if(!navigator.locks)throw Error('exclusive Web Lock unavailable');
  await navigator.locks.request('aspis-v2-rpc-bridge',{ifAvailable:true},async lock=>{
   if(!lock)throw Error('another tab holds the device ledger lock');
   const identity=data.identity;
   const secretBox=identity?.change_key?{
    seal:(k,pt)=>opfs_seal(identity.change_key,k,pt),
    open:(k,ct)=>opfs_open(identity.change_key,k,ct),
   }:null;
   const bridge=await createRpcBridge(data.endpoint,{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash},data.connected,`v2-${data.run}-${SPLIT_STEPS.includes(data.step)?'balance':data.step}`,ui,secretBox);
   globalThis.demoRpcBridge=bridge;
   bridge.relayerBase=data.relayer||null;bridge.rpcDestinationFallback=data.rpc_destination_fallback===true;
   let outcome,payment,balance,balance_error,lastHistory=null;
   let revertSplitPart=()=>{};
   const start=performance.now(),d=data.config.deployment;
   const isNative=isNativeMint(d.mint);
   const assetId=Number(d.asset_id??(isNative?1:77));
   const unit=Number(d.unit??(isNative?1_000_000:1_000));
   const key=`v2-${data.run}-${d.pool_account}`;
   const signature=async approval=>{const answer=await new Promise(resolve=>{approve=resolve;postMessage({approval});});approve=null;if(answer.error)throw Error(answer.error);return answer;};
   try{
    if(!identity?.change_key||!identity?.owner)throw Error('identity unavailable');
    // Key-tree accounts carry `master` (spending) or `ivk` (watch-only) and resolve one spending
    // key per note; accounts from the pre-R10 signature scheme carry the single `key`.
    const tree=!!identity.scheme;
    const watch=!!identity.watch_only;
    if(watch&&!['identity','balance','scan'].includes(data.step))throw Error('This watch-only wallet cannot spend or deposit');
    const skey=`${key}-${identity.owner.slice(0,16)}`;
    const secretBridge={
     load:k=>bridge.loadSecret(k),
     store:(k,val)=>bridge.storeSecret(k,stripSpendingKey(val)),
    };
    const nid=n=>n.commitment??JSON.stringify(n);
    const held=()=>{let h=secretBridge.load(skey+'-held');if(!h){const o=secretBridge.load(skey+'-own');h=o&&o.value>0?[o]:[];}return h;};
    const setHeld=h=>{const clean=stripSpendingKey(h);secretBridge.store(skey+'-held',clean);secretBridge.store(skey+'-own',clean.slice().sort((a,b)=>b.value-a.value)[0]||null);};
    const mine=tree?(()=>true):identity.owner;
    const scanSaved=()=>secretBridge.load(skey+'-scan')||{high_water:0,unresolved:[]};
    const nextAddress=()=>Number(secretBridge.load(skey+'-next-address'))||1;
    const windowTop=()=>Math.max(scanSaved().high_water||0,nextAddress());
    const splitPool=identity.pool_account||d.pool_account;
    const splitDom=identity.domain||d.domain;
    const authSecretFor=()=>keys_auth_secret_split(identity.master,splitPool,splitDom);
    const nkFor=note=>keys_note_nk_split(identity.master,splitPool,splitDom,JSON.stringify(note),windowTop());
    const changeNkFor=(nk,salt)=>JSON.parse(keys_change_nk_split(identity.master,splitPool,splitDom,nk,salt)).nk;
    // Uniform random choice among the notes that cover `need` (CSPRNG in wasm); the largest note
    // is returned only to produce the usual "Max" message when none is sufficient.
    const pick=(need=0)=>{
     const list=filterSpendableNotes(secretBridge.load(skey+'-balance-private')||[],held(),mine);
     if(!list.length)return null;
     if(data.coin==='largest')return list[0]; // harness-only: reproduces the pre-R10 selection for the pinned e2e script
     const i=keys_pick_uniform(JSON.stringify(list.map(n=>n.value)),Math.max(0,need));
     return i>=0?list[i]:list[0];
    };
    // Payee addresses the user adds (the chain does not name payees); kept under the wallet's own secret store.
    if(Array.isArray(data.payees_add)&&data.payees_add.length&&tree&&!watch){const cur=secretBridge.load(skey+'-payees')||[],have=new Set(cur.map(p=>p.address));for(const p of data.payees_add)if(p&&typeof p.address==='string'&&!have.has(p.address)){cur.push({address:p.address,label:String(p.label||p.address).slice(0,64)});have.add(p.address);}secretBridge.store(skey+'-payees',cur);}
    const PENDING_TTL_MS=10*60*1000;
    // After an unknown submission outcome the input note stays reserved until a scan shows it
    // spent, or the record is older than the relayer's submission lifetime.
    const guardPending=async()=>{
     const rec=secretBridge.load(skey+'-pending-spend');
     if(!rec)return;
     await refresh();
     const spent=(balance.private||[]).some(n=>n.owner===rec.owner&&n.salt===rec.salt&&(n.status==='spent'||n.spent));
     if(spent||Date.now()-rec.t>PENDING_TTL_MS){secretBridge.store(skey+'-pending-spend',null);return;}
     throw Error('A previous payment may still be settling; wait a few minutes and refresh before sending again');
    };
    const spendHeld=(spent,change)=>setHeld(heldAfterSpend(held(),spent,change));
    // Split payments (client R13): the journal of the approved plan lives in the encrypted secret store,
    // beside the pending-spend record, so a reload or a crash between parts is recoverable.
    const SPLIT_KEY=skey+'-split-plan',SPLIT_PROPOSED=skey+'-split-proposed';
    const loadJournal=()=>secretBridge.load(SPLIT_KEY);
    const saveJournal=j=>secretBridge.store(SPLIT_KEY,j&&!journalDone(j)?j:null);
    const spendable=()=>filterSpendableNotes(secretBridge.load(skey+'-balance-private')||[],held(),mine);
    let journal=null,part=null;
    revertSplitPart=()=>{
     // A part that failed before anything reached the relayer goes back to planned; a part whose
     // outcome is unknown stays submitted until a scan shows its note spent.
     if(journal&&data.split){revertSubmitted(journal,data.split.index,!!secretBridge.load(skey+'-pending-spend'));saveJournal(journal);}
    };

    const clearPendingDeposit=()=>clearPendingDepositRecords({bridge,secretBridge,key,skey});
    const reconcileDeposit=()=>reconcilePendingDeposit({bridge,secretBridge,key,skey,held,setHeld,nid});

    const refresh=async()=>{
     ui({t:'stage',id:'balance',state:'active'});
     try{
      const notes=secretBridge.load(skey+'-notes');
      let scanState=null;
      if(tree){const sv=scanSaved();scanState=identity.watch_only?{vk:identity.vk||identity.ivk,high_water:sv.high_water,unresolved:sv.unresolved}:{scheme:'split-v1',master:identity.master,high_water:sv.high_water,unresolved:sv.unresolved,payees:secretBridge.load(skey+'-payees')||[],sent:secretBridge.load(skey+'-sentlog')||{}};}
      balance=await scanBalance(bridge,data.config,identity,[notes?.input,notes?.change,...storedWithdrawChanges(secretBridge,skey)].filter(Boolean),scanState);
      if(scanState?.after?.history){lastHistory=scanState.after.history;secretBridge.store(skey+'-history',lastHistory);}
      if(scanState?.after)secretBridge.store(skey+'-scan',{high_water:Math.max(scanState.after.high_water||0,scanSaved().high_water||0),unresolved:scanState.after.unresolved||[]});
      secretBridge.store(skey+'-balance-private',balance.private);
      ui({t:'stage',id:'balance',state:'done'});
     }catch(error){ui({t:'stage',id:'balance',state:'error',note:String(error)});throw error;}
    };

    if(data.step==='balance'){await refresh();outcome={refreshed:true};}
    else if(data.step==='plan'){
     // Propose the parts of a payment that no single note covers; nothing is saved as a journal until
     // the first part is sent, and nothing is sent here.
     const withdrawal=data.kind==='withdrawal',feeAmount=withdrawal?data.fees.withdrawal:data.fees.transfer;
     if(!amountOk(data.amount))throw Error('invalid amount');
     if(loadJournal())throw Error('An earlier split payment is unfinished; resume or discard it first');
     await guardPending();
     if(!balance)await refresh();
     const list=spendable();
     if(list.some(n=>n.value>=data.amount+feeAmount)){outcome={single:true,split:null};}
     else{
      const plan=planSplit({notes:list.map(n=>({id:nid(n),value:n.value})),amount:data.amount,fee:feeAmount});
      if(!plan)throw Error(`Max ${maxPayable(list.map(n=>n.value),feeAmount)}`);
      const id=Array.from(crypto.getRandomValues(new Uint8Array(8)),b=>b.toString(16).padStart(2,'0')).join('');
      const j=newJournal({id,kind:withdrawal?'withdrawal':'payment',to:String(data.to||'').slice(0,64),plan});
      if(withdrawal)j.destination=data.destination?{owner:data.destination.owner}:null;else j.recipient=data.recipient||null;
      secretBridge.store(SPLIT_PROPOSED,j);
      outcome={single:false,split:{...journalView(j),recipient:j.recipient||null,destination:j.destination||null}};
     }
    }
    else if(data.step==='split-status'){
     const j=loadJournal();
     if(!j)outcome={split:null};
     else{
      await refresh();
      const priv=balance.private||[];
      const spentNow=id=>priv.some(n=>nid(n)===id&&(n.status==='spent'||n.spent));
      reconcile(j,{spentNotes:new Set(j.parts.map(p=>p.note).filter(spentNow)),hasPendingSpend:!!secretBridge.load(skey+'-pending-spend')});
      saveJournal(j);
      outcome=journalDone(j)?{split:null}:{split:{...journalView(j),recipient:j.recipient||null,destination:j.destination||null,unknown_parts:unknownParts(j),settled_parts:settledParts(j)}};
     }
    }
    else if(data.step==='split-abandon'){
     const had=!!loadJournal();
     secretBridge.store(SPLIT_KEY,null);secretBridge.store(SPLIT_PROPOSED,null);
     outcome={abandoned:had};
    }
    else if(data.step==='identity'){
     outcome={owner:identity.owner,view_public:identity.view_public,xwing_public:identity.xwing_public,address:identity.address,fingerprint:identity.fingerprint,note_format:identity.note_format,stage:bridge.load(key+'-payment-complete')?4:bridge.load(key+'-deposit-submitted')?3:data.role==='recipient'?4:2};
    }else{
     const v={...data.config,connected:data.connected,view:identity.view,view_public:identity.view_public,change_key:identity.change_key,xwing_seed:identity.xwing_seed,xwing_public:identity.xwing_public};
     if(data.step==='deposit'){
      reconcileDeposit();
      if(!amountOk(data.amount))throw Error('invalid deposit amount');
      let depOwner=identity.owner;
      if(tree){
       // A fresh receiving address for every deposit (address 0 is the published one); the
       // counter is stored before the deposit is built so a retry never reuses an address.
       const d=Math.max(1,nextAddress(),(scanSaved().high_water||0)+1);
       secretBridge.store(skey+'-next-address',d+1);
       depOwner=JSON.parse(keys_owner_table_split(identity.master,splitPool,splitDom,d+1))[d];
      }
      Object.assign(v,{amount:data.amount,input:{owner:depOwner,value:data.amount,asset:assetId}});
      if(data.lane_id!==undefined)v.lane_id=data.lane_id;
      if(data.fees?.deposit_sponsor)v.deposit_sponsor=data.fees.deposit_sponsor;
      const built=JSON.parse(flow_deposit(JSON.stringify(v)));
      const depNotes={input:built.note};
      secretBridge.store(skey+'-notes',depNotes);
      let sig;
      if(built.fee_payer&&built.fee_payer!==data.connected){
       const signed=await signature({...bridge.directSponsored(built.message,built.fee_payer),kind:'deposit',value:built.value,source:built.source,commitment:built.commitment});
       const coRes=await fetch(data.relayer+'/cosign-deposit',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({message:signed.message,user_signature:signed.user_signature})});
       if(!coRes.ok){secretBridge.store(skey+'-notes',null);throw Error(`deposit sponsor refused (${coRes.status})`);}
       const co=await coRes.json();
       const txSig=base58(Uint8Array.from(co.signature.match(/../g),h=>parseInt(h,16)));
       bridge.store(key+'-deposit-pending',{sig:txSig,blockhash:built.blockhash??null,lastValidBlockHeight:built.last_valid_block_height??null});
       bridge.store(key+'-deposit-submitted',txSig);
       try{sig=bridge.submitSponsored(signed,co.signature,built.fee_payer,built.message);}catch(error){if(shouldClearDepositOnError(error))clearPendingDeposit();throw error;}
      }else{
       const signed=await signature({...bridge.direct(built.message),kind:'deposit',value:built.value,source:built.source,commitment:built.commitment});
       bridge.store(key+'-deposit-pending',{sig:signed.signature,blockhash:built.blockhash??null,lastValidBlockHeight:built.last_valid_block_height??null});
       bridge.store(key+'-deposit-submitted',signed.signature);
       try{sig=bridge.submitDirect(signed,built.message);}catch(error){if(shouldClearDepositOnError(error))clearPendingDeposit();throw error;}
      }
      if(!held().some(n=>nid(n)===nid(depNotes.input)))setHeld([...held(),depNotes.input]);
      clearPendingDeposit();
      try{fetch('warm-checkpoint',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'}).catch(()=>{});}catch{}
      let deposit_cu=null;
      try{const tx=bridge.balanceRpc('getTransaction',[sig,{encoding:'json',commitment:'finalized',maxSupportedTransactionVersion:1}]);deposit_cu=tx?.meta?.computeUnitsConsumed??null;}catch{}
      outcome={signature:sig,commitment:built.commitment,value:built.value,lane:built.lane,index:built.index,format:'v0',compute_units:deposit_cu};
     }else if(data.step==='scan'){
      await refresh();
      const note=pickReceivedNote(balance.private,mine);
      if(!note){secretBridge.store(skey+'-received',null);throw Error('No unspent received note in the complete Pool scan');}
      secretBridge.store(skey+'-received',note);outcome={value:note.value,commitment:note.commitment,status:note.status,scanned:true};
     }else{
      const selfSubmit=!!data.self_submit||!data.relayer;
      const koraSubmit=!selfSubmit&&data.relay_protocol==='kora';
      if(selfSubmit){bridge.relayerBase=null;bridge.rpcDestinationFallback=true;}
      const fee=selfSubmit?{amount:0,payout:'11111111111111111111111111111111'}:{amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;if(data.destination_pays)v.destination_pays_fee=true;
      // One part of an approved split plan: the note is the planned one, the amount is the planned amount.
      const startSplitPart=()=>{
       const sp=data.split;if(!sp)return;
       journal=loadJournal();
       if(!journal||journal.id!==sp.plan_id){
        const prop=secretBridge.load(SPLIT_PROPOSED);
        if(sp.index!==0||!prop||prop.id!==sp.plan_id)throw Error('split plan not found');
        journal=prop;
       }
       part=checkPart(journal,sp.index,data.amount,fee.amount);
       if(data.test_fail_part===sp.index+1)throw Error(`injected failure before split part ${sp.index+1}`);
      };
      const plannedNote=()=>{
       const n=spendable().find(x=>nid(x)===part.note);
       if(!n)throw Error('the planned note is no longer available; nothing was sent');
       return n;
      };
      if(data.step==='payment'){
       await guardPending();
       startSplitPart();
       const own=part?plannedNote():pick(data.amount+fee.amount);if(!own)throw Error('no private balance to send');
       if(!amountOk(data.amount)||data.amount+fee.amount>own.value)throw Error(`Max ${Math.max(0,own.value-fee.amount)}`);
       const nk=nkFor(own);
       const sk=authSecretFor();
       const fresh=JSON.parse(flow_notes_split((data.recipient||v.recipient_identity||identity).owner,own.value,data.amount,fee.amount,nk,own.salt,identity.ak,changeNkFor(nk,own.salt),assetId));
       Object.assign(v,{input:{...own,key:nk,auth_secret:sk},recipient:fresh.recipient,change:fresh.change});
       const rcp=data.recipient||v.recipient_identity||identity;
       v.recipient_view=rcp.view_public;v.recipient_xwing=rcp.xwing_public;v.recipient_address=rcp.address;
      }else if(data.step==='withdrawal'){
       const own=!!data.destination;
       if(own){await guardPending();startSplitPart();}
       const storedReceived=own?null:secretBridge.load(skey+'-received');
       const note=own?(part?plannedNote():pick(data.amount+fee.amount)):(storedReceived?filterSpendableNotes(secretBridge.load(skey+'-balance-private')||[],[storedReceived],mine).find(n=>nid(n)===nid(storedReceived))||null:null);
       if(!note)throw Error(own?'no private balance to send':'scan for the received note first');
       if(own){
        const dest=data.destination.owner;
        const vault=isNative?native_vault_address(d.pool):spl_vault_address(d.pool,d.mint);
        if(dest===vault)throw Error('Cannot send to the pool vault address');
        if(fee.amount>0&&dest===fee.payout)throw Error('Cannot send to the relayer fee address');
        // Read through the relayer, not the RPC provider (RELAYDEST.md); `bridge.destinationFacts` falls back to the RPC only on the user's opt-in.
        const facts=bridge.destinationFacts(dest);
        let before=0;
        if(isNative){
         if(facts.exists){
          if(facts.owner!=='11111111111111111111111111111111'||facts.executable||facts.data_len>0)
           throw Error('Recipient must be a plain SOL account (not a program or token account)');
          before=facts.lamports;
         }else{
          const rentMin=facts.rent_exempt_min_0;
          if(data.amount*unit<rentMin)throw Error(`Empty account requires at least ${(rentMin/1e9).toFixed(6)} SOL for rent`);
         }
        }else{
         if(!facts.exists||facts.owner!==d.token_program||facts.data_len===0)throw Error('Recipient must be an initialized SPL token account');
         if(facts.data_len!==165||!facts.token||facts.token.mint!==d.mint)throw Error('Recipient SPL token account mint mismatch');
         before=facts.token.amount;
        }
        Object.assign(v,{destination:dest,destination_owner:dest,balance_before:before,unit});
       }
       if(!amountOk(data.amount)||data.amount+fee.amount>note.value)throw Error(`Max ${Math.max(0,note.value-fee.amount)}`);
       const changeValue=note.value-data.amount-fee.amount;
       // Faerie Gold V2-PIN-5 (Option D1 + Option B3): change_salt is derived via Block 29 squeeze (DOMAIN_CHANGE_SALT) from derive_nullifier_state_24(nk, note.salt);
       // keyed per input note (commit a323335c43d) so retries reuse the same change note.
       const wnk=nkFor(note);
       const wsk=authSecretFor();
       const change=withdrawChangeFor(secretBridge,skey,note,changeValue,()=>JSON.parse(flow_change_split(changeValue,wnk,note.salt,identity.ak,changeNkFor(wnk,note.salt),assetId)));
       Object.assign(v,{input:{...note,key:wnk,auth_secret:wsk},recipient:note,change,withdrawal:true,amount:data.amount});
      }else throw Error('unknown step');

      postMessage({phase:'proving'});ui({t:'stage',id:'prove',state:'active'});
      const relay=data.relayer;
      // Overlap relayer Stage 1 (staging-account funding) with STARK proving.
      const prepareP=(relay&&!selfSubmit&&!koraSubmit)
       ? fetch(relay+'/prepare',{method:'POST',headers:{'Content-Type':'application/json'},body:'{}'})
          .then(r=>r.ok?r.json():null)
          .then(j=>j&&typeof j.session_id==='string'?j.session_id:null)
          .catch(()=>null)
       : Promise.resolve(null);
      const proofStart=performance.now();
      const targetThreads=pickProverThreads(data.threads,data.force_single);
      let prover_mode='single-fallback',prover_threads=1,phase_ms=null;
      // Expiry slot (client R12): the confirmed slot read now plus the window; see expiry.js.
      v.expiry_slot=expirySlot({currentSlot:()=>bridge.currentSlot(),windowSlots:data.expiry_window}).expiry_slot;
      const cfgJson=JSON.stringify(v);
      if(targetThreads>1){
       let pool=null;
       try{pool=await createSabPool(targetThreads);}catch{pool=null;}
       if(pool){
        ({payment,times:phase_ms}=withSabPool(pool,()=>new BrowserPayment(cfgJson,true)));
        prover_mode='sab-mt';prover_threads=targetThreads;
       }else{
        payment=new BrowserPayment(cfgJson,false);
       }
      }else{
       payment=new BrowserPayment(cfgJson,false);
      }
      const proof_seconds=(performance.now()-proofStart)/1000;
      const proof_bytes=payment.proof_len(),attempt=payment.attempt();
      ui({t:'stage',id:'prove',state:'done',seconds:proof_seconds});

      const body=payment.body(),stageOf={fund:'upload',upload:'upload',verify:'verify',close:'settle'};
      ui({t:'stage',id:'request',state:'active'});
      // Reserve the input note before anything leaves the device; cleared only when the outcome
      // is known (settled, or a definite refusal), so a second click cannot pay again.
      const pendingRec={owner:v.input.owner,salt:v.input.salt,t:Date.now(),id:null};
      if(part){markSubmitted(journal,data.split.index);saveJournal(journal);secretBridge.store(SPLIT_PROPOSED,null);}
      secretBridge.store(skey+'-pending-spend',pendingRec);
      let sessionId=null,submit_ms=0,poll_ms=0,lastStatus=null,verifyTx=null,selfMeta=null;
      const waitTx=(sig,wantMeta=false)=>{
       const dl=performance.now()+120000;
       while(performance.now()<dl){
        const r=bridge.selfSubmitRpc('getSignatureStatuses',[[sig],{searchTransactionHistory:true}]).value[0];
        if(r&&r.err!==null)throw Error(`tx ${sig} failed: ${JSON.stringify(r.err)}`);
        if(r&&(r.confirmationStatus==='confirmed'||r.confirmationStatus==='finalized')){
         if(!wantMeta)return {sig,slot:r.slot??null,cu:null};
         for(let k=0;k<20;k++){const tx=bridge.selfSubmitRpc('getTransaction',[sig,{encoding:'json',commitment:'confirmed',maxSupportedTransactionVersion:(data.tx_version||1)}]);if(tx)return {sig,slot:tx.slot??r.slot??null,cu:tx.meta?.computeUnitsConsumed??null};}
         return {sig,slot:r.slot??null,cu:null};
        }
        const end=performance.now()+300;while(performance.now()<end){}
       }
       throw Error('tx confirm timeout '+sig);
      };
      if(selfSubmit){
       const tSubmit=performance.now();
       const fundingPayer=data.funding_payer||data.connected;
       const ssBytes=new Uint8Array(32);crypto.getRandomValues(ssBytes);const sessionSeedHex=hex(ssBytes);
       const srBytes=new Uint8Array(16);crypto.getRandomValues(srBytes);const seedStr=hex(srBytes);
       const regV2Pda=self_submit_registry_v2_pda(d.registry_program,d.pool,d.mint);
       const regV2Info=bridge.selfSubmitRpc('getAccountInfo',[regV2Pda,{encoding:'base64',commitment:'confirmed'}]).value;
       const useRegV1=!regV2Info;
       const stJson=self_submit_init(body,JSON.stringify(d),sessionSeedHex,seedStr,useRegV1);
       const st=JSON.parse(stJson);
       const proofRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.blob_len]));
       const vcheckRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.vcheck_len]));
       const markerRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[48]));
       const acctRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[0]));
       const needLamports=proofRent+vcheckRent+markerRent+acctRent+200000;
       const bhFund=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
       const fundMsg=transferMessage(fundingPayer,st.session_pk,needLamports,bhFund);
       const fundMsgHex=hex(fundMsg);
       const signedFund=await signature({kind:'self-submit-fund',connected:data.connected,funding_payer:fundingPayer,lamports:needLamports,session_pk:st.session_pk,message:fundMsgHex,format:'v0'});
       const fundSig=bridge.submitSelfFund(signedFund,fundMsgHex,fundingPayer);
       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});
       let openSig=null,closeSig=null,sweepSig=null,uploadSigs=[];
       try{
        const bhOpen=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
        const openBuilt=JSON.parse(self_submit_build_open(body,stJson,sessionSeedHex,bhOpen,BigInt(proofRent),BigInt(vcheckRent)));
        bridge.selfSubmitRpc('sendTransaction',[openBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);
        waitTx(openBuilt.sig);openSig=openBuilt.sig;
        ui({t:'plan',id:'upload',add:st.chunk_count,bytes:st.blob_len});
        const done=Array(st.chunk_count).fill(null);
        for(let round=0;round<4;round++){
         const pend=[];for(let i=0;i<st.chunk_count;i++)if(!done[i])pend.push(i);
         if(!pend.length)break;
         const bhUp=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
         const sent=[];
         for(const i of pend){
          const ch=JSON.parse(self_submit_build_chunk(body,stJson,sessionSeedHex,bhUp,i));
          try{bridge.selfSubmitRpc('sendTransaction',[ch.wire_b64,{encoding:'base64',skipPreflight:true,maxRetries:5}]);sent.push({i,sig:ch.sig});}catch{}
         }
         const dl=performance.now()+30000;let inflight=sent;
         while(inflight.length&&performance.now()<dl){
          const rows=bridge.selfSubmitRpc('getSignatureStatuses',[inflight.map(x=>x.sig),{searchTransactionHistory:true}]).value;
          const next=[];
          for(let k=0;k<inflight.length;k++){
           const row=rows[k];
           if(row&&row.err===null&&(row.confirmationStatus==='confirmed'||row.confirmationStatus==='finalized')){done[inflight[k].i]=inflight[k].sig;ui({t:'tx',id:'upload',sig:inflight[k].sig,state:'confirmed'});}
           else if(!row||row.err===null)next.push(inflight[k]);
          }
          inflight=next;
          if(inflight.length){const end=performance.now()+300;while(performance.now()<end){}}
         }
        }
        if(done.some(x=>!x))throw Error('self-submit upload incomplete');
        uploadSigs=done;
        const bhSettle=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
        const setBuilt=JSON.parse(self_submit_build_settle(body,stJson,sessionSeedHex,bhSettle));
        bridge.selfSubmitRpc('sendTransaction',[setBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);
        const vres=waitTx(setBuilt.sig,true);
        verifyTx={stage:'verify',sig:vres.sig,cu:vres.cu,slot:vres.slot};
        ui({t:'tx',id:'verify',sig:vres.sig,state:'confirmed'});
       }finally{
        try{
         if(openSig){
          const bhCl=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
          const clBuilt=JSON.parse(self_submit_build_close(body,stJson,sessionSeedHex,bhCl,true,true));
          if(!clBuilt.noop){bridge.selfSubmitRpc('sendTransaction',[clBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);waitTx(clBuilt.sig);closeSig=clBuilt.sig;}
         }
         const rem=Number(bridge.selfSubmitRpc('getBalance',[st.session_pk,{commitment:'confirmed'}]).value||0);
         if(rem>5000){
          const bhSw=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
          const swBuilt=JSON.parse(self_submit_build_sweep(body,stJson,sessionSeedHex,bhSw,fundingPayer,BigInt(rem-5000)));
          bridge.selfSubmitRpc('sendTransaction',[swBuilt.wire_b64,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}]);waitTx(swBuilt.sig);sweepSig=swBuilt.sig;
         }
        }catch{}
       }
       submit_ms=Math.round(performance.now()-tSubmit);
       selfMeta={self_submitted:true,destination_pays:!!data.destination_pays,funding_payer:fundingPayer,session_payer:st.session_pk,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk,fund_sig:fundSig,open_sig:openSig,upload_count:uploadSigs.length,close_sig:closeSig,sweep_sig:sweepSig};
      }else if(koraSubmit){
       const tSubmit=performance.now();
       const koraRpc=async(method,params)=>{
        const resp=await fetch(relay,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})});
        if(!resp.ok)throw Error(`Kora HTTP ${resp.status}`);
        const j=await resp.json();
        if(j.error)throw Error(`Kora ${method}: ${j.error.message||JSON.stringify(j.error)}`);
        return j.result;
       };
       const koraSigner=data.kora_signer||(await koraRpc('getPayerSigner',{})).signer_address;
       const srBytes=new Uint8Array(16);crypto.getRandomValues(srBytes);const seedStr=hex(srBytes);
       const regV2Pda=self_submit_registry_v2_pda(d.registry_program,d.pool,d.mint);
       const regV2Info=bridge.selfSubmitRpc('getAccountInfo',[regV2Pda,{encoding:'base64',commitment:'confirmed'}]).value;
       const useRegV1=!regV2Info;
       const stJson=kora_init(body,JSON.stringify(d),koraSigner,seedStr,useRegV1);
       const st=JSON.parse(stJson);
       if(data.relay_paid_gateway){
        const sr=await fetch(relay+'/aspis/session',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({request_b64:st.request_b64,seed:seedStr,payer:koraSigner,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk})});
        if(!sr.ok)throw Error(`Kora session rejected (${sr.status}): ${await sr.text()}`);
       }
       const proofRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.blob_len]));
       const vcheckRent=Number(bridge.selfSubmitRpc('getMinimumBalanceForRentExemption',[st.vcheck_len]));
       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});
       let openSig=null,closeSig=null,uploadSigs=[];
       try{
        const bhOpen=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
        const openBuilt=JSON.parse(kora_build_open(body,stJson,bhOpen,BigInt(proofRent),BigInt(vcheckRent)));
        const openRes=await koraRpc('signAndSendTransaction',{transaction:openBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});
        openSig=openRes.signature;waitTx(openSig);
        ui({t:'plan',id:'upload',add:st.chunk_count,bytes:st.blob_len});
        const done=Array(st.chunk_count).fill(null);
        let useSignOnly=true;
        for(let round=0;round<4;round++){
         const pend=[];for(let i=0;i<st.chunk_count;i++)if(!done[i])pend.push(i);
         if(!pend.length)break;
         const bhUp=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
         const wires=pend.map(i=>({i,wire_b64:JSON.parse(kora_build_chunk(body,stJson,bhUp,i)).wire_b64}));
         if(useSignOnly){
          const signed=[];
          for(let g=0;g<wires.length;g+=6){
           const slice=wires.slice(g,g+6);
           const res=await Promise.all(slice.map(w=>koraRpc('signTransaction',{transaction:w.wire_b64,signer_key:koraSigner}).then(r=>({i:w.i,ok:true,signed:r.signed_transaction})).catch(e=>({i:w.i,ok:false,err:e}))));
           signed.push(...res);
          }
          if(signed.every(x=>!x.ok)){useSignOnly=false;}
          else{
           const sent=[];
           for(const x of signed){
            if(!x.ok)continue;
            try{const sig=bridge.selfSubmitRpc('sendTransaction',[x.signed,{encoding:'base64',skipPreflight:true,maxRetries:5}]);if(typeof sig==='string')sent.push({i:x.i,sig});}catch{}
           }
           const dl=performance.now()+30000;let inflight=sent;
           while(inflight.length&&performance.now()<dl){
            const rows=bridge.selfSubmitRpc('getSignatureStatuses',[inflight.map(x=>x.sig),{searchTransactionHistory:true}]).value;
            const next=[];
            for(let k=0;k<inflight.length;k++){
             const row=rows[k];
             if(row&&row.err===null&&(row.confirmationStatus==='confirmed'||row.confirmationStatus==='finalized')){done[inflight[k].i]=inflight[k].sig;ui({t:'tx',id:'upload',sig:inflight[k].sig,state:'confirmed'});}
             else if(!row||row.err===null)next.push(inflight[k]);
            }
            inflight=next;
            if(inflight.length){const end=performance.now()+250;while(performance.now()<end){}}
           }
          }
         }
         if(!useSignOnly){
          const pend2=wires.filter(w=>!done[w.i]);
          for(let g=0;g<pend2.length;g+=4){
           const slice=pend2.slice(g,g+4);
           const res=await Promise.all(slice.map(w=>koraRpc('signAndSendTransaction',{transaction:w.wire_b64,signer_key:koraSigner,respond_after:'confirmed'}).then(r=>({i:w.i,sig:r.signature})).catch(()=>null)));
           for(const r of res){if(r&&r.sig){done[r.i]=r.sig;ui({t:'tx',id:'upload',sig:r.sig,state:'confirmed'});}}
          }
         }
        }
        if(done.some(x=>!x))throw Error('Kora upload incomplete');
        uploadSigs=done;
        const bhSettle=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
        const setBuilt=JSON.parse(kora_build_settle(body,stJson,bhSettle));
        const setRes=await koraRpc('signAndSendTransaction',{transaction:setBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});
        const vres=waitTx(setRes.signature,true);
        verifyTx={stage:'verify',sig:vres.sig,cu:vres.cu,slot:vres.slot};
        ui({t:'tx',id:'verify',sig:vres.sig,state:'confirmed'});
       }finally{
        try{
         if(openSig){
          const bhCl=bridge.selfSubmitRpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
          const clBuilt=JSON.parse(kora_build_close(body,stJson,bhCl,true,true));
          if(!clBuilt.noop){const clRes=await koraRpc('signAndSendTransaction',{transaction:clBuilt.wire_b64,signer_key:koraSigner,respond_after:'confirmed'});closeSig=clRes.signature;}
         }
        }catch{}
       }
       submit_ms=Math.round(performance.now()-tSubmit);
       selfMeta={kora_submitted:true,kora_relayer:relay,kora_signer:koraSigner,proof_pk:st.proof_pk,vcheck_pk:st.vcheck_pk,open_sig:openSig,upload_count:uploadSigs.length,close_sig:closeSig};
      }else{
       sessionId=await prepareP;
       const tSubmit=performance.now();
       const sub=await fetch(relay+'/submit/async'+(sessionId?`?session=${encodeURIComponent(sessionId)}`:''),{method:'POST',headers:{'Content-Type':'application/octet-stream'},body}).catch(()=>{throw Error('Outcome unknown; do not resend');});
       if(sub.status===409){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}
       if(sub.status===429){secretBridge.store(skey+'-pending-spend',null);throw Error('Too many payments right now; nothing was sent. Try again shortly');}
       if(!sub.ok)throw Error(`Outcome unknown (${sub.status}); do not resend`);
       const subJson=await sub.json().catch(()=>{throw Error('Outcome unknown; do not resend');});
       const id=subJson?.id;if(!id)throw Error('Outcome unknown; do not resend');
       submit_ms=Math.round(performance.now()-tSubmit);
       secretBridge.store(skey+'-pending-spend',{...pendingRec,id});
       ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});
       // Defect D5: bounded, r.ok-checked status polling so 404/non-JSON/stalls never crash or hold Web Lock.
       const tPoll=performance.now();
       const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;
       const polled=await pollRelayerStatus(relay,id,{
        timeoutMs:pollTimeoutMs,
        intervalMs:50,
        longPollMs:10_000,
        onPlan:p=>ui({t:'plan',...p}),
        onTx:t=>ui({t:'tx',...t}),
       });
       const outcomeName=polled.outcomeName;lastStatus=polled.lastStatus;
       poll_ms=Math.round(performance.now()-tPoll);
       if(outcomeName==='reprove'){secretBridge.store(skey+'-pending-spend',null);throw Error('Try again');}
       if(outcomeName==='already_spent'){secretBridge.store(skey+'-pending-spend',null);throw Error('Note already spent');}
       if(outcomeName!=='settled')throw Error('Outcome unknown; do not resend');
       verifyTx=(lastStatus?.txs||[]).find(t=>t.stage==='verify');
      }
      secretBridge.store(skey+'-pending-spend',null);
      const tSettle=performance.now();
      const settleDeadline=performance.now()+(v.withdrawal?20_000:6_000);
      let settled;
      bridge.settleConfirmed=true;
      try{
       while(true){
        try{
         settled=JSON.parse(payment.settle());
         break;
        }catch(err){
         const msg=String(err||'');
         const lag=/nullifier marker missing|output lane root or index mismatch|destination balance delta mismatch/.test(msg);
         if(lag&&performance.now()<settleDeadline){
          await new Promise(r=>setTimeout(r,150));
          continue;
         }
         throw err;
        }
       }
      }finally{
       bridge.settleConfirmed=false;
      }
      const settle_ms=Math.round(performance.now()-tSettle);
      // Defect D3: NEVER put change_salt or any secret opening/key into outcome, window globals, or receipts!
      // Expose only public settlement fields (including public change_commitment).
      outcome={
       settlement:settled.settlement,
       proof_seconds,
       proof_bytes,
       attempt,
       prover_mode,
       prover_threads,
       phase_ms,
       closed:settled.closed,
       verify_cu:verifyTx?.cu??lastStatus?.verify_cu??null,
       verify_sig:verifyTx?.sig??null,
       ...(selfMeta||{}),
       profile:{
        prove_ms:Math.round(proof_seconds*1000),
        submit_ms,
        poll_ms,
        settle_ms,
        overlapped_prepare:!!sessionId,
       },
      };
      ui({t:'stage',id:'settle',state:'done'});
      if(data.step==='payment'||data.destination)spendHeld(stripSpendingKey(v.input),stripSpendingKey(v.change));
      if(part){markSettled(journal,data.split.index);saveJournal(journal);outcome.split={index:data.split.index,of:journal.parts.length,remaining:remainingAmount(journal)};}
      if(v.withdrawal)settleWithdrawChange(secretBridge,skey,v.input);
      if(data.step==='payment'){bridge.store(key+'-payment-complete',true);if(tree&&v.input?.commitment&&v.recipient_address){const sl=secretBridge.load(skey+'-sentlog')||{};sl[v.input.commitment]=v.recipient_address;secretBridge.store(skey+'-sentlog',sl);}}
      // Update cached private/display balance in place instead of blocking on a full chain rescan
      // (skip for self-transfers where the recipient note also belongs to this wallet).
      const isSelfTransfer=data.step==='payment'&&((data.recipient?.owner||v.recipient_identity?.owner||identity.owner)===identity.owner);
      const prevPriv=secretBridge.load(skey+'-balance-private');
      if(!isSelfTransfer&&Array.isArray(prevPriv)){
       const spentId=nid(v.input);
       const nextPriv=prevPriv.map(n=>(nid(n)===spentId||(n.owner===v.input.owner&&n.salt===v.input.salt))?{...n,status:'spent',spent:true}:n);
       if(v.change&&v.change.value>0){
        const chgCm=settled.settlement?.change_commitment??v.change.commitment??null;
        if(!chgCm||!nextPriv.some(n=>n.commitment===chgCm)){
         nextPriv.push({
          owner:v.change.owner,
          salt:v.change.salt,
          value:v.change.value,
          asset:v.change.asset??assetId,
          commitment:chgCm,
          status:'unspent',
          spent:false,
         });
        }
       }
       secretBridge.store(skey+'-balance-private',nextPriv);
       const displayNotes=nextPriv.map(n=>{const {key:_k,owner:_o,salt:_s,nullifier:_nf,...rest}=n;return rest;});
       const sumByAsset=new Map();
       for(const n of nextPriv){
        if(n.status==='unspent'&&!n.spent&&n.value>0){
         const a=Number(n.asset??assetId);
         sumByAsset.set(a,(sumByAsset.get(a)||0n)+BigInt(n.value));
        }
       }
       const totals=Array.from(sumByAsset.entries()).sort((a,b)=>a[0]-b[0]).map(([asset,val])=>({asset,value:val.toString()}));
       balance={
        display:{totals,notes:displayNotes,warnings:[]},
        private:nextPriv,
        scan_seconds:0,
        rpc_calls:[],
        through_slot:verifyTx?.slot??null,
        cursor:null,
       };
      }
     }
    }
    if(!balance&&data.step!=='identity'){try{await refresh();}catch(error){balance_error=String(error);}}
   }catch(error){try{revertSplitPart();}catch{}outcome={error:String(error),adapter_error:bridge.error};}finally{payment?.free();}
   const {metrics}=bridge.finish();
   const step_seconds=(performance.now()-start)/1000;
   const publicOutcome={
    ...outcome,
    ledger:metrics.ledger,
    provider_signatures:metrics.provider_signatures,
    transactions_sent:metrics.transactions_sent,
    rpc_call_methods:metrics.calls.map(c=>c.method||c.op),
    step_seconds,
   };
   // V2-PIN-5R4 receipt minimisation: omit secrets, linking identifiers, attempt index,
   // and all proving/step durations from anything sent off-device (keep them in local UI/logs only).
   const receiptOutcome={
    ok:!publicOutcome.error,
    error:publicOutcome.error||null,
    proof_bytes:publicOutcome.proof_bytes??null,
    verify_cu:publicOutcome.verify_cu??null,
    compute_units:publicOutcome.compute_units??null,
    provider_signatures:publicOutcome.provider_signatures,
    transactions_sent:publicOutcome.transactions_sent,
    ledger:publicOutcome.ledger,
   };
   // Scan and balance steps send no receipt at all: whether a note was found, and the amount
   // text of note-dependent errors, would otherwise leave the device. Errors are reduced to a
   // fixed word so no balance-dependent text is sent.
   if(!['scan','balance'].includes(data.step)){
    receiptOutcome.error=receiptOutcome.error?'failed':null;
    // The planning steps of payment splitting send nothing, so they leave no receipt either.
    if(!SPLIT_STEPS.includes(data.step)){
     const retained=await fetch('flow-receipt',{
      method:'POST',
      headers:{'Content-Type':'application/json'},
      body:JSON.stringify({run:data.run,role:data.role,step:data.step,outcome:receiptOutcome,journal:''}),
     });
     if(!retained.ok&&retained.status!==404)throw Error('receipt retention failed; retain browser profile');
    }
   }
   postMessage({...publicOutcome,history:lastHistory||undefined,balance:balance?{...balance.display,scan_seconds:balance.scan_seconds,rpc_calls:balance.rpc_calls,through_slot:balance.through_slot,cursor:balance.cursor}:undefined,balance_error});
  });
 }catch(error){postMessage({error:String(error)});}
}
