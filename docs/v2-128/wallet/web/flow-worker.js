import init,{native_vault_address,spl_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes,flow_change,flow_deposit,opfs_seal,opfs_open,BrowserPayment} from './pkg/v2_browser_wallet.js';
import {scanBalance} from './balance.js';
import {filterSpendableNotes,heldAfterSpend,pickReceivedNote,pickSpendableNote,withdrawChangeFor,settleWithdrawChange,storedWithdrawChanges} from './dupnf.js';
import {createRpcBridge} from './rpc_bridge.js';
import {base58} from './ordinary.js';
import {pollRelayerStatus,DEFAULT_POLL_TIMEOUT_MS} from './relayer-poll.js';

let approve;
const amountOk=n=>Number.isSafeInteger(n)&&n>=1&&n<2**30;
const ui=e=>{try{postMessage({ui:e});}catch{}};
const NATIVE_MINTS=new Set(['7ZQeDPznstdEYyPSnJAcZ8euB6jPoPFKMmsQFQXZyYZd','11111111111111111111111111111111','So11111111111111111111111111111111111111112']);
const isNativeMint=m=>!m||NATIVE_MINTS.has(m);

function decodeTokenAccount(b64){
 const raw=Uint8Array.from(atob(b64),c=>c.charCodeAt(0));
 if(raw.length!==165)return null;
 const mint=base58(raw.subarray(0,32));
 const owner=base58(raw.subarray(32,64));
 let amt=0n;for(let i=7;i>=0;i--)amt=(amt<<8n)|BigInt(raw[64+i]);
 return {mint,owner,amount:Number(amt)};
}

function stripSpendingKey(obj){
 if(!obj||typeof obj!=='object')return obj;
 if(Array.isArray(obj))return obj.map(stripSpendingKey);
 const out={};
 for(const [k,v] of Object.entries(obj)){
  if(k==='key')continue;
  out[k]=stripSpendingKey(v);
 }
 return out;
}

export async function handleFlow(data){
 if(data.op==='signed-approval'){approve?.(data);return;}
 try{
  postMessage({phase:'initializing'});await init();if(!navigator.locks)throw Error('exclusive Web Lock unavailable');
  await navigator.locks.request('aspis-v2-rpc-bridge',{ifAvailable:true},async lock=>{
   if(!lock)throw Error('another tab holds the device ledger lock');
   const identity=data.identity;
   const secretBox=identity?.change_key?{
    seal:(k,pt)=>opfs_seal(identity.change_key,k,pt),
    open:(k,ct)=>opfs_open(identity.change_key,k,ct),
   }:null;
   const bridge=await createRpcBridge(data.endpoint,{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash},data.connected,`v2-${data.run}-${data.step}`,ui,secretBox);
   globalThis.demoRpcBridge=bridge;
   let outcome,payment,balance,balance_error;
   const start=performance.now(),d=data.config.deployment;
   const isNative=isNativeMint(d.mint);
   const assetId=Number(d.asset_id??(isNative?1:77));
   const unit=Number(d.unit??(isNative?1_000_000:1_000));
   const key=`v2-${data.run}-${d.pool_account}`;
   const signature=async approval=>{const answer=await new Promise(resolve=>{approve=resolve;postMessage({approval});});approve=null;if(answer.error)throw Error(answer.error);return answer;};
   try{
    if(!identity?.change_key||!identity?.owner)throw Error('identity unavailable');
    const skey=`${key}-${identity.owner.slice(0,16)}`;
    const secretBridge={
     load:k=>bridge.loadSecret(k),
     store:(k,val)=>bridge.storeSecret(k,stripSpendingKey(val)),
    };
    const nid=n=>n.commitment??JSON.stringify(n);
    const held=()=>{let h=secretBridge.load(skey+'-held');if(!h){const o=secretBridge.load(skey+'-own');h=o&&o.value>0?[o]:[];}return h;};
    const setHeld=h=>{const clean=stripSpendingKey(h);secretBridge.store(skey+'-held',clean);secretBridge.store(skey+'-own',clean.slice().sort((a,b)=>b.value-a.value)[0]||null);};
    const pick=()=>pickSpendableNote(secretBridge.load(skey+'-balance-private')||[],held(),identity.owner);
    const spendHeld=(spent,change)=>setHeld(heldAfterSpend(held(),spent,change));

    const reconcileDeposit=()=>{
     const sig=bridge.load(key+'-deposit-submitted');if(!sig)return;
     const st=bridge.balanceRpc('getSignatureStatuses',[[sig],{searchTransactionHistory:true}]).value[0];
     const notes=secretBridge.load(skey+'-notes');
     if(!st)throw Error('previous shield not yet confirmed; wait and retry');
     if(st.err===null&&st.confirmationStatus!=='finalized')throw Error('previous shield not yet finalized; wait and retry');
     if(st.err===null&&notes&&secretBridge.load(skey+'-held')&&!held().some(n=>nid(n)===nid(notes.input)))setHeld([...held(),notes.input]);
     bridge.store(key+'-deposit-submitted',null);secretBridge.store(skey+'-notes',null);
    };

    const refresh=async()=>{
     ui({t:'stage',id:'balance',state:'active'});
     try{
      const notes=secretBridge.load(skey+'-notes');
      balance=await scanBalance(bridge,data.config,identity,[notes?.input,notes?.change,...storedWithdrawChanges(secretBridge,skey)].filter(Boolean));
      secretBridge.store(skey+'-balance-private',balance.private);
      ui({t:'stage',id:'balance',state:'done'});
     }catch(error){ui({t:'stage',id:'balance',state:'error',note:String(error)});throw error;}
    };

    if(data.step==='balance'){await refresh();outcome={refreshed:true};}
    else if(data.step==='identity'){
     outcome={owner:identity.owner,view_public:identity.view_public,xwing_public:identity.xwing_public,address:identity.address,fingerprint:identity.fingerprint,note_format:identity.note_format,stage:bridge.load(key+'-payment-complete')?4:bridge.load(key+'-deposit-submitted')?3:data.role==='recipient'?4:2};
    }else{
     const v={...data.config,connected:data.connected,view:identity.view,view_public:identity.view_public,change_key:identity.change_key,xwing_seed:identity.xwing_seed,xwing_public:identity.xwing_public};
     if(data.step==='deposit'){
      reconcileDeposit();
      let notes=secretBridge.load(skey+'-notes');
      if(!amountOk(data.amount))throw Error('invalid deposit amount');
      if(notes&&notes.input?.value!==data.amount)notes=null;
      if(!notes){notes=JSON.parse(flow_notes((data.recipient||v.recipient_identity||identity).owner,data.amount,data.amount,0,identity.key,identity.owner,assetId));secretBridge.store(skey+'-notes',notes);}
      Object.assign(v,notes);
      if(data.fees?.deposit_sponsor)v.deposit_sponsor=data.fees.deposit_sponsor;
      const built=JSON.parse(flow_deposit(JSON.stringify(v)));
      let sig;
      if(built.fee_payer&&built.fee_payer!==data.connected){
       const signed=await signature({...bridge.directSponsored(built.message,built.fee_payer),kind:'deposit',value:built.value,source:built.source,commitment:built.commitment});
       const coRes=await fetch(data.relayer+'/cosign-deposit',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({message:signed.message,user_signature:signed.user_signature})});
       if(!coRes.ok)throw Error(`deposit sponsor refused (${coRes.status})`);
       const co=await coRes.json();
       const txSig=base58(Uint8Array.from(co.signature.match(/../g),h=>parseInt(h,16)));
       bridge.store(key+'-deposit-submitted',txSig);
       try{sig=bridge.submitSponsored(signed,co.signature,built.fee_payer,built.message);}catch(error){if(/simulation rejected/.test(String(error)))bridge.store(key+'-deposit-submitted',null);throw error;}
      }else{
       const signed=await signature({...bridge.direct(built.message),kind:'deposit',value:built.value,source:built.source,commitment:built.commitment});
       bridge.store(key+'-deposit-submitted',signed.signature);
       try{sig=bridge.submitDirect(signed,built.message);}catch(error){if(/simulation rejected/.test(String(error)))bridge.store(key+'-deposit-submitted',null);throw error;}
      }
      if(!held().some(n=>nid(n)===nid(notes.input)))setHeld([...held(),notes.input]);
      bridge.store(key+'-deposit-submitted',null);secretBridge.store(skey+'-notes',null);
      let deposit_cu=null;
      try{const tx=bridge.balanceRpc('getTransaction',[sig,{encoding:'json',commitment:'finalized',maxSupportedTransactionVersion:1}]);deposit_cu=tx?.meta?.computeUnitsConsumed??null;}catch{}
      outcome={signature:sig,commitment:built.commitment,value:built.value,format:'v0',compute_units:deposit_cu};
     }else if(data.step==='scan'){
      await refresh();
      const note=pickReceivedNote(balance.private,identity.owner);
      if(!note){secretBridge.store(skey+'-received',null);throw Error('No unspent received note in the complete Pool scan');}
      secretBridge.store(skey+'-received',note);outcome={value:note.value,commitment:note.commitment,status:note.status,scanned:true};
     }else{
      const fee={amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;
      if(data.step==='payment'){
       const own=pick();if(!own)throw Error('no private balance to send');
       if(!amountOk(data.amount)||data.amount+fee.amount>own.value)throw Error(`Max ${Math.max(0,own.value-fee.amount)}`);
       const fresh=JSON.parse(flow_notes((data.recipient||v.recipient_identity||identity).owner,own.value,data.amount,fee.amount,identity.key,identity.owner,assetId));
       Object.assign(v,{input:{...own,key:identity.key},recipient:fresh.recipient,change:fresh.change});
       const rcp=data.recipient||v.recipient_identity||identity;
       v.recipient_view=rcp.view_public;v.recipient_xwing=rcp.xwing_public;v.recipient_address=rcp.address;
      }else if(data.step==='withdrawal'){
       const own=!!data.destination;
       const storedReceived=own?null:secretBridge.load(skey+'-received');
       const note=own?pick():(storedReceived?filterSpendableNotes(secretBridge.load(skey+'-balance-private')||[],[storedReceived],identity.owner).find(n=>nid(n)===nid(storedReceived))||null:null);
       if(!note)throw Error(own?'no private balance to send':'scan for the received note first');
       if(own){
        const dest=data.destination.owner;
        const vault=isNative?native_vault_address(d.pool):spl_vault_address(d.pool,d.mint);
        if(dest===vault)throw Error('Cannot send to the pool vault address');
        if(fee.amount>0&&dest===fee.payout)throw Error('Cannot send to the relayer fee address');
        const info=bridge.balanceRpc('getAccountInfo',[dest,{encoding:'base64',commitment:'finalized'}]).value;
        let before=0;
        if(isNative){
         if(info){
          if(info.owner!=='11111111111111111111111111111111'||info.executable||(info.data&&info.data[0]&&info.data[0].length>0))
           throw Error('Recipient must be a plain SOL account (not a program or token account)');
          before=Number(info.lamports);
         }else{
          const rentMin=bridge.balanceRpc('getMinimumBalanceForRentExemption',[0]);
          if(data.amount*unit<rentMin)throw Error(`Empty account requires at least ${(rentMin/1e9).toFixed(6)} SOL for rent`);
         }
        }else{
         if(!info||info.owner!==d.token_program||!info.data?.[0])throw Error('Recipient must be an initialized SPL token account');
         const parsed=decodeTokenAccount(info.data[0]);
         if(!parsed||parsed.mint!==d.mint)throw Error('Recipient SPL token account mint mismatch');
         before=parsed.amount;
        }
        Object.assign(v,{destination:dest,destination_owner:dest,balance_before:before,unit});
       }
       if(!amountOk(data.amount)||data.amount+fee.amount>note.value)throw Error(`Max ${Math.max(0,note.value-fee.amount)}`);
       const changeValue=note.value-data.amount-fee.amount;
       // Keyed per input note (commit a323335c43d): retry reuses change; two equal withdrawals from two notes never share a salt.
       const change=withdrawChangeFor(secretBridge,skey,note,changeValue,()=>JSON.parse(flow_change(changeValue,identity.key,identity.owner,assetId)));
       Object.assign(v,{input:{...note,key:identity.key},recipient:note,change,withdrawal:true,amount:data.amount});
      }else throw Error('unknown step');

      postMessage({phase:'proving'});ui({t:'stage',id:'prove',state:'active'});
      const proofStart=performance.now();
      payment=new BrowserPayment(JSON.stringify(v));
      const proof_seconds=(performance.now()-proofStart)/1000;
      const proof_bytes=payment.proof_len(),attempt=payment.attempt();
      ui({t:'stage',id:'prove',state:'done',seconds:proof_seconds});

      const body=payment.body(),relay=data.relayer,stageOf={fund:'upload',upload:'upload',verify:'verify',close:'settle'};
      ui({t:'stage',id:'request',state:'active'});
      const sub=await fetch(relay+'/submit/async',{method:'POST',headers:{'Content-Type':'application/octet-stream'},body});
      if(sub.status===409)throw Error('Try again');
      if(sub.status===429)throw Error('Too many payments right now; nothing was sent. Try again shortly');
      if(!sub.ok)throw Error(`Relayer unavailable (${sub.status})`);
      const subJson=await sub.json().catch(()=>{throw Error('Outcome unknown; do not resend');});
      const id=subJson?.id;if(!id)throw Error('Outcome unknown; do not resend');
      ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});
      // Defect D5: bounded, r.ok-checked status polling so 404/non-JSON/stalls never crash or hold Web Lock.
      const pollTimeoutMs=Number(data.poll_timeout_ms)||DEFAULT_POLL_TIMEOUT_MS;
      const {outcomeName,lastStatus}=await pollRelayerStatus(relay,id,{
       timeoutMs:pollTimeoutMs,
       onPlan:p=>ui({t:'plan',...p}),
       onTx:t=>ui({t:'tx',...t}),
      });
      if(outcomeName==='reprove')throw Error('Try again');
      if(outcomeName==='already_spent')throw Error('Note already spent');
      if(outcomeName!=='settled')throw Error('Outcome unknown; do not resend');
      const verifyTx=(lastStatus?.txs||[]).find(t=>t.stage==='verify');
      const settled=JSON.parse(payment.settle());
      // Defect D3: NEVER put change_salt or any secret opening/key into outcome, window globals, or receipts!
      // Expose only public settlement fields (including public change_commitment).
      outcome={
       settlement:settled.settlement,
       proof_seconds,
       proof_bytes,
       attempt,
       closed:settled.closed,
       verify_cu:verifyTx?.cu??lastStatus?.verify_cu??null,
       verify_sig:verifyTx?.sig??null,
      };
      ui({t:'stage',id:'settle',state:'done'});
      if(data.step==='payment'||data.destination)spendHeld(stripSpendingKey(v.input),stripSpendingKey(v.change));
      if(v.withdrawal)settleWithdrawChange(secretBridge,skey,v.input);
      if(data.step==='payment')bridge.store(key+'-payment-complete',true);
     }
    }
    if(!balance&&data.step!=='identity'){try{await refresh();}catch(error){balance_error=String(error);}}
   }catch(error){outcome={error:String(error),adapter_error:bridge.error};}finally{payment?.free();}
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
   // Defect D3: strictly minimal, secret-free, non-identifying receipt payload (no change_salt,
   // no spending keys, no connected/refund_destination, no OPFS journal, no request/verify_sig/nullifier).
   const receiptOutcome={
    ok:!publicOutcome.error,
    error:publicOutcome.error||null,
    proof_seconds:publicOutcome.proof_seconds??null,
    proof_bytes:publicOutcome.proof_bytes??null,
    attempt:publicOutcome.attempt??null,
    verify_cu:publicOutcome.verify_cu??null,
    compute_units:publicOutcome.compute_units??null,
    provider_signatures:publicOutcome.provider_signatures,
    transactions_sent:publicOutcome.transactions_sent,
    ledger:publicOutcome.ledger,
    scanned:data.step==='scan'?!!publicOutcome.scanned:undefined,
    step_seconds,
   };
   const retained=await fetch('flow-receipt',{
    method:'POST',
    headers:{'Content-Type':'application/json'},
    body:JSON.stringify({run:data.run,role:data.role,step:data.step,outcome:receiptOutcome,journal:''}),
   });
   if(!retained.ok&&retained.status!==404)throw Error('receipt retention failed; retain browser profile');
   postMessage({...publicOutcome,balance:balance?{...balance.display,scan_seconds:balance.scan_seconds,rpc_calls:balance.rpc_calls,through_slot:balance.through_slot,cursor:balance.cursor}:undefined,balance_error});
  });
 }catch(error){postMessage({error:String(error)});}
}
