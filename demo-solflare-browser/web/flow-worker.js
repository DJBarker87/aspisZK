import init,{native_vault_address,bridge_public,bridge_sign,bridge_verify,bridge_hash,flow_identity,flow_notes,flow_change,flow_deposit,BrowserPayment} from './pkg/demo_solflare_browser.js';
import {scanBalance} from './balance.js';
import {filterSpendableNotes,heldAfterSpend,pickReceivedNote,pickSpendableNote,withdrawChangeFor,settleWithdrawChange,storedWithdrawChanges} from './dupnf.js';
import {createRpcBridge} from './rpc_bridge.js';
let approve;
const amountOk=n=>Number.isSafeInteger(n)&&n>=1&&n<2**30;
const ui=e=>{try{postMessage({ui:e});}catch{}};
export async function handleFlow(data){
 if(data.op==='signed-approval'){approve?.(data);return;}
 try{
  postMessage({phase:"initializing"});await init();if(!navigator.locks)throw Error('exclusive Web Lock unavailable');
  await navigator.locks.request('aspis-rpc-bridge',{ifAvailable:true},async lock=>{
   if(!lock)throw Error('another tab holds the device ledger lock');
   const bridge=await createRpcBridge(data.endpoint,{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash},data.connected,`pass9-${data.run}-${data.step}`,ui);
   globalThis.demoRpcBridge=bridge;
   let outcome,payment,balance,balance_error;
   const start=performance.now(),key=`pass9-${data.run}-${data.config.deployment.pool_account}`,identityKey=key+'-identity';
   const signature=async approval=>{const answer=await new Promise(resolve=>{approve=resolve;postMessage({approval});});approve=null;if(answer.error)throw Error(answer.error);return answer;};
   try{
    // Identity keys come from the wallet signature (page-derived); nothing long-term is generated or stored here.
    const identity=data.identity;if(!identity?.view||!identity?.owner)throw Error('identity unavailable');
    // Saved notes are kept per pool (the key above): notes of another pool in the same browser are never offered for spending.
    // Notes the wallet holds (one per settled shield or change). A send spends one; the list replaces the single -own slot.
    const nid=n=>n.commitment??JSON.stringify(n);
    const held=()=>{let h=bridge.load(key+'-held');if(!h){const o=bridge.load(key+'-own');h=o&&o.value>0?[o]:[];}return h;};
    const setHeld=h=>{bridge.store(key+'-held',h);bridge.store(key+'-own',h.slice().sort((a,b)=>b.value-a.value)[0]||null);};
    // The note a send spends: the LARGEST spendable (unspent, non-shadowed) note this wallet owns,
    // grouped by nullifier so a shadowed note is never offered to the payment builder.
    const pick=need=>pickSpendableNote(bridge.load(key+'-balance-private')||[],held(),identity.owner);
    const spendHeld=/* the spent note may be the scanned copy of a held note: heldAfterSpend matches both forms */(spent,change)=>setHeld(heldAfterSpend(held(),spent,change));
    // A shield that was sent but whose outcome was never recorded is checked on the chain before another one starts.
    const reconcileDeposit=()=>{
     const sig=bridge.load(key+'-deposit-submitted');if(!sig)return;
     const st=bridge.balanceRpc('getSignatureStatuses',[[sig],{searchTransactionHistory:true}]).value[0];
     const notes=bridge.load(key+'-notes');
     if(!st)throw Error('previous shield not yet confirmed; wait and retry');
     if(st.err===null&&st.confirmationStatus!=='finalized')throw Error('previous shield not yet finalized; wait and retry');
     // Finalized: the note joins the held list unless it is already there or was spent by a flow older than the list.
     if(st.err===null&&notes&&bridge.load(key+'-held')&&!held().some(n=>nid(n)===nid(notes.input)))setHeld([...held(),notes.input]);
     bridge.store(key+'-deposit-submitted',null);bridge.store(key+'-notes',null);
    };
    const refresh=async()=>{
     ui({t:'stage',id:'balance',state:'active'});
     try{
     const notes=bridge.load(key+'-notes');
     balance=await scanBalance(bridge,data.config,identity,[notes?.input,notes?.change,...storedWithdrawChanges(bridge,key)].filter(Boolean));
     bridge.store(key+'-balance-private',balance.private);
     ui({t:'stage',id:'balance',state:'done'});
     }catch(error){ui({t:'stage',id:'balance',state:'error',note:String(error)});throw error;}
    };
    if(data.step==='balance'){await refresh();outcome={refreshed:true};}
    else if(data.step==='identity')outcome={owner:identity.owner,view_public:identity.view_public,xwing_public:identity.xwing_public,address:identity.address,fingerprint:identity.fingerprint,stage:bridge.load(key+'-payment-complete')?4:bridge.load(key+'-deposit-submitted')?3:data.role==='recipient'?4:2};
    else {
     const v={...data.config,connected:data.connected,view:identity.view,view_public:identity.view_public,change_key:identity.change_key,xwing_seed:identity.xwing_seed,xwing_public:identity.xwing_public};
     if(data.step==='deposit'){
      reconcileDeposit();
      let notes=bridge.load(key+'-notes');
      if(!amountOk(data.amount))throw Error('invalid deposit amount');
      // reconcileDeposit has cleared a shield that landed or failed, so stored notes here never reached the chain; a new amount gets new notes.
      if(notes&&notes.input?.value!==data.amount)notes=null;
      if(!notes){notes=JSON.parse(flow_notes((data.recipient||v.recipient_identity||identity).owner,data.amount,data.amount,0,identity.key,identity.owner));bridge.store(key+'-notes',notes);}
      Object.assign(v,notes);
      // Native SOL: the wallet is the sole signer and fee payer; one transaction deposits SOL into the pool vault.
      const built=JSON.parse(flow_deposit(JSON.stringify(v)));
      bridge.store(key+'-deposit-plan',built);
      const signed=await signature({...bridge.direct(built.message),kind:'deposit',value:built.value,source:built.source,commitment:built.commitment});
      // The signature is recorded before sending: if the outcome is unknown, the next shield checks the chain first.
      bridge.store(key+'-deposit-submitted',signed.signature);
      let sig;try{sig=bridge.submitDirect(signed,built.message);}catch(error){if(/simulation rejected/.test(String(error)))bridge.store(key+'-deposit-submitted',null);throw error;}
      // Finalized (submitDirect waits for it): the note is held and the shield is closed, so the next one starts clean.
      if(!held().some(n=>nid(n)===nid(notes.input)))setHeld([...held(),notes.input]);
      bridge.store(key+'-deposit-submitted',null);bridge.store(key+'-notes',null);
      outcome={signature:sig,event:built.event,commitment:built.commitment,value:built.value,format:'v0'};
     }else if(data.step==='scan'){
      await refresh();
      const note=pickReceivedNote(balance.private,identity.owner);
      if(!note){bridge.store(key+'-received',null);throw Error('No unspent received note in the complete Pool scan');}
      bridge.store(key+'-received',note);outcome={value:note.value,commitment:note.commitment,status:note.status,scanned:true};
     }else {
      const fee={amount:data.step==='payment'?data.fees.transfer:data.fees.withdrawal,payout:data.fees.payout};v.fee=fee;
      if(data.step==='payment'){
       const own=pick(data.amount+fee.amount);if(!own)throw Error('no private balance to send');
       if(!amountOk(data.amount)||data.amount+fee.amount>own.value)throw Error(`Max ${Math.max(0,own.value-fee.amount)}`);
       const fresh=JSON.parse(flow_notes((data.recipient||v.recipient_identity||identity).owner,own.value,data.amount,fee.amount,identity.key,identity.owner));
       Object.assign(v,{input:own,recipient:fresh.recipient,change:fresh.change});const rcp=data.recipient||v.recipient_identity||identity;v.recipient_view=rcp.view_public;v.recipient_xwing=rcp.xwing_public;v.recipient_address=rcp.address;
      }else if(data.step==='withdrawal'){
       const own=!!data.destination;   // public send from the account's own note straight to a plain SOL address
       const storedReceived=own?null:bridge.load(key+'-received');
       const note=own?pick(data.amount+fee.amount):(storedReceived?filterSpendableNotes(bridge.load(key+'-balance-private')||[],[storedReceived],identity.owner).find(n=>nid(n)===nid(storedReceived))||null:null);
       if(!note)throw Error(own?'no private balance to send':'scan for the received note first');
       if(own){
        const dest=data.destination.owner;
        const vault=native_vault_address(data.config.deployment.pool);
        if(dest===vault)throw Error('Cannot send to the pool vault address');
        if(dest===fee.payout)throw Error('Cannot send to the relayer fee address');
        const info=bridge.balanceRpc('getAccountInfo',[dest,{encoding:'base64',commitment:'finalized'}]).value;
        if(info){
         if(info.owner!=='11111111111111111111111111111111'||info.executable||(info.data&&info.data[0]&&info.data[0].length>0))
          throw Error('Recipient must be a plain SOL account (not a program or token account)');
        }else{
         const rentMin=bridge.balanceRpc('getMinimumBalanceForRentExemption',[0]);
         if(data.amount*1_000_000<rentMin)throw Error(`Empty account requires at least ${(rentMin/1e9).toFixed(6)} SOL for rent`);
        }
        const before=info?Number(info.lamports):0;
        Object.assign(v,{destination:dest,destination_owner:dest,balance_before:before,unit:1_000_000});
       }
       if(!amountOk(data.amount)||data.amount+fee.amount>note.value)throw Error(`Max ${Math.max(0,note.value-fee.amount)}`);
       const changeValue=note.value-data.amount-fee.amount;
       // Keyed by the input note: a retry reuses its change, a withdrawal from another note never does (one salt = one nullifier).
       const change=withdrawChangeFor(bridge,key,note,changeValue,()=>JSON.parse(flow_change(changeValue,identity.key,identity.owner)));
       Object.assign(v,{input:note,recipient:note,change,withdrawal:true,amount:data.amount});
      }else throw Error('unknown step');
      postMessage({phase:'proving'});ui({t:'stage',id:'prove',state:'active'});const proofStart=performance.now();payment=new BrowserPayment(JSON.stringify(v));
      const proof_seconds=(performance.now()-proofStart)/1000;ui({t:'stage',id:'prove',state:'done',seconds:proof_seconds});
      // Relayer: the wallet signs nothing here. One request, then progress is read from the relayer's status.
      const body=payment.body(),relay=data.relayer,stageOf={fund:'upload',upload:'upload',verify:'verify',close:'settle'};
      ui({t:'stage',id:'request',state:'active'});
      const sub=await fetch(relay+'/submit/async',{method:'POST',headers:{'Content-Type':'application/octet-stream'},body});
      if(sub.status===409)throw Error('Try again');if(sub.status===429)throw Error('Too many payments right now; nothing was sent. Try again shortly');if(!sub.ok)throw Error(`Relayer unavailable (${sub.status})`);
      const id=(await sub.json()).id;ui({t:'stage',id:'request',state:'done'});postMessage({phase:'settling'});
      let planSeen=0;const seenState=new Map();let outcomeName=null;
      while(!outcomeName){
       await new Promise(r=>setTimeout(r,400));
       const st=await(await fetch(`${relay}/status/${id}`,{cache:'no-store'})).json();
       while(planSeen<st.plan.length){const p=st.plan[planSeen++];ui({t:'plan',id:stageOf[p.stage],add:p.n});}
       for(const t of st.txs)if(seenState.get(t.sig)!==t.state){seenState.set(t.sig,t.state);ui({t:'tx',id:stageOf[t.stage],sig:t.sig,state:t.state});}
       outcomeName=st.outcome;
      }
      if(outcomeName==='reprove')throw Error('Try again');if(outcomeName!=='settled')throw Error('Outcome unknown; do not resend');
      outcome={...JSON.parse(payment.settle()),proof_seconds};ui({t:'stage',id:'settle',state:'done'});
      if(data.step==='payment'||data.destination)spendHeld(v.input,v.change);if(v.withdrawal)settleWithdrawChange(bridge,key,v.input);if(data.step==='payment')bridge.store(key+'-payment-complete',true);
     }
    }
    if(!balance&&data.step!=='identity'){try{await refresh();}catch(error){balance_error=String(error);}}
   }catch(error){outcome={error:String(error),adapter_error:bridge.error};}finally{payment?.free();}
   const {journal,metrics}=bridge.finish();outcome={...outcome,...metrics,step_seconds:(performance.now()-start)/1000};
   // The test receipt never contains keys, private recovery state or balance data.
   const receiptOutcome=data.step==='scan'?{scanned:!!outcome.scanned,error:outcome.error}:outcome;
   const retained=await fetch('flow-receipt',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({run:data.run,role:data.role,step:data.step,outcome:receiptOutcome,journal})});
   if(!retained.ok)throw Error('receipt retention failed; retain browser profile');postMessage({...outcome,balance:balance?{...balance.display,scan_seconds:balance.scan_seconds,rpc_calls:balance.rpc_calls,through_slot:balance.through_slot,cursor:balance.cursor}:undefined,balance_error});
  });
 }catch(error){postMessage({error:String(error)});}
};
