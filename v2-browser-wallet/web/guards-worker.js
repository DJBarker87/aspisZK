// Focused V2 OPFS nonce store, Web Lock, signature guard, and secret-free journal harness.
import init,{bridge_public,bridge_sign,bridge_verify,bridge_hash} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
import {createRpcBridge} from './rpc_bridge.js';
import {transferMessage,transaction,checkedSigned} from './ordinary.js';
const crypto={publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash};
onmessage=async({data})=>{
  const journals=[];
  try{
    await init({module_or_path:await getWasmModule()});
    const connected=bridge_public(new Uint8Array(32).fill(19));
    if(data.op==='lock'){
      const refused=await navigator.locks.request('aspis-v2-rpc-bridge',{ifAvailable:true},lock=>!lock);
      postMessage({second_tab_refused:refused});return;
    }
    const result=await navigator.locks.request('aspis-v2-rpc-bridge',{ifAvailable:true},async lock=>{
      if(!lock)throw Error('another tab holds the device ledger lock');
      let bridge=await createRpcBridge('http://127.0.0.1:22899',crypto,connected,'guards-a');
      const reservation=JSON.stringify({op:'reserve_nonce',statement:'1a'.repeat(32),nonce:'2b'.repeat(32)});
      const first=JSON.parse(bridge(reservation)).ok,duplicate=JSON.parse(bridge(reservation)).ok;
      journals.push(bridge.finish().journal);
      bridge=await createRpcBridge('http://127.0.0.1:22899',crypto,connected,'guards-b');
      const replay=JSON.parse(bridge(reservation)).ok;
      // A failed flush during reserve_nonce must fail closed and never return ok=true.
      const original=FileSystemSyncAccessHandle.prototype.flush;
      FileSystemSyncAccessHandle.prototype.flush=function(){throw Error('injected flush failure');};
      let failedClosed=false;
      try{
        const flushRes=JSON.parse(bridge(JSON.stringify({op:'reserve_nonce',statement:'3c'.repeat(32),nonce:'4d'.repeat(32)})));
        failedClosed=Boolean(flushRes.error)&&!flushRes.ok;
      }catch{failedClosed=true;}
      finally{FileSystemSyncAccessHandle.prototype.flush=original;}
      const saved=bridge.finish();journals.push(saved.journal);
      // A valid signature over a changed message must still be rejected.
      const seed=new Uint8Array(32).fill(19),to=bridge_public(new Uint8Array(32).fill(20));
      const expected=transferMessage(connected,to,2_000_000_000,'11111111111111111111111111111111','ab'.repeat(32));
      const tx=transaction(expected);tx.signatures[0]=bridge_sign(seed,expected);
      checkedSigned(tx,expected,connected,bridge_verify);
      let changed=false,invalid=false;
      try{checkedSigned(tx,transferMessage(connected,to,1,'11111111111111111111111111111111','ab'.repeat(32)),connected,bridge_verify);}catch{changed=true;}
      tx.signatures[0][0]^=1;
      try{checkedSigned(tx,expected,connected,bridge_verify);}catch{invalid=true;}
      return {reserve_before_use:first&&!duplicate&&!replay,reopen_rejects_duplicate:!replay,changed_message_rejected:changed,invalid_signature_rejected:invalid,flush_failure_closed:failedClosed,ledger:saved.metrics.ledger};
    });
    await fetch('guard-journal',{method:'POST',body:JSON.stringify(journals)}).catch(()=>{});
    postMessage(result);
  }catch(error){postMessage({error:String(error)});}
};
