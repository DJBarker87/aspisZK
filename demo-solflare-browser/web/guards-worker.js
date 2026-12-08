// Focused harness. Served only by the retained local test driver.
import init,{bridge_public,bridge_sign,bridge_verify,bridge_hash} from './pkg/demo_solflare_browser.js';
import {createRpcBridge} from './rpc_bridge.js';
import {transferMessage,transaction,checkedSigned,unhex,hex} from './ordinary.js';
const crypto={publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash};
onmessage=async({data})=>{
  const journals=[];
  try{
    await init();
    const connected=bridge_public(new Uint8Array(32).fill(19));
    if(data.op==='lock'){
      const refused=await navigator.locks.request('aspis-rpc-bridge',{ifAvailable:true},lock=>!lock);
      postMessage({second_tab_refused:refused});return;
    }
    const result=await navigator.locks.request('aspis-rpc-bridge',{ifAvailable:true},async lock=>{
      if(!lock)throw Error('another tab holds the device ledger lock');
      let bridge=await createRpcBridge('http://127.0.0.1:22899',crypto,connected,'guards-a');
      const reservation=JSON.stringify({op:'reserve_nonce',statement:'1a'.repeat(32),nonce:'2b'.repeat(32)});
      const first=JSON.parse(bridge(reservation)).ok,duplicate=JSON.parse(bridge(reservation)).ok;
      journals.push(bridge.finish().journal);
      bridge=await createRpcBridge('http://127.0.0.1:22899',crypto,connected,'guards-b');
      const replay=JSON.parse(bridge(reservation)).ok;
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
      // A failed flush must not return successful reservation or approval.
      const original=FileSystemSyncAccessHandle.prototype.flush;
      FileSystemSyncAccessHandle.prototype.flush=function(){throw Error('injected flush failure');};
      let failedClosed=false;
      try{await createRpcBridge('http://127.0.0.1:22899',crypto,connected,'guards-flush');}catch{failedClosed=true;}
      finally{FileSystemSyncAccessHandle.prototype.flush=original;}
      return {reserve_before_use:first&&!duplicate&&!replay,reopen_rejects_duplicate:!replay,changed_message_rejected:changed,invalid_signature_rejected:invalid,flush_failure_closed:failedClosed,ledger:saved.metrics.ledger};
    });
    // Private local retention only. Never put journal contents in console/results.
    await fetch('guard-journal',{method:'POST',body:JSON.stringify(journals)});
    postMessage(result);
  }catch(error){postMessage({error:String(error)});}
};
