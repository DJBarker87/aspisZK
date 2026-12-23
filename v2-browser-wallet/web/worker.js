import {handleFlow,getWasmModule} from './flow-worker.js';
let flowActive=false;
import init,{bridge_public,bridge_sign,bridge_verify,bridge_hash,BrowserPayment} from './pkg/v2_browser_wallet.js';
import {createRpcBridge} from './rpc_bridge.js';
let signedApproval;
onmessage=async({data})=>{
  if(data.op==='flow'||(flowActive&&data.op==='signed-approval')){flowActive=true;await handleFlow(data);return;}
  if(data.op==='signed-approval'){signedApproval?.(data);return;}
  if(data.op!=='payment')return;
  try{
    await init({module_or_path:await getWasmModule()});
    if(!navigator.locks)throw Error('exclusive Web Lock unavailable');
    await navigator.locks.request('aspis-v2-rpc-bridge',{ifAvailable:true},async lock=>{
      if(!lock)throw Error('another tab holds the device ledger lock');
      const bridge=await createRpcBridge(data.endpoint,{publicKey:bridge_public,sign:bridge_sign,verify:bridge_verify,hash:bridge_hash},data.connected,data.run);
      globalThis.demoRpcBridge=bridge;
      let outcome,payment;
      try{
        postMessage({phase:'proving'});const start=performance.now();
        payment=new BrowserPayment(JSON.stringify({...data.config,session:bridge.session}));
        const proof_seconds=(performance.now()-start)/1000;
        const approval=bridge.prepareApproval(JSON.parse(payment.approval()));
        const signed=await new Promise(resolve=>{signedApproval=resolve;postMessage({approval,proof_seconds});});
        signedApproval=null;if(signed.error)throw Error(signed.error);
        bridge.acceptApproval(signed);
        if(data.fault==='stale-lane')bridge.rejectNextLane=true;
        postMessage({phase:'approval'});
        outcome={...JSON.parse(payment.submit()),proof_seconds,check:'NonDegenerateCheck'};
        bridge.sweep();
      }catch(error){outcome={error:String(error),adapter_error:bridge.error};}
      finally{payment?.free();}
      const {journal,metrics}=bridge.finish();
      const receipt=await fetch('receipt',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({run:data.run,outcome:{...outcome,...metrics},journal})});
      if(!receipt.ok)throw Error('receipt retention failed; retain browser profile');
      postMessage({...outcome,...metrics});
    });
  }catch(error){postMessage({error:String(error)});}
};
