// Argon2id for the "Solflare + password" mode runs here so the page stays responsive.
import init,{keys_master_password,keys_master_password_params,keys_argon2_params} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
onmessage=async({data})=>{
  try{
    await init({module_or_path:await getWasmModule()});
    const t0=performance.now();
    const master=data.params
      ?keys_master_password_params(data.sig,data.password,data.pubkey,data.params[0],data.params[1],data.params[2])
      :keys_master_password(data.sig,data.password,data.pubkey);
    postMessage({master,ms:performance.now()-t0,params:JSON.parse(keys_argon2_params())});
  }catch(error){postMessage({error:String(error)});}
};
