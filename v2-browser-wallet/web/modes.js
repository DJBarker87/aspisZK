// Seed-mode selection for the R10 key hierarchy. Every mode ends in a 32-byte master (or an
// incoming viewing key for watch-only); everything below the master is derived in wasm.
import init,{keys_new_master,keys_phrase_from_master,keys_master_from_phrase,keys_passphrase_ok,keys_generate_passphrase} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
import {saveMaster,loadMaster,hasMaster} from './seedstore.js';
import {hex,unhex} from './ordinary.js';

export const PASSWORD_WORDING='Protected by your password if your Solana key is ever exposed.';
const el=(tag,props={},...kids)=>{const e=document.createElement(tag);Object.assign(e,props);e.append(...kids);return e;};
const btn=(text,onclick,cls='')=>el('button',{type:'button',textContent:text,className:cls,onclick});

function deriveInWorker(msg){
  return new Promise((resolve,reject)=>{
    const w=new Worker('./keys-worker.js',{type:'module'});
    w.onmessage=({data})=>{w.terminate();data.error?reject(Error(data.error)):resolve(data);};
    w.onerror=e=>{w.terminate();reject(Error(e.message));};
    w.postMessage(msg);
  });
}
export async function masterFromPassword(sig,password,pubkeyBytes){
  const r=await deriveInWorker({sig:hex(sig),password,pubkey:hex(pubkeyBytes)});
  return r;
}

// Three random word positions the user must retype before the phrase is stored.
function confirmPositions(){const out=new Set();const b=crypto.getRandomValues(new Uint32Array(64));for(const x of b){if(out.size>=3)break;out.add(x%24);}return [...out].sort((a,b)=>a-b);}

async function createPhraseFlow(panel,{autoConfirm}){
  await init({module_or_path:await getWasmModule()});
  const master=keys_new_master(),words=keys_phrase_from_master(master).split(' ');
  if(autoConfirm){await saveMaster(master);return {mode:'phrase',master,phrase:words.join(' ')};}
  return new Promise((resolve,reject)=>{
    const pos=confirmPositions(),inputs=pos.map(p=>el('input',{type:'text',autocomplete:'off',autocapitalize:'off',spellcheck:false,ariaLabel:`Word ${p+1}`,placeholder:`Word ${p+1}`}));
    const msg=el('p',{className:'line',role:'status'});
    const grid=el('ol',{className:'phrase'},...words.map(w=>el('li',{textContent:w})));
    panel.replaceChildren(
      el('h3',{textContent:'Your recovery phrase'}),
      el('p',{className:'line',textContent:'Write these 24 words down in order. They are the only way to restore this wallet. They are shown once.'}),
      grid,
      el('p',{className:'line',textContent:'To confirm, type the words at these positions.'}),
      ...inputs,msg,
      btn('I have written it down',async()=>{
        if(inputs.some((i,k)=>i.value.trim().toLowerCase()!==words[pos[k]])){msg.textContent='Those words do not match. Check what you wrote down.';return;}
        await saveMaster(master);grid.replaceChildren();resolve({mode:'phrase',master});
      }));
  });
}
function restoreFlow(panel){
  return new Promise(resolve=>{
    const ta=el('textarea',{rows:4,autocomplete:'off',spellcheck:false,placeholder:'24 words'}),msg=el('p',{className:'line',role:'status'});
    panel.replaceChildren(el('h3',{textContent:'Restore from recovery phrase'}),ta,msg,btn('Restore',async()=>{
      try{await init({module_or_path:await getWasmModule()});const master=keys_master_from_phrase(ta.value);await saveMaster(master);ta.value='';resolve({mode:'phrase',master});}
      catch(e){msg.textContent='That phrase is not valid. Check the words and their order.';}
    }));
  });
}
function passwordFlow(panel,provider,connected,signIn,verify,pubkeyBytes,test){
  return new Promise(resolve=>{
    const pw=el('input',{type:'text',autocomplete:'off',autocapitalize:'off',spellcheck:false,placeholder:'Password: at least five words'}),msg=el('p',{className:'line',role:'status'});
    const go=btn('Continue',async()=>{
      await init({module_or_path:await getWasmModule()});
      if(!keys_passphrase_ok(pw.value)){msg.textContent='Use a password of at least five different words from the recovery word list. Press Generate for one.';return;}
      go.disabled=true;msg.textContent='Sign in with your Solana wallet, then wait about a second.';
      try{
        const sig=await signIn(provider,{check:test,verify,connected});
        const r=await masterFromPassword(sig,pw.value,pubkeyBytes);pw.value='';
        resolve({mode:'password',master:r.master,argon_ms:r.ms,params:r.params});
      }catch(e){msg.textContent=`Failed: ${e.message}`;go.disabled=false;}
    });
    panel.replaceChildren(
      el('h3',{textContent:'Solflare + password'}),
      el('p',{className:'line',textContent:PASSWORD_WORDING+' The wallet is recreated from your Solana signature and this password, so you must remember both. A weak password makes this mode as weak as the password.'}),
      pw,btn('Generate',async()=>{await init({module_or_path:await getWasmModule()});pw.value=keys_generate_passphrase(6);},'secondary'),msg,go);
  });
}
function watchFlow(panel){
  return new Promise(resolve=>{
    const ta=el('textarea',{rows:3,autocomplete:'off',spellcheck:false,placeholder:'aspisfvk2:… or aspisivk2:…'}),msg=el('p',{className:'line',role:'status'});
    panel.replaceChildren(el('h3',{textContent:'Watch-only'}),el('p',{className:'line',textContent:'Paste a full viewing key (aspisfvk2:) to track all incoming payments and spends by nullifier and issue addresses, or an incoming viewing key (aspisivk2:) to track incoming payments only. Watch-only wallets cannot send.'}),ta,msg,btn('Open',()=>{const v=ta.value.trim();if(!/^(aspisfvk2|aspisivk2):/.test(v)){msg.textContent='Enter a V2-PIN-8 viewing key (aspisfvk2: or aspisivk2:).';return;}resolve({mode:'watch',ivk:v});}));
  });
}

// Returns {mode, master?, ivk?, sig?}. mode: 'phrase' | 'password' | 'signature' | 'watch'.
export async function chooseKeyMode({params,provider,connected,signIn,verify,pubkeyBytes,showView,status}){
  const test=params.get('provider')==='test',km=test?params.get('keymode'):null;
  if(km){
    await init({module_or_path:await getWasmModule()});
    if(km==='signature')return {mode:'signature',sig:await signIn(provider,{check:true,verify,connected})};
    if(km==='random'){const r=await createPhraseFlow(null,{autoConfirm:true});window.v2TestPhrase=r.phrase;return r;}
    if(km==='restore'){const master=keys_master_from_phrase(params.get('kphrase'));await saveMaster(master);return {mode:'phrase',master};}
    if(km==='saved'){const master=await loadMaster();if(!master)throw Error('no saved wallet');return {mode:'phrase',master};}
    if(km==='password'){const sig=await signIn(provider,{check:true,verify,connected});const r=await masterFromPassword(sig,params.get('kpass'),pubkeyBytes);return {mode:'password',master:r.master,argon_ms:r.ms,params:r.params};}
    if(km==='watch')return {mode:'watch',ivk:params.get('kivk')};
    throw Error('unknown keymode');
  }
  const root=document.querySelector('#v-mode');root.replaceChildren();
  const panel=el('div',{className:'mode-panel'});
  const done=new Promise(resolve=>{
    const pick=p=>p.then(resolve);
    const menu=el('div',{className:'mode-menu'},
      el('h2',{textContent:'Choose how this wallet is protected'}));
    hasMaster().then(has=>{if(has)menu.append(btn('Open saved wallet',()=>pick(loadMaster().then(m=>({mode:'phrase',master:m})))));
      menu.append(
        btn('New wallet with a recovery phrase',()=>pick(createPhraseFlow(panel,{}))),
        btn('Restore from recovery phrase',()=>pick(restoreFlow(panel)),'secondary'),
        btn('Solflare + password',()=>pick(passwordFlow(panel,provider,connected,signIn,verify,pubkeyBytes,false)),'secondary'),
        btn('Watch-only (viewing key)',()=>pick(watchFlow(panel)),'secondary'),
        btn('Existing wallet (signature only)',()=>pick(signIn(provider,{check:false,verify,connected}).then(sig=>({mode:'signature',sig}))),'link'));
    });
    root.append(menu,panel);
  });
  showView('mode');status.textContent='';
  const r=await done;root.replaceChildren();return r;
}
export {unhex};
