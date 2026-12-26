// Harness page: times the Solflare + password derivation (Argon2id + HKDF) in a Web Worker.
// Test inputs only: a fixed dummy signature and a fixed dummy wallet key.
import {masterFromPassword} from './modes.js';
const sig=new Uint8Array(64).fill(7),pk=new Uint8Array(32).fill(9);
const grid=JSON.parse(new URL(location.href).searchParams.get('grid')||'[[65536,3,1]]');
const reps=Number(new URL(location.href).searchParams.get('reps')||3);
window.__timing=null;
(async()=>{
  const rows=[];
  for(const [m,t,p] of grid){
    const ms=[];
    for(let i=0;i<reps;i++){
      const r=await new Promise((res,rej)=>{
        const w=new Worker('./keys-worker.js',{type:'module'});
        w.onmessage=({data})=>{w.terminate();data.error?rej(Error(data.error)):res(data);};
        const hex=b=>Array.from(b,x=>x.toString(16).padStart(2,'0')).join('');
        w.postMessage({sig:hex(sig),password:'orbit velvet anchor pepper bridge cloud',pubkey:hex(pk),params:[m,t,p]});
      });
      ms.push(r.ms);
    }
    rows.push({m_kib:m,t,p,ms:ms.map(x=>Math.round(x)),min_ms:Math.round(Math.min(...ms))});
  }
  window.__timing={rows,ua:navigator.userAgent,cores:navigator.hardwareConcurrency};
})().catch(e=>{window.__timing={error:String(e)};});
