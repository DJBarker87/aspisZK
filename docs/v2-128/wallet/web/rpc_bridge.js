// Aspis V2 worker RPC and OPFS ledger bridge.
//
// - Uses isolated OPFS directory `'aspis-v2-rpc-bridge'` (separate from V1's `'aspis-rpc-bridge'`,
//   matching the `'aspis-v2-rpc-bridge'` Web Lock, Defect D6).
// - Fixed-size `nonces.bin` (`65,536 x 80` B) reserves every prover seed durably before proving.
// - Never generates or persists unused Ed25519 `session` private keys (Defect D6).
// - Encrypts sensitive cached note data (`storeSecret`/`loadSecret`) via ChaCha20-Poly1305 under
//   the RAM-only `change_key` before writing `ledger.jsonl`, and strips `nullifier_key` (`"key"`)
//   so neither spending keys nor plaintext note salts are persisted in OPFS (Defect D6).
import {hex,unhex,concat,le,base58,validateEndpoint,sameDeposit} from './ordinary.js';
const sleep=ms=>{const end=performance.now()+ms;while(performance.now()<end){}};
const NONCE_RECORD=80, NONCE_CAPACITY=65536;
const b64=b=>{let s='';for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.subarray(i,i+8192));return btoa(s);};

export async function createRpcBridge(endpoint, crypto, connected, run, onEvent, secretBox) {
  const emit=e=>{try{onEvent?.(e);}catch{}};
  const stageFor=label=>label==='browser-deposit'?'send':'upload';
  const url=validateEndpoint(endpoint);
  let journal, memory='', nonceFile, nonceNext=0;
  const durableAvailable=typeof navigator.storage?.getDirectory==='function';
  if(durableAvailable){
    const root=await navigator.storage.getDirectory();
    const dir=await root.getDirectoryHandle('aspis-v2-rpc-bridge',{create:true});
    const file=await dir.getFileHandle('ledger.jsonl',{create:true});
    journal=await file.createSyncAccessHandle();
    nonceFile=await (await dir.getFileHandle('nonces.bin',{create:true})).createSyncAccessHandle();
    if(nonceFile.getSize()===0){nonceFile.truncate(NONCE_CAPACITY*NONCE_RECORD);nonceFile.flush();}
    if(nonceFile.getSize()!==NONCE_CAPACITY*NONCE_RECORD)throw Error('nonce file has the wrong size; retain keys and reconcile');
  }
  const read=()=>{if(!journal)return memory;const data=new Uint8Array(journal.getSize());if(journal.read(data,{at:0})!==data.length)throw Error('journal read failed');return new TextDecoder('utf-8',{fatal:true}).decode(data);};
  const saved=new Map(), encSaved=new Map();
  const reservations=new Set();
  const metrics={transactions:[],calls:[],provider_signatures:0,ledger:journal?'OPFS-flushed':'in-memory-fallback'};
  let sequence=0,previous='0'.repeat(64);
  const hash=value=>hex(crypto.hash(new TextEncoder().encode(JSON.stringify(value))));
  const text=read();
  if(text&&!text.endsWith('\n'))throw Error('incomplete journal; retain keys and reconcile');
  for(const line of text.split('\n').filter(Boolean)){
    const row=JSON.parse(line),body={sequence:row.sequence,previous:row.previous,entry:row.entry};
    if(row.sequence!==sequence+1||row.previous!==previous||hash(body)!==row.digest)throw Error('journal integrity failure');
    sequence=row.sequence;previous=row.digest;
    const v=row.entry;
    if(v.kind==='data')saved.set(v.key,v.value);
    if(v.kind==='enc-data')encSaved.set(v.key,v.ciphertext);
    if(v.kind==='nonce'){const key=v.statement+':'+v.nonce;if(reservations.has(key))throw Error('duplicate journal nonce');reservations.add(key);}
  }
  if(nonceFile){
    const all=new Uint8Array(NONCE_CAPACITY*NONCE_RECORD);
    if(nonceFile.read(all,{at:0})!==all.length)throw Error('nonce file read failed');
    for(let i=0;i<NONCE_CAPACITY;i++){
      const r=all.subarray(i*NONCE_RECORD,(i+1)*NONCE_RECORD);
      if(r.every(b=>b===0))continue;
      nonceNext=i+1;
      if(hex(crypto.hash(r.subarray(0,72)).slice(0,8))!==hex(r.subarray(72,80))||hex(r.subarray(64,72))!==hex(le(i,8)))throw Error('damaged nonce record; retain keys and reconcile');
      const key=hex(r.subarray(0,32))+':'+hex(r.subarray(32,64));
      if(reservations.has(key))throw Error('duplicate nonce record');reservations.add(key);
    }
  }
  function reserveRecord(statement,nonce){
    if(!nonceFile)return;
    if(nonceNext>=NONCE_CAPACITY)throw Error('nonce capacity used up');
    const i=nonceNext++,r=new Uint8Array(NONCE_RECORD);
    r.set(statement,0);r.set(nonce,32);r.set(le(i,8),64);r.set(crypto.hash(r.subarray(0,72)).slice(0,8),72);
    if(nonceFile.write(r,{at:i*NONCE_RECORD})!==NONCE_RECORD)throw Error('nonce write failed');
    nonceFile.flush();
  }
  function durable(entry){
    const body={sequence:sequence+1,previous,entry:{...entry,run}},digest=hash(body);
    const line=JSON.stringify({...body,digest})+'\n',bytes=new TextEncoder().encode(line);
    if(journal){if(journal.write(bytes,{at:journal.getSize()})!==bytes.length)throw Error('journal write failed');journal.flush();}else memory+=line;
    sequence++;previous=digest;
  }
  function rpc(method, params) {
    const xhr = new XMLHttpRequest();
    xhr.open('POST', url.href, false);
    xhr.setRequestHeader('Content-Type', 'application/json');
    xhr.send(JSON.stringify({jsonrpc:'2.0', id:1, method, params}));
    if (xhr.status !== 200) throw Error(`RPC ${method} transport failed`);
    const result = JSON.parse(xhr.responseText);
    if (result.id !== 1 || result.error || !Object.hasOwn(result, 'result')) throw Error(`RPC ${method} rejected: ${JSON.stringify(result.error)}`);
    return result.result;
  }
  function sendMany(wires, label, negative, signatures) {
    if (negative || !Array.isArray(signatures) || wires.length !== signatures.length) throw Error('unsupported or negative send');
    const pending = [];
    const stage = stageFor(label);
    emit({t:'plan',id:stage,add:wires.length,bytes:wires.reduce((n,w)=>n+w.length/2,0)});
    for (let i = 0; i < wires.length; i++) {
      const encoded = b64(unhex(wires[i])), signature = signatures[i];
      const row = {kind:'transaction', label, signature, wire:wires[i], outcome:'signed'};
      durable(row);
      let simulation;
      for (let retry = 0; retry < 12; retry++) {
        simulation = rpc('simulateTransaction', [encoded, {encoding:'base64', sigVerify:true, commitment:'confirmed'}]);
        if (simulation.value.err !== 'BlockhashNotFound') break;
        sleep(1000);
      }
      durable({...row, outcome:'simulated', simulation_error:simulation.value.err});
      if (simulation.value.err !== null) throw Error(`simulation rejected: ${JSON.stringify(simulation.value)}`);
      pending.push({encoded, signature, row});
      emit({t:'tx',id:stage,sig:signature,state:'prepared'});
    }
    for (const p of pending) {
      durable({...p.row, outcome:'submitting'});
      const sent = performance.now();
      if (metrics.first_sent === undefined) metrics.first_sent = sent;
      if (rpc('sendTransaction', [p.encoded, {encoding:'base64', skipPreflight:true, maxRetries:3}]) !== p.signature) throw Error('signature mismatch; retain keys');
      metrics.transactions.push({signature:p.signature, sent});
      durable({...p.row, outcome:'sent'});
      emit({t:'tx',id:stage,sig:p.signature,state:'sent'});
    }
    const results = [];
    for (const p of pending) {
      const deadline = performance.now() + 150000;
      let status, seen = false;
      while (performance.now() < deadline) {
        status = rpc('getSignatureStatuses', [[p.signature], {searchTransactionHistory:true}]).value[0];
        if (!seen && status?.confirmationStatus === 'confirmed') {seen = true; emit({t:'tx',id:stage,sig:p.signature,state:'confirmed'});}
        if (status?.confirmationStatus === 'finalized') break;
        sleep(200);
      }
      if (status?.confirmationStatus !== 'finalized') throw Error('unknown transaction outcome; retain keys');
      const metadata = rpc('getTransaction', [p.signature, {encoding:'json', commitment:'finalized', maxSupportedTransactionVersion:1}]);
      if (!metadata?.meta) throw Error('finalized metadata unavailable; retain keys');
      durable({...p.row, outcome:status.err === null ? 'finalized' : 'rejected', slot:metadata.slot, fee:metadata.meta.fee, compute_units:metadata.meta.computeUnitsConsumed, metadata});
      if (status.err !== null) throw Error('finalized transaction rejected; retain keys');
      emit({t:'tx',id:stage,sig:p.signature,state:'finalized'});
      results.push('Success');
    }
    return results;
  }
  function dispatch(v) {
    metrics.calls.push({op:v.op,method:v.method,transactions:v.wires?.length});
    switch(v.op){
      case 'rpc':
        if(!['getAccountInfo','getMultipleAccounts','getProgramAccounts','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','getSignatureStatuses','getTransaction'].includes(v.method))throw Error('RPC method refused');
        if(bridge.rejectNextLane && (v.method==='getAccountInfo'||v.method==='getMultipleAccounts')){bridge.rejectNextLane=false;return {value:null};}
        return rpc(v.method,v.params);
      case 'reserve_nonce': {
        if(unhex(v.statement).length!==32||unhex(v.nonce).length!==32)throw Error('invalid nonce reservation');
        const key=v.statement+':'+v.nonce;if(reservations.has(key))return false;
        reserveRecord(unhex(v.statement),unhex(v.nonce));reservations.add(key);return true;
      }
      case 'wait': {
        const deadline=performance.now()+600000;
        while(rpc('getSlot',[{commitment:'confirmed'}])<v.slot){if(performance.now()>deadline)throw Error('slot wait timeout');sleep(1000);}return true;
      }
      default:throw Error('unknown operation');
    }
  }
  const bridge=request=>{try{return JSON.stringify({ok:dispatch(JSON.parse(request))});}catch(error){bridge.error=String(error);return JSON.stringify({error:bridge.error});}};
  bridge.balanceRpc=(method,params)=>{
    if(!['getProgramAccounts','getSignaturesForAddress','getTransaction','getAccountInfo','getMultipleAccounts','getSignatureStatuses','getMinimumBalanceForRentExemption','getBalance','getTokenAccountBalance','getBlockHeight','isBlockhashValid'].includes(method))throw Error('balance RPC method refused');
    return rpc(method,params);
  };
  bridge.poolIndex=after=>{
    const xhr=new XMLHttpRequest();xhr.open('GET',new URL('pool-index?after='+encodeURIComponent(after||''),url.href).href,false);xhr.send();
    if(xhr.status!==200)throw Error('pool index unavailable');
    const v=JSON.parse(xhr.responseText);if(!Array.isArray(v.txs))throw Error('pool index malformed');return v;
  };
  bridge.store=(key,value)=>{durable({kind:'data',key,value});saved.set(key,value);};
  bridge.load=key=>saved.get(key);
  // Encrypted OPFS storage for sensitive note metadata (salts, held notes, pending withdrawal changes).
  bridge.storeSecret=(key,value)=>{
    if(!secretBox?.seal)throw Error('secretBox seal unavailable');
    const ct=secretBox.seal(key,JSON.stringify(value));
    durable({kind:'enc-data',key,ciphertext:ct});
    encSaved.set(key,ct);
  };
  bridge.loadSecret=key=>{
    const ct=encSaved.get(key);
    if(ct===undefined)return undefined;
    if(!secretBox?.open)throw Error('secretBox open unavailable');
    try{return JSON.parse(secretBox.open(key,ct));}catch{return undefined;}
  };
  bridge.direct=message=>{const block=unhex(message);if(block[0]!==128||block[1]!==1)throw Error('deposit requires one wallet signer');durable({kind:'deposit-built',message,fee_payer:connected});return {message,connected,format:'v0'};};
  bridge.submitDirect=(signed,expected)=>{
    const wire=unhex(signed.wire),user=wire.subarray(1,65);
    const sent=unhex(signed.message);sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||!crypto.verify(connected,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('deposit signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([signed.wire],'browser-deposit',false,[signed.signature]);return signed.signature;
  };
  bridge.directSponsored=(message,feePayer)=>{const block=unhex(message);if(block[0]!==128||block[1]!==2)throw Error('sponsored deposit requires two signers');durable({kind:'deposit-built',message,fee_payer:feePayer});return {message,connected,fee_payer:feePayer,format:'v0'};};
  bridge.submitSponsored=(signed,sponsorSigHex,feePayer,expected)=>{
    const sent=unhex(signed.message),spSig=unhex(sponsorSigHex),uSig=unhex(signed.user_signature);
    sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||spSig.length!==64||uSig.length!==64)throw Error('sponsored deposit mismatch');
    if(!crypto.verify(feePayer,sent,spSig)||!crypto.verify(connected,sent,uSig))throw Error('sponsored deposit signature invalid');
    const wire=hex(concat([2],spSig,uSig,sent)),txSig=base58(spSig);
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([wire],'browser-deposit',false,[txSig]);return txSig;
  };
  bridge.finish=()=>{
    const closed=performance.now();
    durable({kind:'measurement',approved:metrics.approved,first_sent:metrics.first_sent,closed,transactions:metrics.transactions.length});
    const text=read().split('\n').filter(Boolean).map(line=>JSON.parse(line)).filter(row=>row.entry.kind==='transaction' && row.entry.outcome==='finalized').map(row=>JSON.stringify(row)).join('\n');journal?.close();nonceFile?.close();
    return {journal:text,metrics:{ledger:metrics.ledger,provider_signatures:metrics.provider_signatures,transactions_sent:metrics.transactions.length,signatures:metrics.transactions.map(t=>t.signature),calls:metrics.calls}};
  };
  return bridge;
}
