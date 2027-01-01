// Aspis V2 worker RPC and OPFS ledger bridge.
//
// - Uses isolated OPFS directory `'aspis-v2-rpc-bridge'` (separate from V1's `'aspis-rpc-bridge'`,
//   matching the `'aspis-v2-rpc-bridge'` Web Lock, Defect D6).
// - Scan legacy records and append new reservations under the same Web Lock.
// - Never generates or persists unused Ed25519 `session` private keys (Defect D6).
// - Encrypts sensitive cached note data (`storeSecret`/`loadSecret`) via ChaCha20-Poly1305 under
//   the RAM-only `change_key` before writing `ledger.jsonl`, and strips `nullifier_key` (`"key"`)
//   so neither spending keys nor plaintext note salts are persisted in OPFS (Defect D6).
import {hex,unhex,concat,le,base58,validateEndpoint,sameDeposit,ML_DSA_44_TYPED_SIG_LEN,MAX_V2_WIRE_BYTES} from './ordinary.js';
const sleep=ms=>{const end=performance.now()+ms;while(performance.now()<end){}};
import {openNonces} from './nonce.js';
import {destinationFacts} from './dest-facts.js';
const b64=b=>{let s='';for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.subarray(i,i+8192));return btoa(s);};

export async function createRpcBridge(endpoint, crypto, connected, run, onEvent, secretBox) {
  const emit=e=>{try{onEvent?.(e);}catch{}};
  const stageFor=label=>label==='browser-deposit'?'send':'upload';
  const url=validateEndpoint(endpoint);
  let journal, memory='', dir, nonces;
  const durableAvailable=typeof navigator.storage?.getDirectory==='function';
  if(durableAvailable){
    const root=await navigator.storage.getDirectory();
    dir=await root.getDirectoryHandle('aspis-v2-rpc-bridge',{create:true});
    const file=await dir.getFileHandle('ledger.jsonl',{create:true});
    journal=await file.createSyncAccessHandle();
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

  if (dir) {
    try { nonces = await openNonces(dir, crypto, reservations); }
    catch (error) { journal.close(); throw error; }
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
        sleep(100);
      }
      if (status?.confirmationStatus !== 'finalized') throw Error('unknown transaction outcome; retain keys');
      const metadata = rpc('getTransaction', [p.signature, {encoding:'json', commitment:'finalized', maxSupportedTransactionVersion:2}]);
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
      case 'rpc': {
        if(!['getAccountInfo','getMultipleAccounts','getProgramAccounts','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','getSignatureStatuses','getTransaction'].includes(v.method))throw Error('RPC method refused');
        if(bridge.rejectNextLane && (v.method==='getAccountInfo'||v.method==='getMultipleAccounts')){bridge.rejectNextLane=false;return {value:null};}
        let params = v.params;
        if(bridge.settleConfirmed && (v.method==='getProgramAccounts'||v.method==='getMultipleAccounts'||v.method==='getAccountInfo') && Array.isArray(params) && params[1] && typeof params[1]==='object' && params[1].commitment==='finalized'){
          params = [params[0], {...params[1], commitment:'confirmed'}, ...params.slice(2)];
        }
        return rpc(v.method,params);
      }
      case 'account_facts':
        if(typeof v.address!=='string')throw Error('invalid account facts request');
        return bridge.destinationFacts(v.address);
      case 'reserve_nonce': {
        if(unhex(v.statement).length!==32||unhex(v.nonce).length!==32)throw Error('invalid nonce reservation');
        if (!nonces) throw Error('durable nonce store unavailable');
        return nonces.reserve(unhex(v.statement),unhex(v.nonce));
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
  // Confirmed slot, read when a payment's expiry slot is chosen (client R12, expiry.js).
  bridge.currentSlot=()=>Number(rpc('getSlot',[{commitment:'confirmed'}]));
  // Destination account facts (RELAYDEST.md): the relayer answers, and the RPC provider is asked only on the user's opt-in.
  bridge.relayerBase=null;bridge.rpcDestinationFallback=false;bridge.settleConfirmed=false;
  const xhrFactory=()=>new XMLHttpRequest();
  bridge.destinationFacts=address=>destinationFacts({address,relayerBase:bridge.relayerBase,fallback:bridge.rpcDestinationFallback,xhr:xhrFactory,rpc,base:self.location.href,base58});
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
  bridge.direct=message=>{const block=unhex(message);if(block[0]!==0x82||block[1]!==1)throw Error('deposit requires one v2 ML-DSA-44 wallet signer');durable({kind:'deposit-built',message,fee_payer:connected});return {message,connected,format:'v2'};};
  bridge.submitDirect=(signed,expected)=>{
    const wire=unhex(signed.wire),sent=unhex(signed.message);
    sameDeposit(sent,unhex(expected));
    const user=wire.subarray(sent.length);
    if(signed.provider_signatures!==1||wire.length>MAX_V2_WIRE_BYTES||user.length!==ML_DSA_44_TYPED_SIG_LEN||user[0]!==0x01)throw Error('v2 ML-DSA-44 deposit wire mismatch');
    if(!crypto.verify(connected,sent,user)||signed.wire!==hex(concat(sent,user))||signed.signature!==crypto.txid(sent))throw Error('v2 ML-DSA-44 deposit signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([signed.wire],'browser-deposit',false,[signed.signature]);return signed.signature;
  };
  bridge.directSponsored=(message,feePayer)=>{const block=unhex(message);if(block[0]!==0x82||block[1]!==2)throw Error('sponsored deposit requires two v2 ML-DSA-44 signers');durable({kind:'deposit-built',message,fee_payer:feePayer});return {message,connected,fee_payer:feePayer,format:'v2'};};
  bridge.submitSponsored=(signed,sponsorSigHex,feePayer,expected)=>{
    const sent=unhex(signed.message),spSig=unhex(sponsorSigHex),uSig=unhex(signed.user_signature);
    sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||spSig.length!==ML_DSA_44_TYPED_SIG_LEN||uSig.length!==ML_DSA_44_TYPED_SIG_LEN||spSig[0]!==0x01||uSig[0]!==0x01)throw Error('v2 ML-DSA-44 sponsored deposit mismatch');
    if(!crypto.verify(feePayer,sent,spSig)||!crypto.verify(connected,sent,uSig))throw Error('v2 ML-DSA-44 sponsored deposit signature invalid');
    const rawWire=concat(sent,spSig,uSig);
    if(rawWire.length>MAX_V2_WIRE_BYTES)throw Error('v2 sponsored deposit exceeds 8192 bytes');
    const wire=hex(rawWire),txSig=crypto.txid(sent);
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([wire],'browser-deposit',false,[txSig]);return txSig;
  };
  const SELF_SUBMIT_METHODS=['getLatestBlockhash','getMinimumBalanceForRentExemption','getAccountInfo','getBalance','sendTransaction','getSignatureStatuses','getTransaction'];
  bridge.selfSubmitRpc=(method,params)=>{
    if(!SELF_SUBMIT_METHODS.includes(method))throw Error('self-submit RPC method refused');
    return rpc(method,params);
  };
  bridge.selfSubmitRpcAsync=async(method,params)=>{
    if(!SELF_SUBMIT_METHODS.includes(method))throw Error('self-submit RPC method refused');
    const resp=await fetch(url.href,{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({jsonrpc:'2.0',id:1,method,params})});
    if(!resp.ok)throw Error(`RPC ${method} transport failed`);
    const result=await resp.json();
    if(result.id!==1||result.error||!Object.hasOwn(result,'result'))throw Error(`RPC ${method} rejected: ${JSON.stringify(result.error)}`);
    return result.result;
  };
  bridge.submitSelfFund=(signed,expected,expectedSigner)=>{
    const signerAddr=expectedSigner||connected;
    const wire=unhex(signed.wire),sent=unhex(signed.message);
    const user=wire.subarray(sent.length);
    if(hex(sent)!==hex(unhex(expected))||signed.provider_signatures!==1||wire.length>MAX_V2_WIRE_BYTES||user.length!==ML_DSA_44_TYPED_SIG_LEN||user[0]!==0x01||!crypto.verify(signerAddr,sent,user)||signed.wire!==hex(concat(sent,user))||signed.signature!==crypto.txid(sent))throw Error('self-submit v2 ML-DSA-44 fund signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    const enc=b64(wire);
    if(rpc('sendTransaction',[enc,{encoding:'base64',skipPreflight:false,preflightCommitment:'confirmed',maxRetries:5}])!==signed.signature)throw Error('fund signature mismatch');
    const deadline=performance.now()+120000;
    while(performance.now()<deadline){
      const st=rpc('getSignatureStatuses',[[signed.signature],{searchTransactionHistory:true}]).value[0];
      if(st&&st.err!==null)throw Error('self-submit fund failed: '+JSON.stringify(st.err));
      if(st&&(st.confirmationStatus==='confirmed'||st.confirmationStatus==='finalized')){metrics.transactions.push({signature:signed.signature,sent:performance.now()});return signed.signature;}
      sleep(100);
    }
    throw Error('self-submit fund timeout');
  };
  bridge.finish=()=>{
    const closed=performance.now();
    durable({kind:'measurement',approved:metrics.approved,first_sent:metrics.first_sent,closed,transactions:metrics.transactions.length});
    const text=read().split('\n').filter(Boolean).map(line=>JSON.parse(line)).filter(row=>row.entry.kind==='transaction' && row.entry.outcome==='finalized').map(row=>JSON.stringify(row)).join('\n');journal?.close();nonces?.close();
    return {journal:text,metrics:{ledger:metrics.ledger,provider_signatures:metrics.provider_signatures,transactions_sent:metrics.transactions.length,signatures:metrics.transactions.map(t=>t.signature),calls:metrics.calls}};
  };
  return bridge;
}
