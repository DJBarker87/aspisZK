// All writes share this origin-wide, exclusively locked journal. Nonce reservations go to a separate file of fixed
// size (nonces.bin): it is created at full size the first time the page starts, before any secret exists, and never
// grows, so after start a reservation fails only when the fixed capacity is used up or on a device-level write or
// flush error, never because other journal entries (whose sizes depend on note data) used up the storage quota.
import {hex,unhex,concat,le,base58,transferMessage,validateEndpoint,sameDeposit} from './ordinary.js';
const sleep=ms=>{const end=performance.now()+ms;while(performance.now()<end){}};
// nonces.bin: NONCE_CAPACITY records of NONCE_RECORD bytes: statement (32), nonce (32), slot index (u64 LE), and the first
// 8 bytes of the hash of those 72 bytes. An all-zero record is free. A record whose check bytes do not match cannot be
// told apart from a damaged record of a nonce that was used, so the page stops, as it does for a damaged journal.
const NONCE_RECORD=80, NONCE_CAPACITY=65536;
const b64=b=>{let s='';for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.subarray(i,i+8192));return btoa(s);};
export async function createRpcBridge(endpoint, crypto, connected, run, onEvent) {
  // Progress events for the page. Display only: a failure here never touches the flow.
  const emit=e=>{try{onEvent?.(e);}catch{}};
  let batchNo=0;
  const stageFor=label=>{switch(label){case 'allowance-transfer':return 'approve';case 'browser-deposit':return 'send';case 'payment-open':batchNo=0;return 'upload';case 'session-sweep':return 'settle';case 'ata-create':return 'approve';default:batchNo++;return batchNo===1?'upload':batchNo===2?'verify':'settle';}};
  const url=validateEndpoint(endpoint);
  let journal, memory='', nonceFile, nonceNext=0;
  // Unsupported OPFS alone permits the explicit demo fallback. Permission, open,
  // corruption, quota and flush errors in available OPFS always fail closed.
  const durableAvailable=typeof navigator.storage?.getDirectory==='function';
  if(durableAvailable){
    const root=await navigator.storage.getDirectory();
    const dir=await root.getDirectoryHandle('aspis-rpc-bridge',{create:true});
    const file=await dir.getFileHandle('ledger.jsonl',{create:true});
    journal=await file.createSyncAccessHandle();
    nonceFile=await (await dir.getFileHandle('nonces.bin',{create:true})).createSyncAccessHandle();
    // Created once at full size; a file of any other size is not ours to repair.
    if(nonceFile.getSize()===0){nonceFile.truncate(NONCE_CAPACITY*NONCE_RECORD);nonceFile.flush();}
    if(nonceFile.getSize()!==NONCE_CAPACITY*NONCE_RECORD)throw Error('nonce file has the wrong size; retain keys and reconcile');
  }
  const read=()=>{if(!journal)return memory;const data=new Uint8Array(journal.getSize());if(journal.read(data,{at:0})!==data.length)throw Error('journal read failed');return new TextDecoder('utf-8',{fatal:true}).decode(data);};
  const saved=new Map();
  const keys=new Map(), reservations=new Set(), approvals=new Set();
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
    if(v.kind==='key'){
      const seed=unhex(v.secret);if(seed.length!==32||crypto.publicKey(seed)!==v.public||keys.has(v.public))throw Error('journal key mismatch');keys.set(v.public,seed);
    }
    if(v.kind==='nonce') {const key=v.statement+':'+v.nonce;if(reservations.has(key))throw Error('duplicate journal nonce');reservations.add(key);}
    if(v.kind==='session'){if(approvals.has(v.nonce))throw Error('duplicate approval nonce');const secret=unhex(v.secret);if(secret.length!==32||crypto.publicKey(secret)!==v.public||keys.has(v.public))throw Error('session integrity failure');keys.set(v.public,secret);approvals.add(v.nonce);}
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
  // One nonce record: written into the next slot and flushed. The slot is used up even when the write fails.
  function reserveRecord(statement,nonce){
    if(!nonceFile)return;   // in-memory demo fallback: the reservation set alone, as for the journal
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
  // Session secret and nonce are flushed together before any proof or transfer build.
  const seed=globalThis.crypto.getRandomValues(new Uint8Array(32));
  const nonce=globalThis.crypto.getRandomValues(new Uint8Array(32));
  const session=crypto.publicKey(seed);
  if(keys.has(session)||approvals.has(hex(nonce)))throw Error('CSPRNG collision');
  durable({kind:'session',public:session,secret:hex(seed),nonce:hex(nonce),refund_destination:connected});
  approvals.add(hex(nonce));keys.set(session,seed);
  metrics.session=session;metrics.refund_destination=connected;
  let authorization, approved=false;
  function rpc(method, params) {
    const xhr = new XMLHttpRequest();
    xhr.open('POST', url.href, false);
    xhr.setRequestHeader('Content-Type', 'application/json');
    xhr.send(JSON.stringify({jsonrpc:'2.0', id:1, method, params}));
    if (xhr.status !== 200) throw Error('RPC transport failed');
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
        if(!['getAccountInfo','getMinimumBalanceForRentExemption','getLatestBlockhash','getBalance','getSlot','getFeeForMessage','getSignatureStatuses','getTransaction'].includes(v.method))throw Error('RPC method refused');
        if(bridge.rejectNextLane && v.method==='getAccountInfo'){bridge.rejectNextLane=false;return {value:null};}
        return rpc(v.method,v.params);
      case 'reserve_nonce': {
        if(unhex(v.statement).length!==32||unhex(v.nonce).length!==32)throw Error('invalid nonce reservation');
        const key=v.statement+':'+v.nonce;if(reservations.has(key))return false;
        reserveRecord(unhex(v.statement),unhex(v.nonce));reservations.add(key);return true;
      }
      case 'approve_session': {
        if(approved||!authorization||v.request!==authorization.request||v.allowance!==authorization.allowance||v.calls!==authorization.calls)throw Error('approval binding mismatch');
        metrics.approved=performance.now();
        durable({kind:'approval',request:v.request,allowance:v.allowance,calls:v.calls,memo:authorization.memo,format:'v0',provider_signatures:1});
        sendMany([authorization.wire],'allowance-transfer',false,[authorization.signature]);
        if(rpc('getBalance',[session,{commitment:'finalized'}]).value!==v.allowance)throw Error('allowance not exact');
        approved=true;
        return true;
      }
      case 'retain': {
        const secret=unhex(v.secret);
        if(secret.length!==32||crypto.publicKey(secret)!==v.public||keys.has(v.public))throw Error('invalid or duplicate key');
        durable({kind:'key',public:v.public,secret:v.secret});keys.set(v.public,secret);return true;
      }
      case 'retain_plan':durable({kind:'recovery',instructions:v.instructions});return true;
      case 'sign_session':
        if(!approved)throw Error('session not approved');
        return hex(crypto.sign(seed,unhex(v.message)));
      case 'batch':
        if(!approved)throw Error('session not approved');
        return sendMany(v.wires,v.label||'payment',v.negative||false,v.signatures);
      case 'wait': {
        const deadline=performance.now()+600000;
        while(rpc('getSlot',[{commitment:'confirmed'}])<v.slot){if(performance.now()>deadline)throw Error('slot wait timeout');sleep(1000);}return true;
      }
      default:throw Error('unknown operation');
    }
  }
  const bridge=request=>{try{return JSON.stringify({ok:dispatch(JSON.parse(request))});}catch(error){bridge.error=String(error);return JSON.stringify({error:bridge.error});}};
  bridge.balanceRpc=(method,params)=>{
    if(!['getProgramAccounts','getSignaturesForAddress','getTransaction','getAccountInfo','getSignatureStatuses','getMinimumBalanceForRentExemption','getBalance'].includes(method))throw Error('balance RPC method refused');
    return rpc(method,params);
  };
  // The page server's public index of every finalized Pool transaction after a public cursor signature (same answer for everyone).
  bridge.poolIndex=after=>{
    const xhr=new XMLHttpRequest();xhr.open('GET',new URL('pool-index?after='+encodeURIComponent(after||''),url.href).href,false);xhr.send();
    if(xhr.status!==200)throw Error('pool index unavailable');
    const v=JSON.parse(xhr.responseText);if(!Array.isArray(v.txs))throw Error('pool index malformed');return v;
  };
  bridge.session=session;
  bridge.store=(key,value)=>{durable({kind:'data',key,value});saved.set(key,value);};
  bridge.load=key=>saved.get(key);
  // Native SOL deposit: the connected wallet is the sole signer and fee payer.
  bridge.direct=message=>{const block=unhex(message);if(block[0]!==128||block[1]!==1)throw Error('deposit requires one wallet signer');durable({kind:'deposit-built',message,fee_payer:connected});return {message,connected,format:'v0'};};
  bridge.submitDirect=(signed,expected)=>{
    const wire=unhex(signed.wire),user=wire.subarray(1,65);
    const sent=unhex(signed.message);sameDeposit(sent,unhex(expected));
    if(signed.provider_signatures!==1||!crypto.verify(connected,sent,user)||signed.wire!==hex(concat([1],user,sent))||signed.signature!==base58(user))throw Error('deposit signature mismatch');
    metrics.provider_signatures=1;metrics.approved=performance.now();
    sendMany([signed.wire],'browser-deposit',false,[signed.signature]);approved=true;return signed.signature;
  };
  bridge.prepareApproval=terms=>{
    if(authorization)throw Error('authorization already built');
    const request=unhex(terms.request);
    const preimage=concat(new TextEncoder().encode('aspis-demo-payment-approval-v1'),nonce,le(request.length,4),request,le(terms.allowance,8),le(terms.calls,4));
    const memo=hex(crypto.hash(preimage));
    const block=rpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
    const message=transferMessage(connected,session,terms.allowance,block,memo);
    authorization={...terms,memo,blockhash:block,message:hex(message)};
    durable({kind:'approval-built',...authorization,format:'v0'});
    return {...authorization,session,connected,format:'v0'};
  };
  bridge.acceptApproval=signed=>{
    if(!authorization||authorization.wire||signed.message!==authorization.message||signed.provider_signatures!==1)throw Error('signed approval mismatch');
    const message=unhex(authorization.message),sig=unhex(signed.wire).subarray(1,65);
    if(!crypto.verify(connected,message,sig)||signed.wire!==hex(concat([1],sig,message))||signed.signature!==base58(sig))throw Error('signed approval invalid');
    Object.assign(authorization,signed);metrics.provider_signatures=1;
    durable({kind:'provider-signed',wire:signed.wire,signature:signed.signature});
  };
  bridge.sweep=()=>{
    if(!approved)return;
    const balance=rpc('getBalance',[session,{commitment:'finalized'}]).value;
    if(balance){
      const block=rpc('getLatestBlockhash',[{commitment:'confirmed'}]).value.blockhash;
      const provisional=transferMessage(session,connected,balance,block);
      const fee=rpc('getFeeForMessage',[b64(provisional),{commitment:'confirmed'}]).value;
      if(!Number.isSafeInteger(fee)||balance<fee)throw Error('cannot sweep; retain session key');
      const message=transferMessage(session,connected,balance-fee,block),sig=crypto.sign(seed,message);
      sendMany([hex(concat([1],sig,message))],'session-sweep',false,[base58(sig)]);
      metrics.sweep_signature=base58(sig);metrics.swept_lamports=balance-fee;
    }
    metrics.session_balance=rpc('getBalance',[session,{commitment:'finalized'}]).value;
    metrics.session=session;metrics.refund_destination=connected;
    if(metrics.session_balance!==0)throw Error('nonzero session balance; retain key');
    durable({kind:'sweep',session,balance:metrics.session_balance,signature:metrics.sweep_signature,refund_destination:connected});
  };
  bridge.finish=()=>{
    const closed=performance.now();
    durable({kind:'measurement',approved:metrics.approved,first_sent:metrics.first_sent,closed,transactions:metrics.transactions.length});
    // Recovery keys and note openings stay in OPFS. Only already-public finalized
    // transaction metadata is exported for the native rehearsal checks.
    const text=read().split('\n').filter(Boolean).map(line=>JSON.parse(line)).filter(row=>row.entry.kind==='transaction' && row.entry.outcome==='finalized').map(row=>JSON.stringify(row)).join('\n');journal?.close();nonceFile?.close();
    return {journal:text,metrics:{...metrics,transactions:undefined,approved:undefined,first_sent:undefined,approval_to_first_sent_s:(metrics.first_sent-metrics.approved)/1000,approval_to_settled_closed_s:(closed-metrics.approved)/1000,transactions_sent:metrics.transactions.length,signatures:metrics.transactions.map(t=>t.signature)}};
  };
  return bridge;
}
