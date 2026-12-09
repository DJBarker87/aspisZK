// Runs only inside the worker. Queries depend on the Pool and public cursor,
// never on a recovered note, viewing key, spending key or derived marker.
import {flow_balance} from './pkg/demo_solflare_browser.js';
import {un58,base58} from './ordinary.js';
export {isSpendableNote,filterSpendableDisplayNotes,filterSpendableNotes,pickSpendableNote,pickReceivedNote,receivedBannerAmount,formatDuplicateNullifierWarning} from './dupnf.js';
export function creationSlot(tx,config){
 const d=config.deployment,keys=tx?.transaction?.message?.accountKeys;
 if(!keys || tx.meta?.err!==null || !Number.isSafeInteger(tx.slot) || tx.slot<0 || tx.transaction.signatures[0]!==d.pool_creation_signature)throw Error('Pool creation transaction unavailable');
 const index=keys.indexOf(d.pool_account);
 const initialized=tx.transaction.message.instructions.some(ix=>{
  const raw=un58(ix.data);
  return keys[ix.programIdIndex]===d.pool && keys[ix.accounts[0]]===d.pool_account && new TextDecoder().decode(raw.slice(0,4))==='AS8I' && base58(raw.slice(8,40))===d.mint;
 });
 if(index<0 || tx.meta.preBalances[index]!==0 || !(tx.meta.postBalances[index]>0) || !initialized)throw Error('Pool creation binding failed');
 return tx.slot;
}
export async function scanBalance(bridge,config,identity,spending){
 const started=performance.now(),calls=[];
 const rpc=(method,params)=>{const at=performance.now();let value;try{value=bridge.balanceRpc(method,params);return value;}finally{calls.push({method,params,seconds:(performance.now()-at)/1000,...(method==='getSignaturesForAddress'&&value?{returned_signatures:value.map(row=>row.signature),returned_slots:value.map(row=>row.slot)}:{})});}};
 const progress=text=>postMessage({balance_progress:text});
 const d=config.deployment;
 if(!d.pool_creation_signature || !d.pool_account)throw Error('Public Pool creation signature required');
 // A new namespace keeps pre-bound caches retained, without reusing their history.
 const key=`balance-v2-${d.pool}-${d.pool_account}-${d.pool_creation_signature}`;
 let cache=bridge.load(key)||{transactions:[],cursor:null};
 if(cache.creation_slot===undefined){
  progress('Verifying the public Pool creation transaction…');
  cache.creation_slot=creationSlot(rpc('getTransaction',[d.pool_creation_signature,{encoding:'json',commitment:'finalized',maxSupportedTransactionVersion:1}]),config);
  bridge.store(key,cache);
 }
 const lower=cache.creation_slot;
 progress(`Fetching this Pool’s eight lanes and all its nullifier markers · from slot ${lower}…`);
 const lanes=rpc('getProgramAccounts',[d.pool,{encoding:'base64',commitment:'finalized',withContext:true,filters:[{dataSize:768},{memcmp:{offset:40,bytes:d.pool_account}}]}]);
 const through=lanes.context.slot;
 // Markers are at least as recent as the lane snapshot; never miss a spend in
 // the scanned range. Concurrent later spends can conservatively reduce totals.
 const markers=rpc('getProgramAccounts',[d.pool,{encoding:'base64',commitment:'finalized',withContext:true,minContextSlot:through,filters:[{dataSize:208},{memcmp:{offset:8,bytes:d.pool_account}}]}]);
 // Migrate an interrupted pre-completeness scan by repeating its public range.
 if(cache.pending && cache.pending_complete===undefined)cache={transactions:cache.transactions,cursor:cache.cursor,creation_slot:lower};
 let pending=cache.pending||[],before=cache.before,newest=cache.newest||null;
 let base=cache.cursor;
 const cachedCount=cache.transactions.length,cachedCursor=cache.cursor;
 // Fast path: the page server's public index returns every transaction after our cursor in one request, identical for every
 // visitor (the cursor is a public signature). Anything newer than the index is still fetched below, directly.
 if(!cache.pending && bridge.poolIndex){
  try{
   progress('Fetching the Pool transaction index…');
   const ix=bridge.poolIndex(base||'');
   if(ix.found!==false){
    const fresh=ix.txs.filter(t=>t&&Number.isSafeInteger(t.slot)&&t.slot>=lower&&t.slot<=through&&t.meta&&t.transaction?.signatures?.[0]);
    if(fresh.length){cache={...cache,transactions:[...cache.transactions,...fresh],cursor:fresh.at(-1).transaction.signatures[0]};base=cache.cursor;}
   }
  }catch(error){progress('Index unavailable; scanning the chain directly…');}
 }
 for(;!cache.pending_complete;){
  progress(`Scanning all Pool program transactions · slots ${lower}–${through} · ${cache.transactions.length+pending.length} fetched…`);
  const page=rpc('getSignaturesForAddress',[config.deployment.pool,{commitment:'finalized',limit:1000,...(base?{until:base}:{}),...(before?{before}: {})}]);
  calls.at(-1).fetched_signatures=page.filter(row=>row.slot>=lower && row.slot<=through).map(row=>row.signature);
  if(!page.length)break;
  for(const row of page){
   if(row.slot>through || row.slot<lower)continue;
   if(!newest)newest=row.signature;
   const tx=rpc('getTransaction',[row.signature,{encoding:'json',commitment:'finalized',maxSupportedTransactionVersion:1}]);
   if(!tx)throw Error('Pool history unavailable. Keep the profile and retry the bulk scan.');
   pending.push(tx);
   if(pending.length%25===0){
    bridge.store(key,{...cache,pending,before:row.signature,newest,pending_complete:false});
    progress(`Scanning all Pool program transactions · slots ${lower}–${through} · ${cache.transactions.length+pending.length} fetched…`);
    await new Promise(resolve=>setTimeout(resolve,0));
   }
  }
  before=page.at(-1).signature;
  // A failed/slow scan resumes the public pagination cursor in the local ledger.
  const complete=page.length<1000 || page.some(row=>row.slot<lower);
  bridge.store(key,{...cache,pending,before,newest,pending_complete:complete});
  await new Promise(resolve=>setTimeout(resolve,0));
  if(complete)break;
 }
 const transactions=[...cache.transactions,...pending.reverse()];
 progress(`Decrypting ${transactions.length} Pool transactions in this worker…`);
 let recovered;try{recovered=JSON.parse(flow_balance(JSON.stringify(config),JSON.stringify(identity),JSON.stringify(spending),JSON.stringify(transactions),JSON.stringify([...lanes.value,...markers.value])));}catch(error){
  // Keep the last committed cursor; repeat the complete public range on retry.
  // Old page data stays in the append-only ledger for diagnosis.
  bridge.store(key,{transactions:cache.transactions,cursor:cache.cursor,creation_slot:lower});throw error;
 }
 cache={transactions,cursor:newest||base,through_slot:through,creation_slot:lower};
 if(transactions.length!==cachedCount||cache.cursor!==cachedCursor||cachedCursor===undefined)bridge.store(key,cache);
 return {...recovered,scan_seconds:(performance.now()-started)/1000,rpc_calls:calls,through_slot:through,cursor:cache.cursor};
}
