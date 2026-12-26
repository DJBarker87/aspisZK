// Local encrypted storage of the recovery-phrase master (default mode only).
// The AES-GCM key is a non-extractable CryptoKey kept in IndexedDB next to the ciphertext, so
// the stored bytes are unreadable if the database file is copied out of the browser profile.
// It does not protect against code running in this origin: the recovery phrase is the backup.
const DB='aspis-keys-v1',STORE='seeds',ID='default';
const open=()=>new Promise((res,rej)=>{
  const r=indexedDB.open(DB,1);
  r.onupgradeneeded=()=>r.result.createObjectStore(STORE,{keyPath:'id'});
  r.onsuccess=()=>res(r.result);r.onerror=()=>rej(r.error);
});
const tx=async(mode,fn)=>{const db=await open();try{return await new Promise((res,rej)=>{const t=db.transaction(STORE,mode);const q=fn(t.objectStore(STORE));t.oncomplete=()=>res(q?.result);t.onerror=()=>rej(t.error);});}finally{db.close();}};
const hex=b=>Array.from(b,x=>x.toString(16).padStart(2,'0')).join('');
const unhex=s=>Uint8Array.from(s.match(/../g),h=>parseInt(h,16));
export async function saveMaster(masterHex){
  const key=await crypto.subtle.generateKey({name:'AES-GCM',length:256},false,['encrypt','decrypt']);
  const iv=crypto.getRandomValues(new Uint8Array(12));
  const ct=new Uint8Array(await crypto.subtle.encrypt({name:'AES-GCM',iv,additionalData:new TextEncoder().encode(ID)},key,unhex(masterHex)));
  await tx('readwrite',s=>s.put({id:ID,key,iv:hex(iv),ct:hex(ct)}));
}
export async function hasMaster(){try{return !!(await tx('readonly',s=>s.get(ID)));}catch{return false;}}
export async function loadMaster(){
  const rec=await tx('readonly',s=>s.get(ID));if(!rec)return null;
  const pt=await crypto.subtle.decrypt({name:'AES-GCM',iv:unhex(rec.iv),additionalData:new TextEncoder().encode(ID)},rec.key,unhex(rec.ct));
  return hex(new Uint8Array(pt));
}
export async function forgetMaster(){await tx('readwrite',s=>s.delete(ID));}
