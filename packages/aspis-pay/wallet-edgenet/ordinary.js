// Small ordinary v0 transaction boundary for Aspis V2. No proof or nonce enters these bytes.
export const hex = b => Array.from(b, x=>x.toString(16).padStart(2,'0')).join('');
export const unhex = s => {
  if (typeof s !== 'string' || !/^(?:[0-9a-f]{2})*$/i.test(s)) throw Error('invalid hex');
  return Uint8Array.from(s.match(/../g)||[],x=>parseInt(x,16));
};
export const concat = (...parts) => Uint8Array.from(parts.flatMap(p=>Array.from(p)));
const alphabet='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
export function un58(s) {
  let n=0n;
  for (const c of s) {const d=alphabet.indexOf(c);if(d<0) throw Error('invalid address'); n=n*58n+BigInt(d);}
  const out=[]; while(n) {out.unshift(Number(n&255n));n>>=8n;}
  return Uint8Array.from([...Array(s.length-s.replace(/^1+/,'').length).fill(0),...out]);
}
export function base58(bytes) {
  let n=0n;for(const b of bytes)n=n*256n+BigInt(b);
  let out='';while(n){out=alphabet[Number(n%58n)]+out;n/=58n;}
  for(const b of bytes){if(b!==0)break;out='1'+out;}return out;
}
export function le(value, size) {let n=BigInt(value);const out=[];for(let i=0;i<size;i++){out.push(Number(n&255n));n>>=8n;}if(n)throw Error('integer overflow');return Uint8Array.from(out);}
export function publicKey(value) {return {toBase58:()=>value,toString:()=>value,toBytes:()=>un58(value),toBuffer:()=>un58(value),equals:other=>other.toString()===value};}
export const ML_DSA_44_TYPED_SIG_LEN = 3734;
export const MAX_V2_WIRE_BYTES = 8192;
export function transaction(message) {
  const bytes=message.slice();
  if(bytes[0]===0x82){
    return {version:2,message:{version:2,serialize:()=>bytes.slice()},signatures:Array.from({length:bytes[1]},()=>new Uint8Array(ML_DSA_44_TYPED_SIG_LEN)),
      serialize(){return concat(this.message.serialize(),...this.signatures);}};
  }
  return {version:0,message:{version:0,serialize:()=>bytes.slice()},signatures:Array.from({length:bytes[1]},()=>new Uint8Array(64)),
    serialize(){return concat([this.signatures.length],...this.signatures,this.message.serialize());}};
}
export function transferMessage(from,to,lamports,blockhash,memo) {
  const keys=[from,to,'11111111111111111111111111111111'];
  if(memo)keys.push('MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr');
  const addresses=keys.map(un58);if(addresses.some(b=>b.length!==32)||un58(blockhash).length!==32)throw Error('address length');
  const transfer=concat([2,2,0,1,12],le(2,4),le(lamports,8));
  const mem=memo?new TextEncoder().encode(memo):null;
  if(mem&&mem.length!==64)throw Error('memo digest length');
  return concat([128,1,0,keys.length-2,keys.length],...addresses,un58(blockhash),[memo?2:1],transfer,...(mem?[[3,1,0,mem.length],mem]:[]),[0]);
}
export function checkedSigned(signed, expected, payer, verify, txidFn) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual||hex(actual)!==hex(expected))throw Error('provider changed the approved message');
  const sig=signed.signatures?.[0];
  const signature=sig instanceof Uint8Array?sig:sig?.signature;
  if(actual[0]===0x82){
    if(!signature||signature.length!==ML_DSA_44_TYPED_SIG_LEN||signature[0]!==0x01||!verify(payer,expected,signature))throw Error('provider ML-DSA-44 signature invalid');
    const wire=signed.serialize();
    if(wire.length>MAX_V2_WIRE_BYTES||hex(wire)!==hex(concat(expected,signature)))throw Error('provider v2 wire changed');
    return {wire:hex(wire),signature:txidFn(expected),wire_bytes:wire.length};
  }
  if(!signature||signature.length!==64||!verify(payer,expected,signature))throw Error('provider signature invalid');
  const wire=signed.serialize();
  if(hex(wire)!==hex(concat([1],signature,expected)))throw Error('provider wire changed');
  return {wire:hex(wire),signature:base58(signature)};
}
export function validateEndpoint(endpoint) {
  const url=new URL(endpoint);
  if(url.username||url.password||!((url.protocol==='http:'&&['127.0.0.1','localhost','[::1]'].includes(url.hostname))||url.protocol==='https:'))throw Error('RPC endpoint requires HTTPS or loopback');
  return url;
}

// A wallet may add its own priority fee and reorder non-signer account keys (Solflare does both).
// Both 1-signer native SOL deposits and 2-signer sponsored SPL deposits are accepted only when the
// v0 message preserves exact signer headers, signer keys, blockhash, sorted account-key set, and
// identical non-price instructions (in the same order with identical accounts, privileges, and data),
// allowing at most one SetComputeUnitPrice instruction bounded by MAX_PRIORITY_LAMPORTS (native) or
// MAX_SPONSOR_PRIORITY_LAMPORTS (sponsored SPL, matching relayer_v2).
export const MAX_PRIORITY_LAMPORTS=2_000_000n;
export const MAX_SPONSOR_PRIORITY_LAMPORTS=100_000n;
const COMPUTE_BUDGET='ComputeBudget111111111111111111111111111111';
export function decodeMessageV0(bytes) {
  let at=0;const byte=()=>{if(at>=bytes.length)throw Error('message truncated');return bytes[at++];};
  const take=n=>{if(at+n>bytes.length)throw Error('message truncated');const out=bytes.slice(at,at+n);at+=n;return out;};
  const short=()=>{let v=0;for(let i=0;i<3;i++){const b=byte();v|=(b&127)<<(7*i);if(b<128){if(i&&b===0)throw Error('message length encoding');return v;}}throw Error('message length encoding');};
  if(byte()!==128)throw Error('message version');
  const signers=byte(),readonlySigned=byte(),readonlyUnsigned=byte(),count=short();
  const keys=Array.from({length:count},()=>base58(take(32))),blockhash=base58(take(32));
  if(new Set(keys).size!==count||signers<1||readonlySigned>=signers||signers+readonlyUnsigned>count)throw Error('message header');
  const account=i=>{if(i>=count)throw Error('message account index');return {key:keys[i],signer:i<signers,writable:i<signers?i<signers-readonlySigned:i<count-readonlyUnsigned};};
  const instructions=Array.from({length:short()},()=>{const program=account(byte()).key;const accounts=Array.from(take(short()),account);return {program,accounts,data:hex(take(short()))};});
  if(short()!==0)throw Error('message lookup tables');
  if(at!==bytes.length)throw Error('message trailing bytes');
  return {signers,readonlySigned,readonlyUnsigned,payer:keys[0],keys,blockhash,instructions};
}
export function sameDeposit(actual, expected) {
  if(hex(actual)===hex(expected))return;
  const changed=why=>{throw Error('wallet changed the deposit: '+why);};
  const a=decodeMessageV0(actual),e=decodeMessageV0(expected);
  if(a.signers!==e.signers||(a.signers!==1&&a.signers!==2)||a.readonlySigned!==e.readonlySigned||a.payer!==e.payer)changed('signer');
  if(a.signers===2&&a.keys[1]!==e.keys[1])changed('co-signer');
  if(a.blockhash!==e.blockhash)changed('blockhash');
  if([...a.keys].sort().join()!==[...e.keys].sort().join())changed('accounts');
  const isPrice=i=>i.program===COMPUTE_BUDGET&&i.accounts.length===0&&/^03[0-9a-f]{16}$/.test(i.data);
  if(e.instructions.some(isPrice))changed('fee already set');
  const prices=a.instructions.filter(isPrice),rest=a.instructions.filter(i=>!isPrice(i));
  if(prices.length>1||JSON.stringify(rest)!==JSON.stringify(e.instructions))changed('instructions');
  if(prices.length){
    const little=h=>BigInt('0x'+h.match(/../g).reverse().join(''));
    const limits=e.instructions.filter(i=>i.program===COMPUTE_BUDGET&&/^02[0-9a-f]{8}$/.test(i.data));
    if(limits.length!==1)changed('compute limit');
    const cap=a.signers===2?MAX_SPONSOR_PRIORITY_LAMPORTS:MAX_PRIORITY_LAMPORTS;
    if(little(prices[0].data.slice(2))*little(limits[0].data.slice(2))>cap*1_000_000n)changed('priority fee too high');
  }
}
export function checkedDeposit(signed, expected, payer, verify, txidFn) {
  const actual=signed.message?.serialize?.() || signed.serializeMessage?.();
  if(!actual)throw Error('provider returned no message');
  sameDeposit(actual,expected);
  if(actual[0]===0x82&&actual[1]===2){
    const s1=signed.signatures?.[1];
    const sig1=s1 instanceof Uint8Array?s1:s1?.signature;
    if(!sig1||sig1.length!==ML_DSA_44_TYPED_SIG_LEN||sig1[0]!==0x01||!verify(payer,actual,sig1))throw Error('provider sponsored ML-DSA-44 signature invalid');
    return {wire:hex(signed.serialize()),signature:txidFn(actual),user_signature:hex(sig1),message:hex(actual),sponsored:true};
  }
  if(actual[0]===128&&actual[1]===2){
    const s1=signed.signatures?.[1];
    const sig1=s1 instanceof Uint8Array?s1:s1?.signature;
    if(!sig1||sig1.length!==64||!verify(payer,actual,sig1))throw Error('provider sponsored signature invalid');
    return {wire:hex(signed.serialize()),signature:base58(sig1),user_signature:hex(sig1),message:hex(actual),sponsored:true};
  }
  return {...checkedSigned(signed,actual,payer,verify,txidFn),message:hex(actual)};
}
