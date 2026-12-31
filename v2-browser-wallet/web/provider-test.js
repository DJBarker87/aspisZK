// Explicit harness-only injection; the funding secret never enters the worker.
import init,{bridge_public,bridge_sign} from './pkg/v2_browser_wallet.js';
import {getWasmModule} from './flow-worker.js';
import {unhex,publicKey} from './ordinary.js';
export async function testProvider({maxSignatures=1}={}) {
  await init({module_or_path:await getWasmModule()});
  const response=await fetch('test-provider.json?role='+encodeURIComponent(new URL(location.href).searchParams.get('role')||'sender')+'&key='+encodeURIComponent(new URL(location.href).searchParams.get('key')||''),{cache:'no-store'});
  if(!response.ok)throw Error('test provider was not explicitly enabled');
  const payload=await response.json();
  const seed=unhex(payload.seed);
  const destSeed=payload.destination_seed?unhex(payload.destination_seed):null;
  const destPk=destSeed?publicKey(bridge_public(destSeed)):null;
  let signatures=0;
  return {publicKey:publicKey(bridge_public(seed)),destinationPublicKey:destPk,supportedTransactionVersions:new Set([0]),get signatureCount(){return signatures;},
    async connect(){return {publicKey:this.publicKey};},
    async signMessage(message){return {signature:bridge_sign(seed,message)};},
    async signTransaction(tx){if(++signatures>maxSignatures)throw Error('second provider signature refused');const message=tx.message.serialize();const index=tx.signatures.length===2?1:0;tx.signatures[index]=bridge_sign(seed,message);return tx;},
    async signForAccount(addr,tx){if(addr===this.publicKey.toBase58())return this.signTransaction(tx);if(destSeed&&destPk&&addr===destPk.toBase58()){if(++signatures>maxSignatures)throw Error('second provider signature refused');const message=tx.message.serialize();tx.signatures[0]=bridge_sign(destSeed,message);return tx;}throw Error('no test key for account '+addr);}};
}
