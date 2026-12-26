// Withdrawal-destination account facts (RELAYDEST.md).
//
// A withdrawal destination is read through the relayer (`POST <relayer>/account-facts`, address in the
// body) so the wallet's RPC provider never receives it. Reading it from the RPC provider happens only
// when `fallback` is true (the user's opt-in) and only after the relayer read has failed.
const TOKEN_PROGRAM='TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
const safe=n=>Number.isSafeInteger(n)&&n>=0;
export const factsValid=f=>!!f&&typeof f==='object'&&f.commitment==='finalized'&&typeof f.exists==='boolean'&&safe(f.lamports)&&safe(f.data_len)&&safe(f.rent_exempt_min_0)&&typeof f.executable==='boolean'&&(f.owner===null||typeof f.owner==='string')&&(f.token===null||(!!f.token&&typeof f.token.mint==='string'&&safe(f.token.amount)));

export function factsViaRelayer({address,relayerBase,xhr,base}){
  if(!relayerBase)throw Error('relayer unavailable');
  const x=xhr();
  x.open('POST',new URL(String(relayerBase).replace(/\/+$/,'')+'/account-facts',base).href,false);
  x.setRequestHeader('Content-Type','application/json');
  x.send(JSON.stringify({address}));
  if(x.status!==200)throw Error('relayer account facts unavailable');
  let f;try{f=JSON.parse(x.responseText);}catch{throw Error('relayer account facts malformed');}
  if(!factsValid(f))throw Error('relayer account facts malformed');
  return f;
}

export function factsViaRpc({address,rpc,base58}){
  const info=rpc('getAccountInfo',[address,{encoding:'base64',commitment:'finalized'}]);
  const rent=rpc('getMinimumBalanceForRentExemption',[0]);
  const v=info?.value;
  const out={commitment:'finalized',slot:info?.context?.slot??0,exists:!!v,lamports:0,owner:null,executable:false,data_len:0,token:null,rent_exempt_min_0:Number(rent)};
  if(v){
    const raw=Uint8Array.from(atob(v.data[0]),c=>c.charCodeAt(0));
    Object.assign(out,{lamports:Number(v.lamports),owner:v.owner,executable:!!v.executable,data_len:Math.min(raw.length,166)});
    if(v.owner===TOKEN_PROGRAM&&raw.length===165){
      let amt=0n;for(let i=7;i>=0;i--)amt=(amt<<8n)|BigInt(raw[64+i]);
      out.token={mint:base58(raw.subarray(0,32)),amount:Number(amt),state:raw[108],is_native_flag:(raw[109]|(raw[110]<<8)|(raw[111]<<16)|(raw[112]<<24))>>>0};
    }
  }
  if(!factsValid(out))throw Error('rpc account facts malformed');
  return out;
}

export function destinationFacts({address,relayerBase,fallback,xhr,rpc,base,base58}){
  try{return factsViaRelayer({address,relayerBase,xhr,base});}
  catch(e){
    if(fallback!==true)throw Error(`${e.message}. The destination is not sent to your RPC provider unless you enable reading it from the RPC.`);
    return factsViaRpc({address,rpc,base58});
  }
}
