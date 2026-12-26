// Node test for web/dest-facts.js (RELAYDEST.md). Run: node v2-browser-wallet/test/dest-facts-v2.test.mjs
import assert from 'node:assert/strict';
import {destinationFacts,factsValid} from '../web/dest-facts.js';

const DEST='9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin';
const good={commitment:'finalized',slot:9,exists:true,lamports:5000000,owner:'11111111111111111111111111111111',executable:false,data_len:0,token:null,rent_exempt_min_0:890880};
const base58=b=>'B58:'+Array.from(b.subarray(0,2)).join(',');
function xhrFor(status,body,log){return()=>({open(m,u,a){log.push({m,u,a});},setRequestHeader(){},send(b){log.push({body:b});},status,responseText:typeof body==='string'?body:JSON.stringify(body)});}

// relayer answers: one POST, body holds only the address, the RPC is never called
{
  const log=[],calls=[];
  const f=destinationFacts({address:DEST,relayerBase:'/relay/',fallback:false,xhr:xhrFor(200,good,log),rpc:(m)=>{calls.push(m);},base:'http://localhost/demo/',base58});
  assert.deepEqual(f,good);
  assert.equal(log[0].m,'POST');assert.equal(log[0].u,'http://localhost/relay/account-facts');assert.equal(log[0].a,false);
  assert.deepEqual(JSON.parse(log[1].body),{address:DEST});
  assert.equal(calls.length,0);
}
// relayer unavailable, no opt-in: refuse, RPC never called, message names the choice
for(const [status,body] of [[503,{error:'x'}],[404,'nf'],[200,'not json'],[200,{...good,commitment:'confirmed'}],[200,{...good,lamports:'5'}],[200,{...good,token:{mint:5,amount:1}}]]){
  const calls=[];
  assert.throws(()=>destinationFacts({address:DEST,relayerBase:'/relay',fallback:false,xhr:xhrFor(status,body,[]),rpc:m=>{calls.push(m);},base:'http://localhost/',base58}),/not sent to your RPC provider/);
  assert.equal(calls.length,0,'RPC called without opt-in');
}
// no relayer configured, no opt-in
assert.throws(()=>destinationFacts({address:DEST,relayerBase:null,fallback:false,xhr:xhrFor(200,good,[]),rpc:()=>{throw Error('rpc');},base:'http://localhost/',base58}),/relayer unavailable/);
// fallback must be exactly true
assert.throws(()=>destinationFacts({address:DEST,relayerBase:'/r',fallback:'yes',xhr:xhrFor(503,'',[]),rpc:()=>{throw Error('rpc');},base:'http://localhost/',base58}),/not sent to your RPC provider/);
// opt-in: RPC is read for the account and the rent minimum, result has the relayer's shape
{
  const calls=[];
  const rpc=(m,p)=>{calls.push([m,p]);return m==='getAccountInfo'?{context:{slot:3},value:{lamports:7,owner:'11111111111111111111111111111111',executable:false,data:['','base64']}}:890880;};
  const f=destinationFacts({address:DEST,relayerBase:'/r',fallback:true,xhr:xhrFor(503,'',[]),rpc,base:'http://localhost/',base58});
  assert.equal(f.exists,true);assert.equal(f.lamports,7);assert.equal(f.data_len,0);assert.equal(f.rent_exempt_min_0,890880);assert.ok(factsValid(f));
  assert.deepEqual(calls.map(c=>c[0]),['getAccountInfo','getMinimumBalanceForRentExemption']);
  assert.equal(calls[0][1][0],DEST);
}
// opt-in token account
{
  const raw=new Uint8Array(165);raw[64]=42;raw[108]=1;
  const rpc=(m)=>m==='getAccountInfo'?{context:{slot:3},value:{lamports:2039280,owner:'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA',executable:false,data:[Buffer.from(raw).toString('base64'),'base64']}}:890880;
  const f=destinationFacts({address:DEST,relayerBase:null,fallback:true,xhr:xhrFor(200,good,[]),rpc,base:'http://localhost/',base58});
  assert.equal(f.data_len,165);assert.equal(f.token.amount,42);assert.equal(f.token.state,1);assert.equal(f.token.mint,'B58:0,0');
}
// missing account via RPC
{
  const rpc=m=>m==='getAccountInfo'?{context:{slot:3},value:null}:890880;
  const f=destinationFacts({address:DEST,relayerBase:null,fallback:true,xhr:xhrFor(200,good,[]),rpc,base:'http://localhost/',base58});
  assert.equal(f.exists,false);assert.equal(f.rent_exempt_min_0,890880);
}
console.log('dest-facts-v2: ok');
