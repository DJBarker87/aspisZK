// node --test test/expiry-v2.test.mjs : payment expiry slot of the browser wallet (V2-PIN-6, client R12).
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const read=name=>fs.readFileSync(new URL(name,import.meta.url));
const {expirySlot,expiryWindow,DEFAULT_EXPIRY_WINDOW_SLOTS,EXPIRY_SLOT_MAX}=await import('data:text/javascript;base64,'+read('../web/expiry.js').toString('base64'));
const flow=read('../web/flow-worker.js').toString('utf8');
const bridgeSrc=read('../web/rpc_bridge.js').toString('utf8');

test('the expiry is the freshly read slot plus the window, default 900',()=>{
 let calls=0;
 const r=expirySlot({currentSlot:()=>{calls++;return 1000;}});
 assert.equal(calls,1);
 assert.deepEqual(r,{expiry_slot:1900,read_slot:1000,window:900});
 assert.equal(DEFAULT_EXPIRY_WINDOW_SLOTS,900);
 assert.equal(expirySlot({currentSlot:()=>'2000',windowSlots:40}).expiry_slot,2040);
});

test('a stale scan does not matter: the expiry follows the slot read now, so it is never already expired',()=>{
 const scanSlot=1000,slotNow=1000+5000; // the last scan is 5,000 slots (about 33 minutes) old
 const r=expirySlot({currentSlot:()=>slotNow,scanSlot});
 assert.equal(r.expiry_slot,slotNow+900);
 assert.ok(r.expiry_slot>slotNow);
 assert.ok(scanSlot+900<slotNow,'the scan-based value would have been expired when built');
});

test('the expiry saturates at u32 max and refuses unusable inputs',()=>{
 assert.equal(expirySlot({currentSlot:()=>EXPIRY_SLOT_MAX-10}).expiry_slot,EXPIRY_SLOT_MAX);
 assert.equal(expirySlot({currentSlot:()=>0,windowSlots:1}).expiry_slot,1);
 for(const bad of [0,-1,1.5,NaN,Infinity,'150',EXPIRY_SLOT_MAX+1,false])assert.throws(()=>expiryWindow(bad),/expiry window/,String(bad));
 assert.equal(expiryWindow(undefined),900);
 for(const bad of [undefined,null,NaN,-1,1.5,'abc',Infinity])assert.throws(()=>expirySlot({currentSlot:()=>bad}),/current slot unavailable/,String(bad));
 assert.throws(()=>expirySlot({currentSlot:()=>{throw Error('rpc down');}}),/rpc down/);
});

test('flow-worker builds the expiry from a fresh read in the step that proves, with no dependence on a scan result',()=>{
 assert.match(flow,/import \{expirySlot\} from '\.\/expiry\.js';/);
 assert.match(flow,/v\.expiry_slot=expirySlot\(\{currentSlot:\(\)=>bridge\.currentSlot\(\),windowSlots:data\.expiry_window\}\)\.expiry_slot;/);
 const proving=flow.slice(flow.indexOf("postMessage({phase:'proving'})"),flow.indexOf('const cfgJson=JSON.stringify(v);'));
 assert.ok(!proving.includes('through_slot')&&!proving.includes('balance.'),'the proving step must not read the scan result');
 const before=flow.indexOf('v.expiry_slot=');
 assert.ok(before>0&&before<flow.indexOf('const cfgJson=JSON.stringify(v);'),'expiry is set before the configuration is serialised');
 assert.ok(flow.indexOf("postMessage({phase:'proving'})")<before,'expiry is read when proving starts, not when the page was opened');
});

test('the bridge reads the confirmed slot',()=>{
 assert.match(bridgeSrc,/bridge\.currentSlot=\(\)=>Number\(rpc\('getSlot',\[\{commitment:'confirmed'\}\]\)\);/);
});
