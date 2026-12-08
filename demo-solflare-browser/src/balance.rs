//! Worker-only balance calculation over the complete finalized Pool history.
//! No RPC and no proof/protocol changes. Callers retain inputs and recovered keys locally.
use crate::local_payment::*;
use aspis_pool::*;
use aspis_statement::{encode_digest_canonical, pool_v1::*};
use aspis_wallet::{
    ciphertext_carrier::*,
    envelope::{note_matches_spending_key_v1, NoteContextV1, ScanResultV1},
    notes::{scan_note_any, NoteScanKeys},
    ChangeNoteKey, ViewingSecretKeyV1, XWingDecapsulationKey,
};
use base64::{engine::general_purpose::STANDARD,Engine};
use serde_json::{json,Value};
use std::collections::{BTreeMap,BTreeSet};
use wasm_bindgen::prelude::*;
fn err(e:impl std::fmt::Debug)->JsValue {JsValue::from_str(&format!("{e:?}"))}
fn un58(s:&str)->Result<Vec<u8>,JsValue>{
 let alphabet=b"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";let mut digits=vec![0u32];
 for b in s.bytes(){let mut carry=alphabet.iter().position(|x|*x==b).ok_or_else(||err("base58"))? as u32;for d in &mut digits{carry+=*d*58;*d=carry%256;carry/=256;}while carry>0{digits.push(carry%256);carry/=256;}}
 while digits.last()==Some(&0){digits.pop();}let mut out=vec![0;s.bytes().take_while(|b|*b==b'1').count()];out.extend(digits.into_iter().rev().map(|x|x as u8));Ok(out)
}
#[wasm_bindgen]
pub fn flow_balance(config:&str,identity:&str,spending:&str,transactions:&str,markers:&str)->Result<String,JsValue>{
 let v:Value=serde_json::from_str(config).map_err(err)?;let identity:Value=serde_json::from_str(identity).map_err(err)?;
 let spending:Vec<Value>=serde_json::from_str(spending).map_err(err)?;let txs:Vec<Value>=serde_json::from_str(transactions).map_err(err)?;
 let markers:Vec<Value>=serde_json::from_str(markers).map_err(err)?;let d=deployment(&v);let master=pool_v1_pair_forest_master_address(&d.pool,&d.mint).0;
 let sk=ViewingSecretKeyV1::from_bytes(bytes(identity["view"].as_str().ok_or_else(||err("view key"))?).try_into().map_err(err)?).map_err(err)?;
 let xwing_sk=identity.get("xwing_seed").and_then(Value::as_str).map(|s|->Result<XWingDecapsulationKey,JsValue>{Ok(XWingDecapsulationKey::from_seed(bytes(s).try_into().map_err(err)?))}).transpose()?;
 let change_key=identity.get("change_key").and_then(Value::as_str).map(|s|->Result<ChangeNoteKey,JsValue>{Ok(ChangeNoteKey::from_bytes(bytes(s).try_into().map_err(err)?))}).transpose()?;
 let scan_keys=NoteScanKeys { v1_viewing_secret: Some(&sk), v2_xwing_secret: xwing_sk.as_ref(), v2_change_key: change_key.as_ref() };
 let mut spent=BTreeSet::new();let mut lanes=BTreeMap::new();
 for row in markers {
  if row["account"]["owner"]!=d.pool.to_string(){return Err(err("marker owner"))}
  let raw=STANDARD.decode(row["account"]["data"][0].as_str().ok_or_else(||err("marker bytes"))?).map_err(err)?;
  if raw.len()==POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES {
   let lane=decode_pool_v1_pair_forest_lane_state_v1(&raw,&POOL_V1_PAIR_EMPTY_ROOTS).map_err(err)?;
   if lane.master==master.to_bytes(){
    if row["pubkey"]!=pool_v1_pair_forest_lane_address(&d.pool,&master,lane.lane_id).map_err(err)?.0.to_string(){return Err(err("lane address"))}
    lanes.insert(lane.lane_id as usize,lane);
   }
  }
  if raw.len()!=POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES || !raw.starts_with(b"ASNM"){continue}
  let m=decode_pool_v1_nullifier_marker(&raw).map_err(err)?;
  if m.pool==master.to_bytes() && m.deployment_domain==[5;32] {
   let nf=encode_digest_canonical(&m.nullifier);
   if row["pubkey"]!=pool_v1_pair_forest_nullifier_marker_address(&d.pool,&master,&nf).map_err(err)?.0.to_string(){return Err(err("marker address"))}
   spent.insert(hex(&nf));
  }
 }
 let mut events=vec![];let mut counts=[0u64;8];let mut recovered=BTreeMap::new();let mut seen=BTreeSet::new();let mut carriers=0usize;
 for t in txs {
  if t.is_null() || t["meta"].is_null(){return Err(err("missing transaction history; balance unavailable"))}
  if !t["meta"]["err"].is_null(){continue}
  let signature=t["transaction"]["signatures"][0].as_str().ok_or_else(||err("signature"))?;
  if !seen.insert(signature.to_owned()){return Err(err("duplicate history"))}
  let message=&t["transaction"]["message"];let mut keys=message["accountKeys"].as_array().ok_or_else(||err("keys"))?.clone();
  for group in ["writable","readonly"] {if let Some(extra)=t["meta"]["loadedAddresses"][group].as_array(){keys.extend(extra.clone());}}
  let ixs=message["instructions"].as_array().ok_or_else(||err("instructions"))?;
  for (pos,ix) in ixs.iter().enumerate(){
   let program=ix["programIdIndex"].as_u64().ok_or_else(||err("program index"))? as usize;
   if keys.get(program).and_then(Value::as_str)!=Some(&d.pool.to_string()){continue}
   let data=un58(ix["data"].as_str().ok_or_else(||err("instruction bytes"))?)?;
   let account=|at:usize|->Result<&str,JsValue>{let index=ix["accounts"][at].as_u64().ok_or_else(||err("account index"))? as usize;keys.get(index).and_then(Value::as_str).ok_or_else(||err("account key"))};
   if account(0)?!=master.to_string(){continue}
   let mut payloads=vec![];
   let lane;
   if data.starts_with(b"AS8D") {
    let n=decode_pair_forest_deposit_instruction_v1(&data).map_err(err)?;
    let cm=pool_v1_note_commitment(&n.owner_key,n.amount,aspis_core::field::M31(77),&n.salt);
    lane=pool_v1_pair_forest_deposit_lane_v1(&cm).map_err(err)? as usize;
    if account(1)?!=pool_v1_pair_forest_lane_address(&d.pool,&master,lane as u8).map_err(err)?.0.to_string(){return Err(err("deposit lane"))}
    payloads.push((cm,counts[lane]*2,n.encrypted_note_payload.to_vec()));
   } else if data.starts_with(b"ASQ8") {
    let request=decode_pool_v1_pair_forest_terminal_request_v1(data.get(..388).ok_or_else(||err("request"))?).map_err(err)?;
    if request.pool_program!=d.pool.to_bytes(){return Err(err("terminal program"))}
    lane=pool_v1_pair_forest_output_lane_v1(request.public.nullifier()).map_err(err)? as usize;
    let (pool,domain,recipient,change)=match request.public {
     PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p)=>(p.pool,p.deployment_domain,Some(p.recipient_commitment),p.change_commitment),
     PoolV1PairForestTerminalPaymentV1::Withdrawal(p)=>(p.pool,p.deployment_domain,None,p.change_commitment)
    };
    if pool!=master.to_bytes() || domain!=[5;32]{return Err(err("terminal pool"))}
    // Every successful terminal advances the lane, even when no delivery exists.
    if let Some(prev)=pos.checked_sub(1).and_then(|p|ixs.get(p)){
     let cp=prev["programIdIndex"].as_u64().ok_or_else(||err("carrier program"))? as usize;
     let raw=un58(prev["data"].as_str().ok_or_else(||err("carrier bytes"))?)?;
     if raw.starts_with(b"ASC8") && keys.get(cp).and_then(Value::as_str)==Some("noopb9bkMVfRPU8AsbpTUg8AQkHtKwMYZiFUjNRtMmV") {
      let carrier=decode_tx_v1_ciphertext_carrier_v2(&raw).map_err(err)?;
      let accounts=ix["accounts"].as_array().ok_or_else(||err("terminal accounts"))?;
      // v2 terminal: the proof account follows the verifier program in the account list (fee and destination groups vary after it).
      let at=(0..accounts.len()).find(|i|account(*i).map(|k|k==d.verifier.to_string()).unwrap_or(false)).ok_or_else(||err("verifier account"))?+1;
      let proof=p(account(at)?);
      carrier.validate_terminal_v2(&data[..388],proof.to_bytes(),(pos-1) as u16,pos as u16).map_err(err)?;
      if let Some(cm)=recipient {payloads.push((cm,counts[lane]*2,carrier.recipient_ciphertext_v2().ok_or_else(||err("recipient ciphertext"))?.to_vec()));}
      payloads.push((change,counts[lane]*2+u64::from(recipient.is_some()),carrier.change_ciphertext_v2().to_vec()));
     }
    }
   }else{continue}
   events.push(hex(&data));counts[lane]+=1;
   for (cm,index,payload) in payloads {
    carriers+=1;let ctx=NoteContextV1::new(master.to_bytes(),[5;32],index,encode_digest_canonical(&cm)).map_err(err)?;
    if let ScanResultV1::RecoveredView(opening)=scan_note_any(&scan_keys,&ctx,&payload).map_err(err)? {
     for key in std::iter::once(&identity).chain(spending.iter()){
      let secret: [u8;32]=bytes(key["key"].as_str().ok_or_else(||err("spending key"))?).try_into().map_err(err)?;
      if !note_matches_spending_key_v1(&opening,&secret).map_err(err)?{continue}
      let salt=aspis_statement::decode_digest_canonical(opening.salt()).map_err(err)?;
      let nf=pool_v1_nullifier(&aspis_statement::decode_digest_canonical(&secret).map_err(err)?,&salt);
      let commitment=hex(&encode_digest_canonical(&cm));
      recovered.insert(commitment.clone(),json!({"key":hex(&secret),"owner":hex(opening.owner_key()),"salt":hex(opening.salt()),"value":opening.value(),"asset":opening.asset_id(),"commitment":commitment,"spent":spent.contains(&hex(&encode_digest_canonical(&nf))),"slot":t["slot"],"received_at":t["blockTime"]}));
      break;
     }
    }
   }
  }
 }
 // Missing, pruned or misordered history must never look like a zero balance.
 let leaves=forest(&json!({"events":events}));
 for lane in 0..8 {
  let state=lanes.get(&lane).ok_or_else(||err("Pool lane missing from bulk snapshot"))?;
  if state.tree.next_leaf_index!=counts[lane] || state.tree.root!=root_and_path(&leaves[lane],0).0 {return Err(err(format!("Pool history incomplete or reordered: lane {lane}, history {}, snapshot {}, transactions {}; retry bulk scan",counts[lane],state.tree.next_leaf_index,seen.len())))}
 }
 let mut totals=BTreeMap::<u32,u64>::new();let mut display=vec![];let mut private=vec![];
 for (_,mut n) in recovered {
  let asset=n["asset"].as_u64().unwrap() as u32;let total=totals.entry(asset).or_default();
  if n["spent"]==false {*total=total.checked_add(n["value"].as_u64().unwrap()).ok_or_else(||err("balance overflow"))?;}
  private.push(n.clone());for name in ["key","owner","salt"]{n.as_object_mut().unwrap().remove(name);}display.push(n);
 }
 Ok(json!({"display":{"totals":totals.into_iter().map(|(asset,value)|json!({"asset":asset,"value":value.to_string()})).collect::<Vec<_>>(),"notes":display,"ciphertexts":carriers,"transactions":seen.len()},"private":private}).to_string())
}
