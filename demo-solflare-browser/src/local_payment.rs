//! Loopback rehearsal: reconstruct the real forest from finalized Pool instructions.
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::{decode_digest_canonical, encode_digest_canonical, pool_v1::*, poseidon2::Digest};
use aspis_wallet::{delivery::{ChangeDelivery, RecipientDelivery, SealedDelivery}, spend::PreparedSpend, submission::Rpc, terminal::Deployment, ChangeNoteKey, Error, NoteOpeningV1, PqAddress, XWingPublicKey};
use serde_json::{json, Value};
use solana_program::pubkey::Pubkey;
use std::str::FromStr;

pub const POOL: &str = "4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1";
pub const REGISTRY: &str = "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q";
pub const VERIFIER: &str = "EEw9HFDbfkenXE4KzrjMgWbofZbeMcdM4Lxr8GmL5GsQ";
pub const UPLOAD: &str = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
pub fn p(s: &str) -> Pubkey { Pubkey::from_str(s).expect("public key") }
pub fn hex(b: &[u8]) -> String { b.iter().map(|b| format!("{b:02x}")).collect() }
pub fn bytes(s: &str) -> Vec<u8> {
    assert_eq!(s.len()%2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2],16).expect("hex")).collect()
}
pub fn dg(s: &Value) -> Digest { decode_digest_canonical(&bytes(s.as_str().unwrap()).try_into().unwrap()).unwrap() }
pub fn cm(n: &Value) -> Digest { pool_v1_note_commitment(&dg(&n["owner"]), n["value"].as_u64().unwrap() as u32, M31(77), &dg(&n["salt"])) }
pub fn opening(n: &Value) -> NoteOpeningV1 {
    NoteOpeningV1::new(encode_digest_canonical(&dg(&n["owner"])), n["value"].as_u64().unwrap() as u32,77,encode_digest_canonical(&dg(&n["salt"]))).unwrap()
}
pub fn output(n: &Value) -> PoolV1OutputNoteWitnessV1 { PoolV1OutputNoteWitnessV1 {owner_key:dg(&n["owner"]),salt:dg(&n["salt"]),value:n["value"].as_u64().unwrap() as u32} }
pub fn deployment(v: &Value) -> Deployment {
    let address = |name, default| v.get("deployment").and_then(|d|d[name].as_str()).unwrap_or(default);
    let mint = v.get("deployment").and_then(|d|d["mint"].as_str())
        .or_else(|| v.get("keys").and_then(|k|k["mint"].as_str()))
        .map(p)
        .unwrap_or(aspis_wallet::native::NATIVE_ASSET_MINT);
    let token_program = v.get("deployment").and_then(|d|d["token_program"].as_str())
        .map(p)
        .unwrap_or_else(|| {
            if mint == aspis_wallet::native::NATIVE_ASSET_MINT {
                aspis_wallet::native::NATIVE_TOKEN_PROGRAM_ID
            } else {
                p("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA")
            }
        });
    let reg = v.get("deployment").and_then(|d|d["registry_program"].as_str().or_else(||d["registry"].as_str())).unwrap_or(REGISTRY);
    Deployment {pool:p(address("pool",POOL)),mint,registry_program:p(reg),verifier:p(address("verifier",VERIFIER)),token_program}
}
pub fn forest(v: &Value) -> Vec<Vec<PoolV1PairLeafWitnessV1>> {
    let mut leaves = vec![vec![];8];
    for event in v["events"].as_array().unwrap() {
        let data=bytes(event.as_str().unwrap());
        let (lane,leaf) = if data.starts_with(b"AS8D") {
            let n=decode_pair_forest_deposit_instruction_v1(&data).unwrap();
            let c=pool_v1_note_commitment(&n.owner_key,n.amount,M31(77),&n.salt);
            (pool_v1_pair_forest_deposit_lane_v1(&c).unwrap(),PoolV1PairLeafWitnessV1::single_output(c).unwrap())
        } else {
            assert!(data.starts_with(b"ASQ8"));
            let r=decode_pool_v1_pair_forest_terminal_request_v1(&data[..388]).unwrap();
            let leaf=match r.public {
                PoolV1PairForestTerminalPaymentV1::PrivateTransfer(x)=>PoolV1PairLeafWitnessV1::two_outputs(x.recipient_commitment,x.change_commitment).unwrap(),
                PoolV1PairForestTerminalPaymentV1::Withdrawal(x)=>PoolV1PairLeafWitnessV1::single_output(x.change_commitment).unwrap(),
            };
            (pool_v1_pair_forest_output_lane_v1(r.public.nullifier()).unwrap(),leaf)
        };
        leaves[lane as usize].push(leaf);
    }
    leaves
}
pub fn root_and_path(leaves: &[PoolV1PairLeafWitnessV1], mut index: usize) -> (Digest,[Digest;20]) {
    let mut nodes:Vec<_>=leaves.iter().map(|x|x.leaf_digest().unwrap()).collect();
    let mut path=[POOL_V1_PAIR_EMPTY_ROOTS[0];20];
    for level in 0..20 {
        path[level]=nodes.get(index^1).copied().unwrap_or(POOL_V1_PAIR_EMPTY_ROOTS[level]);
        index>>=1;
        if nodes.is_empty() { nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level+1]); }
        else {
            if nodes.len()%2==1 { nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level]); }
            nodes=nodes.chunks(2).map(|x|pool_v1_tree_parent(&x[0],&x[1])).collect();
        }
    }
    (nodes[0],path)
}
pub fn prepare(v: &Value, rpc: &mut impl Rpc) -> Result<PreparedSpend,Error> {
    let d=deployment(v);
    let master=pool_v1_pair_forest_master_address(&d.pool,&d.mint).0;
    if let Some(expected)=v.get("deployment").and_then(|d|d["pool_account"].as_str()) {
        if master!=p(expected) { return Err(Error::InvalidBinding); }
    }
    let live_leaves=forest(v);
    let mut anchor=v.clone();
    if let Some(events)=v.get("anchor_events") {anchor["events"]=events.clone();}
    let leaves=forest(&anchor);
    let input=&v["input"];
    if aspis_statement::derive_owner_key(&dg(&input["key"]))!=dg(&input["owner"]) {return Err(Error::InvalidBinding)}
    let c=cm(input);
    let (il,ii,second)=leaves.iter().enumerate().find_map(|(l,leaves)|leaves.iter().enumerate().find_map(|(i,p)| {
        if p.first_commitment==c {Some((l,i,false))} else if p.second_commitment==c {Some((l,i,true))} else {None}
    })).ok_or(Error::InvalidBinding)?;
    let nf=pool_v1_nullifier(&dg(&input["key"]),&dg(&input["salt"]));
    let ol=pool_v1_pair_forest_output_lane_v1(&nf).unwrap();
    let lane_address=pool_v1_pair_forest_lane_address(&d.pool,&master,ol).unwrap().0;
    let lane=decode_pool_v1_pair_forest_lane_state_v1(&rpc.read_owned(lane_address,d.pool)?,&POOL_V1_PAIR_EMPTY_ROOTS).map_err(|_|Error::InvalidBinding)?;
    let roots:Vec<_>=leaves.iter().map(|l|root_and_path(l,0).0).collect();
    if lane.tree.root!=root_and_path(&live_leaves[ol as usize],0).0 || lane.tree.next_leaf_index!=live_leaves[ol as usize].len() as u64 {return Err(Error::InvalidBinding)}
    let seq=v["checkpoint"].as_u64().ok_or(Error::InvalidBinding)?;
    let cp=pool_v1_pair_forest_checkpoint_address(&d.pool,&master,seq).0;
    let checkpoint=decode_pool_v1_pair_forest_checkpoint_v1(&rpc.read_owned(cp,d.pool)?).map_err(|_|Error::InvalidBinding)?;
    let mut roots=roots;
    let mut supers=[roots[0];3]; let mut directions=[false;3]; let mut index=il;
    for level in 0..3 {
        supers[level]=roots[index^1]; directions[level]=index%2==1; index>>=1;
        roots=roots.chunks(2).map(|r|pool_v1_tree_parent(&r[0],&r[1])).collect();
    }
    if roots[0]!=checkpoint.global_root {return Err(Error::InvalidBinding)}
    let fee=v["fee"]["amount"].as_u64().ok_or(Error::InvalidBinding)? as u32;let payout=p(v["fee"]["payout"].as_str().ok_or(Error::InvalidBinding)?).to_bytes();
    let public=PoolV1PrivateTransferPublicV1 {fee_amount:fee,fee_payout_token_account:payout,delivery_digest:[0;32],pool:master.to_bytes(),deployment_domain:[5;32],anchor_sequence:seq,anchor_root:roots[0],nullifier:nf,asset_id:M31(77),recipient_commitment:cm(&v["recipient"]),change_commitment:cm(&v["change"])};
    let witness=PoolV1PairForestPrivateTransferWitnessV1 {
        input:PoolV1PairForestInputNoteWitnessV1 {pair:aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
            nullifier_key:dg(&input["key"]),salt:dg(&input["salt"]),value:input["value"].as_u64().unwrap() as u32,pair_leaf:leaves[il][ii],selected_second:second,membership:PoolV1MembershipWitnessV1 {siblings:root_and_path(&leaves[il],ii).1,index:ii as u32}
        },super_root_siblings:supers,super_root_directions:directions},recipient:output(&v["recipient"]),change:output(&v["change"])
    };
    let context=PoolV1PaymentRelationContextV1 {runtime_binding:PoolV1PaymentRuntimeBindingV1 {pool:master.to_bytes(),deployment_domain:[5;32],anchor_sequence:seq,anchor_root:roots[0],asset_id:M31(77)},spent_nullifiers:&[]};
    let live=PoolV1PairLiveSnapshotV1 {pool:master.to_bytes(),deployment_domain:[5;32],sequence:lane.tree.next_leaf_index,next_pair_index:lane.tree.next_leaf_index,current_root:lane.tree.root,frontier:lane.tree.frontier};
    let request=PoolV1PairForestTerminalRequestV1 {verifier_profile:bytes("7eb0f10d80afab5bac956800b9388310d138ce5ec02c0df8e208eeb75ec5866e").try_into().unwrap(),verifier_release:bytes("abec851cce3fc5e1574edaf2e7248213cc453d30592017234e7d5ccb4e87f219").try_into().unwrap(),pool_program:d.pool.to_bytes(),public:PoolV1PairForestTerminalPaymentV1::PrivateTransfer(public)};
    if v["withdrawal"].as_bool()==Some(true) {
        let amount=withdrawal_amount(v)?;
        if v["change"]["value"].as_u64().map(|c|c+amount as u64+fee as u64)!=input["value"].as_u64() {return Err(Error::InvalidBinding)}
        let dest_pk=p(v["destination"].as_str().ok_or(Error::InvalidBinding)?);
        if aspis_wallet::native::is_native_sol_deployment(&d) && (dest_pk==aspis_wallet::native::native_sol_vault(&d.pool) || dest_pk.to_bytes()==payout) {return Err(Error::InvalidBinding)}
        let public=PoolV1WithdrawalPublicV1 {fee_amount:fee,fee_payout_token_account:payout,delivery_digest:[0;32],pool:master.to_bytes(),deployment_domain:[5;32],anchor_sequence:seq,anchor_root:roots[0],nullifier:nf,asset_id:M31(77),amount,destination_token_account:dest_pk.to_bytes(),change_commitment:cm(&v["change"])};
        let request=PoolV1PairForestTerminalRequestV1 {public:PoolV1PairForestTerminalPaymentV1::Withdrawal(public),..request};
        let change_opening=opening(&v["change"]);
        let change_key_bytes:[u8;32]=bytes(v["change_key"].as_str().ok_or(Error::InvalidBinding)?).try_into().map_err(|_|Error::InvalidBinding)?;
        let change_key=ChangeNoteKey::from_bytes(change_key_bytes);
        let sealed=SealedDelivery::seal(&request,live.next_pair_index,None,ChangeDelivery{opening:&change_opening,change_key:&change_key})?;
        let request=sealed.bind(request);
        PreparedSpend::withdrawal(request,sealed,&PoolV1PairForestWithdrawalWitnessV1 {input:witness.input,change:output(&v["change"])},context,live,1)
    } else {
        if v["recipient"]["value"].as_u64().zip(v["change"]["value"].as_u64()).map(|(r,c)|r+c+fee as u64)!=input["value"].as_u64() {return Err(Error::InvalidBinding)}
        let recipient_opening=opening(&v["recipient"]);let change_opening=opening(&v["change"]);
        let change_key_bytes:[u8;32]=bytes(v["change_key"].as_str().ok_or(Error::InvalidBinding)?).try_into().map_err(|_|Error::InvalidBinding)?;
        let change_key=ChangeNoteKey::from_bytes(change_key_bytes);
        let recipient_xwing=if let Some(hex_pk)=v.get("recipient_xwing").and_then(Value::as_str) {
            XWingPublicKey::from_slice(&bytes(hex_pk)).map_err(|_|Error::InvalidBinding)?
        } else if let Some(addr_str)=v.get("recipient_address").and_then(Value::as_str) {
            PqAddress::decode(addr_str).map_err(|_|Error::InvalidBinding)?.xwing_public_key().clone()
        } else {
            return Err(Error::InvalidBinding);
        };
        let sealed=SealedDelivery::seal(&request,live.next_pair_index,Some(RecipientDelivery{opening:&recipient_opening,recipient_key:&recipient_xwing}),ChangeDelivery{opening:&change_opening,change_key:&change_key})?;
        let request=sealed.bind(request);
        PreparedSpend::transfer(request,sealed,&witness,context,live,1)
    }
}
/// Amount withdrawn: the page's chosen amount, or the whole note when none is given. Never above the note value.
pub fn withdrawal_amount(v:&Value)->Result<u32,Error> {
    let value=v["input"]["value"].as_u64().ok_or(Error::InvalidBinding)?;
    let amount=match v.get("amount").filter(|a|!a.is_null()) {Some(a)=>a.as_u64().ok_or(Error::InvalidBinding)?,None=>value};
    if amount==0 || amount>value || amount>=(1u64<<30) {return Err(Error::InvalidBinding)}
    Ok(amount as u32)
}
pub fn verify(v:&Value, request:&PoolV1PairForestTerminalRequestV1, rpc:&mut impl Rpc) -> Result<Value,Error> {
    let d=deployment(v); let master=pool_v1_pair_forest_master_address(&d.pool,&d.mint).0;
    let nf=encode_digest_canonical(request.public.nullifier());
    let marker=pool_v1_pair_forest_nullifier_marker_address(&d.pool,&master,&nf).map_err(|_|Error::InvalidBinding)?.0;
    let decoded=decode_pool_v1_nullifier_marker(&rpc.read_owned(marker,d.pool)?).map_err(|_|Error::InvalidBinding)?;
    if decoded.nullifier!=*request.public.nullifier() || decoded.pool!=master.to_bytes() {return Err(Error::InvalidBinding)}
    if let PoolV1PairForestTerminalPaymentV1::Withdrawal(w)=request.public {
        let destination=p(v["destination"].as_str().ok_or(Error::InvalidBinding)?);
        if aspis_wallet::native::is_native_sol_deployment(&d) {
            if destination==aspis_wallet::native::native_sol_vault(&d.pool) || w.destination_token_account!=destination.to_bytes() || w.amount!=withdrawal_amount(v)? {return Err(Error::InvalidBinding)}
            let balance=rpc.balance(destination)?;
            let unit=v["unit"].as_u64().unwrap_or(1_000_000);
            if balance!=v["balance_before"].as_u64().ok_or(Error::InvalidBinding)?+(w.amount as u64)*unit {return Err(Error::InvalidBinding)}
            return Ok(json!({"nullifier_recorded":true,"marker":marker.to_string(),"nullifier":hex(&nf),"destination":destination.to_string(),"withdrawn":w.amount,"balance_after":balance}));
        }
        let data=rpc.read_owned(destination,d.token_program)?;
        if data.len()!=165 || data[..32]!=d.mint.to_bytes() || data[32..64]!=p(v.get("destination_owner").and_then(|x|x.as_str()).or(v["connected"].as_str()).ok_or(Error::InvalidBinding)?).to_bytes() || w.destination_token_account!=destination.to_bytes() || w.amount!=withdrawal_amount(v)? {return Err(Error::InvalidBinding)}
        let balance=u64::from_le_bytes(data[64..72].try_into().unwrap());
        let unit=v["unit"].as_u64().unwrap_or(1);
        if balance!=v["balance_before"].as_u64().ok_or(Error::InvalidBinding)?+(w.amount as u64)*unit {return Err(Error::InvalidBinding)}
        return Ok(json!({"nullifier_recorded":true,"marker":marker.to_string(),"nullifier":hex(&nf),"destination":destination.to_string(),"withdrawn":w.amount,"balance_after":balance}));
    }
    let public=match request.public {PoolV1PairForestTerminalPaymentV1::PrivateTransfer(p)=>p,_=>return Err(Error::InvalidBinding)};
    if public.recipient_commitment!=cm(&v["recipient"]) || public.change_commitment!=cm(&v["change"]) {return Err(Error::InvalidBinding)}
    let mut leaves=forest(v); let ol=pool_v1_pair_forest_output_lane_v1(&public.nullifier).unwrap() as usize;
    let index=leaves[ol].len();
    leaves[ol].push(PoolV1PairLeafWitnessV1::two_outputs(public.recipient_commitment,public.change_commitment).unwrap());
    let address=pool_v1_pair_forest_lane_address(&d.pool,&master,ol as u8).unwrap().0;
    let after=decode_pool_v1_pair_forest_lane_state_v1(&rpc.read_owned(address,d.pool)?,&POOL_V1_PAIR_EMPTY_ROOTS).map_err(|_|Error::InvalidBinding)?;
    if after.tree.next_leaf_index!=index as u64+1 || after.tree.root!=root_and_path(&leaves[ol],0).0 {return Err(Error::InvalidBinding)}
    Ok(json!({"nullifier_recorded":true,"recipient_in_tree":true,"marker":marker.to_string(),"nullifier":hex(&nf),"recipient_commitment":hex(&encode_digest_canonical(&public.recipient_commitment)),"lane":ol,"index":index,"root":hex(&encode_digest_canonical(&after.tree.root))}))
}

pub fn verify_deposit(v:&Value,rpc:&mut impl Rpc)->Result<Value,Error> {
    let d=deployment(v);let master=pool_v1_pair_forest_master_address(&d.pool,&d.mint).0;
    let mut leaves=forest(v);let c=cm(&v["input"]);let lane=pool_v1_pair_forest_deposit_lane_v1(&c).map_err(|_|Error::InvalidBinding)?;
    let index=leaves[lane as usize].len();leaves[lane as usize].push(PoolV1PairLeafWitnessV1::single_output(c).map_err(|_|Error::InvalidBinding)?);
    let address=pool_v1_pair_forest_lane_address(&d.pool,&master,lane).map_err(|_|Error::InvalidBinding)?.0;
    let state=decode_pool_v1_pair_forest_lane_state_v1(&rpc.read_owned(address,d.pool)?,&POOL_V1_PAIR_EMPTY_ROOTS).map_err(|_|Error::InvalidBinding)?;
    if state.tree.next_leaf_index!=index as u64+1 || state.tree.root!=root_and_path(&leaves[lane as usize],0).0 {return Err(Error::InvalidBinding)}
    Ok(json!({"deposit_in_tree":true,"commitment":hex(&encode_digest_canonical(&c)),"lane":lane,"index":index}))
}
