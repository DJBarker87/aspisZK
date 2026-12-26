// In-memory withdrawal from a deposit in lane 3. No RPC transport.
use aspis_core::field::M31;
use aspis_pool::pair_forest_w24::encode_pair_forest_deposit_w24_instruction;
use aspis_statement::{pool_v1::f5w24_types::*, poseidon24::*};
use serde_json::{json, Value};
use solana_program::pubkey::Pubkey;
use v2_browser_wallet::local_payment_v2::*;

struct Accounts {
    lanes: Vec<Result<Vec<u8>, String>>,
    checkpoint: PairForestCheckpoint24,
}

impl ReadRpc24 for Accounts {
    fn read_owned(&mut self, _: Pubkey, _: Pubkey) -> Result<Vec<u8>, String> {
        Ok(self.checkpoint.encode().to_vec())
    }
    fn read_owned_many(&mut self, a: &[Pubkey], _: Pubkey) -> Vec<Result<Vec<u8>, String>> {
        assert_eq!(a.len(), 8);
        self.lanes.clone()
    }
    fn read_program_accounts(&mut self, _: Pubkey, _: u64, _: usize, _: &str)
        -> Result<Vec<(Pubkey, Vec<u8>)>, String> { unreachable!() }
    fn balance(&mut self, _: Pubkey) -> Result<u64, String> { unreachable!() }
}

fn main() {
    let key = [M31(17); 10];
    let owner = derive_owner_key_24(&key);
    let salt = derive_deposit_salt_24(3, 0);
    let change = derive_output_salts_24(&key, &salt).0;
    let cm = note_commitment_24(&owner, 1000, M31(1), &salt);
    let deposit = encode_pair_forest_deposit_w24_instruction(&owner, 1000, 3, 0).unwrap();
    let addr = |v| Pubkey::new_from_array([v; 32]).to_string();
    let digest = |d| hex(&encode_digest24_canonical(&d));
    let mut cfg = json!({
        "deployment": {"pool": addr(65), "registry_program": addr(68),
            "verifier": addr(69), "upload": addr(70), "asset_id": 1},
        "events": [hex(&deposit)], "checkpoint": 1, "fee": {"amount": 0},
        "input": {"owner": digest(owner), "key": digest(key), "value": 1000, "salt": digest(salt)},
        "withdrawal": true, "amount": 250, "destination": addr(34),
        "change_key": hex(&[42; 32]),
        "change": {"value": 750, "owner": digest(owner), "salt": digest(change)}
    });
    let d = deployment24(&cfg).unwrap();
    let master = d.master().to_bytes();
    let empty = IncrementalMerkleTree24::empty();
    let mut trees = [empty; 8];
    trees[3] = empty.append_one(PairLeafWitness24::single_output(cm).unwrap().leaf_digest()).unwrap().0;
    let mut rpc = Accounts {
        lanes: (0..8).map(|i| Ok(PairForestLaneState24 {
            master, lane_id: i as u8, bump: 1, tree: trees[i],
        }.encode().to_vec())).collect(),
        checkpoint: PairForestCheckpoint24 {
            master, deployment_domain: d.domain, sequence: 1, bump: 1,
            global_root: pair_forest_global_root_24(&trees.map(|t| t.root)),
            lane_sequences: trees.map(|t| t.next_leaf_index),
        },
    };
    let p = prepare_24(&cfg, &mut rpc).unwrap();
    let mut spend = p.request.encode().unwrap().to_vec();
    spend.extend_from_slice(&p.bump_hints);
    let events = [json!(hex(&deposit)), json!(hex(&spend))];
    let forest = forest24(&events, 1).unwrap();
    assert_eq!(forest.iter().map(Vec::len).sum::<usize>(), 2);
    // The envelope uses fresh randomness. Compare every trace cell, the
    // transition, the replayed leaves and the exact errors below.
    println!("{:?} {:?} {:?}", p.trace, p.statement.transition, forest);
    let duplicate = [events[0].clone(), events[0].clone()];
    println!("{}", forest24(&duplicate, 1).unwrap_err());
    rpc.checkpoint.sequence += 1;
    let rejected = |v: &Value, rpc: &mut Accounts| prepare_24(v, rpc).err().unwrap();
    assert_eq!(rejected(&cfg, &mut rpc), "checkpoint global_root mismatch");
    rpc.checkpoint.sequence -= 1;
    cfg["change"]["value"] = json!(749);
    assert_eq!(rejected(&cfg, &mut rpc), "withdrawal conservation mismatch");
    cfg["input"]["owner"] = json!(digest(key));
    assert_eq!(rejected(&cfg, &mut rpc), "input key/owner mismatch");
}
