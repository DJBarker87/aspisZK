// Pure parts of local_payment_v2. The wallet still decodes each event just
// before applying it, so the first malformed event stops the replay.
use alloc::vec::Vec;
use aspis_core::field::M31;
use aspis_statement::{pool_v1::f5w24_types::*, poseidon24::*};

type Forest = [Vec<PairLeafWitness24>; 8];

pub fn dg24(bytes: &[u8; 40]) -> Result<Digest24, ()> {
    decode_digest24_canonical(bytes)
}

pub enum Event {
    Deposit(u8, u64, Digest24, u32),
    Spend(PairForestTerminalRequest24),
}

pub enum ReplayError {
    Position(u64, u64),
    Salt,
    Single,
    Transfer,
    Withdrawal,
    Lane,
    Output,
}

pub fn forest24(leaves: &mut Forest, asset_id: u32, event: Event) -> Result<(), ReplayError> {
    match event {
        Event::Deposit(lane_id, expected, owner_key, amount) => {
            let lane = usize::from(lane_id);
            let leaf_index = leaves[lane].len() as u64;
            if expected != leaf_index {
                return Err(ReplayError::Position(expected, leaf_index));
            }
            if !is_valid_deposit_position_24(lane_id, leaf_index) {
                return Err(ReplayError::Salt);
            }
            let salt = derive_deposit_salt_24(lane_id, leaf_index);
            let cm = note_commitment_24(&owner_key, amount, M31(asset_id), &salt);
            let leaf = PairLeafWitness24::single_output(cm).map_err(|_| ReplayError::Single)?;
            leaves[lane].push(leaf);
        }
        Event::Spend(req) => {
            let leaf = match req.payment {
                PaymentPublic24::PrivateTransfer(t) => {
                    PairLeafWitness24::two_outputs(t.recipient_commitment, t.change_commitment)
                        .map_err(|_| ReplayError::Transfer)?
                }
                PaymentPublic24::Withdrawal(w) => {
                    PairLeafWitness24::single_output(w.change_commitment)
                        .map_err(|_| ReplayError::Withdrawal)?
                }
            };
            let lane = pair_forest_output_lane_24(&req.payment.nullifier()).map_err(|_| ReplayError::Lane)?;
            if lane != req.output_lane {
                return Err(ReplayError::Output);
            }
            leaves[usize::from(lane)].push(leaf);
        }
    }
    Ok(())
}

pub fn find_input(leaves: &Forest, cm: Digest24) -> Option<(usize, usize, bool)> {
    let mut found = None;
    let mut l = 0;
    while l < 8 && found.is_none() {
        let mut i = 0;
        while i < leaves[l].len() && found.is_none() {
            let leaf = leaves[l][i];
            if leaf.first_commitment == cm {
                found = Some((l, i, false));
            } else if leaf.second_commitment == cm {
                found = Some((l, i, true));
            }
            i += 1;
        }
        l += 1;
    }
    found
}

pub fn root_and_path_24(leaves: &[PairLeafWitness24], index: usize) -> (Digest24, [Digest24; 20]) {
    let mut nodes = Vec::new();
    for i in 0..leaves.len() {
        nodes.push(leaves[i].leaf_digest());
    }
    let mut path = [PAIR_EMPTY_ROOTS_24[0]; 20];
    let mut idx = index;
    for level in 0..20 {
        path[level] = if idx ^ 1 < nodes.len() { nodes[idx ^ 1] } else { PAIR_EMPTY_ROOTS_24[level] };
        idx >>= 1u32;
        if nodes.is_empty() {
            nodes.push(PAIR_EMPTY_ROOTS_24[level + 1]);
        } else {
            if nodes.len() % 2 == 1 {
                nodes.push(PAIR_EMPTY_ROOTS_24[level]);
            }
            let mut parents = Vec::new();
            for i in 0..nodes.len()/2 {
                parents.push(merkle_node_compress_24(&nodes[2*i], &nodes[2*i+1]));
            }
            nodes = parents;
        }
    }
    (nodes[0], path)
}

pub fn super_root_siblings_24(lane_roots: &[Digest24; 8], lane: usize) -> [Digest24; 3] {
    let s0 = lane_roots[lane ^ 1];
    let mut l1 = [[M31::ZERO; 10]; 4];
    for i in 0..4 {
        l1[i] = merkle_node_compress_24(&lane_roots[2 * i], &lane_roots[2 * i + 1]);
    }
    let s1 = l1[(lane >> 1u32) ^ 1];
    let mut l2 = [[M31::ZERO; 10]; 2];
    for i in 0..2 {
        l2[i] = merkle_node_compress_24(&l1[2 * i], &l1[2 * i + 1]);
    }
    let s2 = l2[(lane >> 2u32) ^ 1];
    [s0, s1, s2]
}

pub fn live_matches(tree: &IncrementalMerkleTree24, leaves: &[PairLeafWitness24]) -> bool {
    let (root, _) = root_and_path_24(leaves, 0);
    tree.root == root && tree.next_leaf_index == leaves.len() as u64
}

pub fn prepare_24(
    anchor_leaves: &Forest, ckpt: &PairForestCheckpoint24, ckpt_seq: u64,
    input_lane: usize, leaf_idx: usize, selected_second: bool,
    nk: Digest24, in_val: u32, salt: Digest24,
    master: [u8; 32], domain: [u8; 32], live_lane: &PairForestLaneState24,
) -> Result<(PairInputNoteWitness24, PairLiveSnapshot24), ()> {
    let mut anchor_roots = [[M31::ZERO; 10]; 8];
    for l in 0..8 {
        anchor_roots[l] = root_and_path_24(&anchor_leaves[l], 0).0;
    }
    let expected_global_root = pair_forest_global_root_24(&anchor_roots);
    if ckpt.global_root != expected_global_root || ckpt.sequence != ckpt_seq {
        return Err(());
    }
    // WITNESS
    Ok((input_w, snapshot))
}

pub fn owner_matches(nk: &Digest24, owner: Digest24) -> bool {
    derive_owner_key_24(nk) == owner
}

pub fn locate(anchor: &Forest, owner: &Digest24, value: u32, asset: u32, salt: &Digest24)
    -> Option<(usize, usize, bool)> {
    find_input(anchor, note_commitment_24(owner, value, M31(asset), salt))
}

pub fn output(nk: &Digest24, salt: &Digest24) -> Result<(Digest24, u8), ()> {
    let nullifier = derive_nullifier_24(nk, salt);
    let lane = pair_forest_output_lane_24(&nullifier)?;
    Ok((nullifier, lane))
}

pub fn salts(nk: &Digest24, salt: &Digest24) -> (Digest24, Digest24) {
    derive_output_salts_24(nk, salt)
}

pub fn conserves(first: u32, second: u32, fee: u32, input: u32) -> bool {
    u64::from(first) + u64::from(second) + u64::from(fee) == u64::from(input)
}
