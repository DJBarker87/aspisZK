
// Synthetic transfer shared by the two test binaries. No wallet state is read.
pub fn parity(sweep: Option<fn(u8, &[u8], &[u8]) -> Result<Vec<u8>, aspis_r1_cost_probe::verifier::Error>>) -> Vec<u8> {
    use aspis_core::field::M31;
    use aspis_statement::{poseidon24::*, pool_v1::{f5w24_types::*, f5w24_trace::build_transfer_trace_24}};
    let nk = [M31(17);10];
    let salt = derive_deposit_salt_24(0,0);
    let asset_id = M31(77);
    let cm = note_commitment_24(&derive_owner_key_24(&nk),1000,asset_id,&salt);
    let leaf = PairLeafWitness24::single_output(cm).unwrap();
    let tree = IncrementalMerkleTree24::empty();
    let mut roots = [tree.root;8];
    roots[0] = tree.append_one(leaf.leaf_digest()).unwrap().0.root;
    let pair = merkle_node_compress_24(&roots[2],&roots[3]);
    let input = PairInputNoteWitness24 {
        nullifier_key:nk, value:1000, salt, pair_leaf:leaf, selected_second:false,
        membership_siblings:core::array::from_fn(|i| PAIR_EMPTY_ROOTS_24[i]),
        membership_index:0, input_lane:0,
        super_root_siblings:[roots[1],pair,merkle_node_compress_24(&pair,&pair)],
    };
    let (change,recipient) = derive_output_salts_24(&nk,&salt);
    let rec = OutputNoteWitness24 {owner_key:[M31(41);10],value:600};
    let chg = OutputNoteWitness24 {owner_key:derive_owner_key_24(&nk),value:363};
    let public = PrivateTransferPublic24 {
        pool:[65;32],deployment_domain:[85;32],anchor_sequence:1,
        anchor_root:pair_forest_global_root_24(&roots),nullifier:derive_nullifier_24(&nk,&salt),
        asset_id,recipient_commitment:note_commitment_24(&rec.owner_key,600,asset_id,&recipient),
        change_commitment:note_commitment_24(&chg.owner_key,363,asset_id,&change),
        fee_amount:37,fee_payout_token_account:[153;32],delivery_digest:[170;32],
    };
    let lane = pair_forest_output_lane_24(&public.nullifier).unwrap();
    let live = if lane==0 {tree.append_one(leaf.leaf_digest()).unwrap().0} else {tree};
    let snapshot = PairLiveSnapshot24 {
        pool:public.pool,deployment_domain:public.deployment_domain,sequence:live.next_leaf_index,
        next_pair_index:live.next_leaf_index,current_root:live.root,frontier:live.frontier,
    };
    let (trace,stmt) = build_transfer_trace_24(&public,&input,&rec,&chg,snapshot,lane,1).unwrap();
    let proof = aspis_r1_cost_probe::f5w24_prover::check_fixed_master(&stmt,&trace,sweep);
    aspis_r1_cost_probe::f5w24_one_tx::verify_unobserved(&stmt,&proof,
        aspis_core::digest::LegacyHashFn(aspis_prover::HOST_HASH)).unwrap();
    assert_eq!(proof.len(),65372);
    proof
}
