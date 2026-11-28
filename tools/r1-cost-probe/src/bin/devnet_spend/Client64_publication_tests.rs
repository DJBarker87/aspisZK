use super::*;

// Retained public fixture requests for executing both planner binaries.
#[test]
#[ignore = "writes public requests to PV_PLANNER_FIXTURES"]
fn publication_export_planner_fixtures() {
    let directory = std::path::PathBuf::from(std::env::var_os("PV_PLANNER_FIXTURES").unwrap());
    fs::create_dir_all(&directory).unwrap();
    let pool = Pubkey::new_from_array([31;32]);
    let mint = Pubkey::new_from_array([32;32]);
    let master = pool_v1_pair_forest_master_address(&pool,&mint).0;
    let mut lanes: [PoolV1PairForestLaneStateV1;8] = core::array::from_fn(|i| PoolV1PairForestLaneStateV1 {
        bump: pool_v1_pair_forest_lane_address(&pool,&master,i as u8).unwrap().1,
        master:master.to_bytes(),lane_id:i as u8,
        tree:IncrementalMerkleTreeV1 { next_leaf_index:0,root:POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier:core::array::from_fn(|j| POOL_V1_PAIR_EMPTY_ROOTS[j]) },
    });
    for n in 0..2 {
        let (_,_,cm)=note(n);
        let lane=pool_v1_pair_forest_deposit_lane_v1(&cm).unwrap() as usize;
        let leaf=PoolV1PairLeafWitnessV1::single_output(cm).unwrap().leaf_digest().unwrap();
        lanes[lane].tree=lanes[lane].tree.append_one_with_empty_roots(leaf,&POOL_V1_PAIR_EMPTY_ROOTS).unwrap().0;
    }
    let mut roots:Vec<_>=lanes.iter().map(|l| l.tree.root).collect();
    while roots.len()>1 { roots=roots.chunks(2).map(|s| pool_v1_tree_parent(&s[0],&s[1])).collect(); }
    let (checkpoint,bump)=pool_v1_pair_forest_checkpoint_address(&pool,&master,0);
    let cp=PoolV1PairForestCheckpointV1 { bump,master:master.to_bytes(),deployment_domain:[5;32],
        checkpoint_sequence:0,global_root:roots[0],lane_sequences:core::array::from_fn(|i|lanes[i].tree.next_leaf_index) };
    for withdrawal in [false,true] {
        for one_tx in [false,true] {
            let (_,_,cm)=note(0);let lane=pool_v1_pair_forest_deposit_lane_v1(&cm).unwrap() as usize;
            let mut q=json!({"action":"prove","note":0,"withdrawal":withdrawal,"one_tx":one_tx,
                "pool":pool.to_string(),"mint":mint.to_string(),"checkpoint":checkpoint.to_string(),
                "lane_bytes":super::super::hex(&encode_pool_v1_pair_forest_lane_state_v1(&lanes[lane],&POOL_V1_PAIR_EMPTY_ROOTS).unwrap()),
                "checkpoint_bytes":super::super::hex(&encode_pool_v1_pair_forest_checkpoint_v1(&cp).unwrap()),
                "proof_accounts":(1..=8).map(|i| Pubkey::new_from_array([i;32]).to_string()).collect::<Vec<_>>()});
            for (i,name) in ["payer","registry","verifier","public_account","verifier_checkpoint","destination"].iter().enumerate() {
                q[*name]=json!(Pubkey::new_from_array([i as u8+40;32]).to_string());
            }
            fs::write(directory.join(format!("{withdrawal}-{one_tx}.json")),serde_json::to_vec_pretty(&q).unwrap()).unwrap();
        }
    }
}
