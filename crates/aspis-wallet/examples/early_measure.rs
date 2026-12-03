//! In-process measurement fallback when the local validator cannot parse v1.
use aspis_wallet::{Error, ledger::DeviceLedger, session::{EarlyProof, PaymentSession}, spend::PreparedSpend, submission::Rpc, terminal::Deployment, upload::RetainBase};
use aspis_core::field::M31;
use aspis_pool::POOL_V1_PAIR_EMPTY_ROOTS;
use aspis_statement::{derive_owner_key, pool_v1::*};
use solana_program::pubkey::Pubkey;
use std::{path::PathBuf, time::{Duration, Instant}, os::unix::fs::DirBuilderExt};
    fn redemption(
        d: &Deployment,
        value: u32,
        amount: u32,
        change_value: u32,
        calls: u32,
    ) -> Result<(PreparedSpend, PreparedSpend), Error> {
        let input_note = aspis_wallet::notes::generate_note(value, 77).unwrap();
        let change_note = aspis_wallet::notes::generate_change(change_value, 77).unwrap();
        let salt = aspis_statement::decode_digest_canonical(input_note.opening().salt()).unwrap();
        let leaf = PoolV1PairLeafWitnessV1::single_output(input_note.commitment()).unwrap();
        let lane = pool_v1_pair_forest_deposit_lane_v1(&input_note.commitment()).unwrap() as usize;
        let mut root = leaf.leaf_digest().unwrap();
        for level in 0..20 {
            root = pool_v1_tree_parent(&root, &POOL_V1_PAIR_EMPTY_ROOTS[level]);
        }
        let mut roots = [POOL_V1_PAIR_EMPTY_ROOTS[20]; 8];
        roots[lane] = root;
        let mut supers = [root; 3];
        let mut directions = [false; 3];
        let mut idx = lane;
        let mut count = 8;
        for level in 0..3 {
            supers[level] = roots[idx ^ 1];
            directions[level] = idx % 2 == 1;
            idx >>= 1;
            for j in 0..count / 2 {
                roots[j] = pool_v1_tree_parent(&roots[j * 2], &roots[j * 2 + 1]);
            }
            count /= 2;
        }
        let nf = pool_v1_nullifier(input_note.nullifier_key(), &salt);
        let public = PoolV1WithdrawalPublicV1 {
            pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                .0
                .to_bytes(),
            deployment_domain: [5; 32],
            anchor_sequence: 0,
            anchor_root: roots[0],
            nullifier: nf,
            asset_id: M31(77),
            amount,
            destination_token_account: [8; 32],
            change_commitment: change_note.commitment(),
            fee_amount: 0,
            fee_payout_token_account: [0; 32],
            delivery_digest: [0; 32],
        };
        let witness = PoolV1PairForestWithdrawalWitnessV1 {
            input: PoolV1PairForestInputNoteWitnessV1 {
                pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                    nullifier_key: *input_note.nullifier_key(),
                    salt,
                    value,
                    pair_leaf: leaf,
                    selected_second: false,
                    membership: PoolV1MembershipWitnessV1 {
                        siblings: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
                        index: 0,
                    },
                },
                super_root_siblings: supers,
                super_root_directions: directions,
            },
            change: PoolV1OutputNoteWitnessV1 {
                owner_key: derive_owner_key(change_note.nullifier_key()),
                salt: aspis_statement::decode_digest_canonical(change_note.opening().salt())
                    .unwrap(),
                value: change_value,
            },
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                    .0
                    .to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: 0,
                anchor_root: roots[0],
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint)
                .0
                .to_bytes(),
            deployment_domain: [5; 32],
            sequence: 0,
            next_pair_index: 0,
            current_root: POOL_V1_PAIR_EMPTY_ROOTS[20],
            frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: [1; 32],
            verifier_release: [2; 32],
            pool_program: d.pool.to_bytes(),
            public: PoolV1PairForestTerminalPaymentV1::Withdrawal(public),
        };
        let viewing = aspis_wallet::envelope::ViewingSecretKeyV1::from_bytes([13; 32]).unwrap().public_key().unwrap();
        let seal = || aspis_wallet::delivery::SealedDelivery::seal(
            &request,
            live.next_pair_index,
            None,
            aspis_wallet::delivery::Delivery { opening: change_note.opening(), viewing_key: &viewing },
        );
        let (first, second) = (seal()?, seal()?);
        Ok((
            PreparedSpend::withdrawal(first.bind(request), first, &witness, context, live, calls)?,
            PreparedSpend::withdrawal(second.bind(request), second, &witness, context, live, calls)?,
        ))
    }

    struct LaneRpc {
        accounts: Vec<(Pubkey, Vec<u8>)>,
        approvals: usize,
        trace: Vec<&'static str>,
        retention: Option<std::path::PathBuf>,
    }
    impl Rpc for LaneRpc {
        fn approve_payment(&mut self, _: &[u8], _: u64, _: u32) -> Result<(), Error> {
            self.approvals += 1;
            self.trace.push("approve");
            Ok(())
        }
        fn rent(&mut self, _: usize) -> Result<u64, Error> {
            Ok(0)
        }
        fn slot(&mut self) -> Result<u64, Error> {
            Ok(0)
        }
        fn recent_slot(&mut self) -> Result<u64, Error> {
            Ok(0)
        }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), Error> {
            Err(Error::Failed)
        }
        fn retain_plan(
            &mut self,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<(), Error> {
            Err(Error::Failed)
        }
        fn approve_funding(
            &mut self,
            _: Pubkey,
            _: &aspis_wallet::upload::SelectedUpload,
            _: &[solana_program::instruction::Instruction],
        ) -> Result<aspis_wallet::submission::Finalized, Error> {
            Err(Error::Failed)
        }
        fn execute_batch(
            &mut self,
            _: &[Vec<solana_program::instruction::Instruction>],
            _: &aspis_wallet::upload::SelectedUpload,
            _: Option<&solana_program::message::AddressLookupTableAccount>,
        ) -> Result<Vec<aspis_wallet::submission::Finalized>, Error> {
            Err(Error::Failed)
        }
        fn read_owned(&mut self, key: Pubkey, _: Pubkey) -> Result<Vec<u8>, Error> {
            self.trace.push("read");
            self.accounts
                .iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| v.clone())
                .ok_or(Error::Failed)
        }
        fn balance(&mut self, _: Pubkey) -> Result<u64, Error> {
            Ok(0)
        }
        fn fee(
            &mut self,
            _: &[solana_program::instruction::Instruction],
            _: Pubkey,
        ) -> Result<u64, Error> {
            Err(Error::Failed)
        }
    }
    impl RetainBase for LaneRpc {
        fn retain(&mut self, public: Pubkey, secret: &[u8; 32]) -> Result<(), Error> {
            use std::io::Write;
            use std::os::unix::fs::OpenOptionsExt;
            self.trace.push("retain");
            let path = self
                .retention
                .as_ref()
                .ok_or(Error::Failed)?
                .join(format!("base-{public}"));
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .mode(0o600)
                .open(path)
                .map_err(|_| Error::Failed)?;
            file.write_all(secret)
                .and_then(|_| file.sync_all())
                .map_err(|_| Error::Failed)
        }
    }
    fn lane_fixture() -> (Deployment, PreparedSpend, PreparedSpend, LaneRpc) {
        let d = Deployment {
            pool: Pubkey::new_from_array([1; 32]),
            mint: Pubkey::new_from_array([2; 32]),
            registry_program: Pubkey::new_from_array([3; 32]),
            verifier: Pubkey::new_from_array([5; 32]),
            token_program: Pubkey::new_from_array([6; 32]),
        };
        let (prepared, second) = redemption(&d, 1, 1, 0, 1).unwrap();
        let id = pool_v1_pair_forest_output_lane_v1(prepared.request().public.nullifier()).unwrap();
        let master = aspis_pool::pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
        let (address, bump) =
            aspis_pool::pool_v1_pair_forest_lane_address(&d.pool, &master, id).unwrap();
        let root = POOL_V1_PAIR_EMPTY_ROOTS[20];
        let lane = PoolV1PairForestLaneStateV1 {
            bump,
            master: master.to_bytes(),
            lane_id: id,
            tree: IncrementalMerkleTreeV1 {
                next_leaf_index: 0,
                root,
                frontier: core::array::from_fn(|i| POOL_V1_PAIR_EMPTY_ROOTS[i]),
            },
        };
        let mut page = vec![0; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        root_history::initialize_root_history_page_bytes_v1(
            &mut page,
            address.to_bytes(),
            0,
            &[root],
        )
        .unwrap();
        let accounts = vec![
            (
                address,
                encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS)
                    .unwrap()
                    .to_vec(),
            ),
            (
                aspis_pool::pool_v1_root_page_address(&d.pool, &address, 0).0,
                page,
            ),
        ];
        (
            d,
            prepared,
            second,
            LaneRpc {
                accounts,
                approvals: 0,
                trace: Vec::new(),
                retention: None,
            },
        )
    }

fn load() -> f64 {
    std::fs::read_to_string("/proc/loadavg").unwrap().split_whitespace().next().unwrap().parse().unwrap()
}
fn wait_load() -> f64 {
    let start = Instant::now();
    loop { let l = load(); if l <= 8.0 || start.elapsed() >= Duration::from_secs(300) { return l; } std::thread::sleep(Duration::from_secs(5)); }
}
fn directory(root: &std::path::Path, label: &str) -> PathBuf {
    let path = root.join(label); std::fs::DirBuilder::new().mode(0o700).create(&path).unwrap(); path
}
fn main() {
    let root = PathBuf::from(std::env::args().nth(1).expect("private output directory"));
    std::fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
    for (mode, delay) in [("ordinary",0), ("early",0), ("early",30), ("early",90)] {
        for n in 0..3 {
            let host_load = wait_load();
            let dir = directory(&root, &format!("{mode}-{delay}-{n}"));
            std::thread::Builder::new().stack_size(64*1024*1024).spawn(move || {
                let (d, prepared, _, mut rpc) = lane_fixture();
                rpc.retention = Some(dir.clone());
                let ledger = DeviceLedger::open(&dir).unwrap();
                let upload = Pubkey::new_from_array([88;32]);
                let specified = Instant::now();
                if mode == "ordinary" {
                    let approval = Instant::now();
                    let mut session = PaymentSession::approve(&mut rpc, prepared, Pubkey::default(), 1, 1).unwrap();
                    let _artifact = session.prove(&mut rpc, &d, &ledger, upload).unwrap();
                    let done = Instant::now();
                    println!("{}", serde_json::json!({"mode":mode,"d":delay,"load":host_load,"specified":0.0,"approval":approval.duration_since(specified).as_secs_f64(),"proof_done":done.duration_since(specified).as_secs_f64(),"approval_to_proof_done":done.duration_since(approval).as_secs_f64()}));
                } else {
                    let request = *prepared.request();
                    let started = Instant::now();
                    let worker = std::thread::Builder::new().stack_size(64*1024*1024).spawn(move || {
                        let early = EarlyProof::start(prepared, &mut rpc, &d, &ledger, upload).unwrap();
                        (early, rpc, d, Instant::now())
                    }).unwrap();
                    let scheduled = specified + Duration::from_secs(delay);
                    if let Some(wait) = scheduled.checked_duration_since(Instant::now()) { std::thread::sleep(wait); }
                    let (early, mut rpc, d, ready) = worker.join().unwrap();
                    let approval = Instant::now();
                    let (_session, _artifact) = PaymentSession::approve_early(&mut rpc, &d, early, &request, Pubkey::default(), 1, 1).ok().unwrap();
                    let released = Instant::now();
                    println!("{}", serde_json::json!({"mode":mode,"d":delay,"load":host_load,"specified":0.0,"start":started.duration_since(specified).as_secs_f64(),"ready":ready.duration_since(specified).as_secs_f64(),"approval":approval.duration_since(specified).as_secs_f64(),"released":released.duration_since(specified).as_secs_f64(),"user_wait":ready.checked_duration_since(scheduled).unwrap_or_default().as_secs_f64(),"approval_to_release":released.duration_since(approval).as_secs_f64()}));
                }
            }).unwrap().join().unwrap();
        }
    }
    let dir = directory(&root, "stale");
    std::thread::Builder::new().stack_size(64*1024*1024).spawn(move || {
        let (d, prepared, _, mut rpc) = lane_fixture(); rpc.retention = Some(dir.clone());
        let ledger = DeviceLedger::open(&dir).unwrap();
        let request = *prepared.request();
        let early = EarlyProof::start(prepared, &mut rpc, &d, &ledger, Pubkey::new_from_array([88;32])).unwrap();
        let mut lane = decode_pool_v1_pair_forest_lane_state_v1(&rpc.accounts[0].1, &POOL_V1_PAIR_EMPTY_ROOTS).unwrap();
        lane.tree = lane.tree.append_one_with_empty_roots([M31(7);8], &POOL_V1_PAIR_EMPTY_ROOTS).unwrap().0;
        rpc.accounts[0].1 = encode_pool_v1_pair_forest_lane_state_v1(&lane, &POOL_V1_PAIR_EMPTY_ROOTS).unwrap().to_vec();
        let err = PaymentSession::approve_early(&mut rpc, &d, early, &request, Pubkey::default(), 1, 1).err().unwrap();
        assert_eq!(err.0, Error::InvalidBinding); assert_eq!(rpc.approvals, 0);
        let (d, fresh, _, mut rpc) = lane_fixture(); rpc.retention = Some(dir.clone());
        let approval = Instant::now();
        let mut session = PaymentSession::approve(&mut rpc, fresh, Pubkey::default(), 1, 1).unwrap();
        let _artifact = session.prove(&mut rpc, &d, &ledger, Pubkey::new_from_array([88;32])).unwrap();
        println!("{}", serde_json::json!({"mode":"stale","error":format!("{:?}",err.0),"approvals_before_rejection":0,"fallback_approval_to_proof_done":approval.elapsed().as_secs_f64()}));
    }).unwrap().join().unwrap();
}
