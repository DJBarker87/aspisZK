//! Status: target not yet established. Local validator + real OS prover example.
//! Not a fixture sampler: all four notes are independent wallet OS draws, with
//! no lane filtering. An operator keeper provisions history pages with public deposits.
#![allow(deprecated)]
#[path = "local/support.rs"]
mod support;
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::{
    decode_digest_canonical, encode_digest_canonical, pool_v1::*, poseidon2::Digest,
};
use aspis_wallet::{
    delivery::{Delivery, SealedDelivery},
    submission::{Finalized, Rpc},
    terminal::Deployment,
    *,
};
use serde_json::{json, Value};
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};
use std::{
    fs,
    io::Write,
    os::unix::fs::{DirBuilderExt, OpenOptionsExt},
    path::{Path, PathBuf},
    str::FromStr,
    time::Instant,
};
use support::*;
const POOL: &str = "4hxEyoU8MC3oFMya8D8MAcvhCPhLfHKDP1Ji9byYycn1";
const REGISTRY: &str = "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q";
const VERIFIER: &str = "8EEVxFAXz9BSg5LKaBxRfTbSK5xZyFrshLfKQRASvvNC";
const UPLOAD: &str = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
const TOKEN: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const PROFILE: [u8; 32] = [
    0x57, 0x94, 0x73, 0x13, 0xd2, 0x32, 0x64, 0x1a, 0xd8, 0x15, 0x7d, 0x66, 0xbf, 0xaf, 0xfa, 0xb1,
    0x1e, 0x4c, 0x3a, 0x99, 0x33, 0x1d, 0x18, 0xf4, 0x4b, 0xfa, 0xca, 0xb6, 0x89, 0x97, 0x37, 0xd3,
];
const RELEASE: [u8; 32] = [
    0xe2, 0x94, 0xaf, 0xbc, 0x14, 0xef, 0x6a, 0xfe, 0x76, 0xb8, 0x47, 0xde, 0xf4, 0x44, 0x52, 0xf8,
    0x4c, 0xc3, 0x72, 0x80, 0x64, 0x65, 0x76, 0x07, 0xb5, 0x44, 0xa5, 0x39, 0xca, 0x9b, 0x32, 0x3a,
];
fn p(s: &str) -> Pubkey {
    Pubkey::from_str(s).unwrap()
}
fn ro(p: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(p, false)
}
fn rw(p: Pubkey) -> AccountMeta {
    AccountMeta::new(p, false)
}
fn signer(p: Pubkey, w: bool) -> AccountMeta {
    if w {
        AccountMeta::new(p, true)
    } else {
        AccountMeta::new_readonly(p, true)
    }
}
fn ix(p: Pubkey, a: Vec<AccountMeta>, d: impl AsRef<[u8]>) -> Instruction {
    Instruction {
        program_id: p,
        accounts: a,
        data: d.as_ref().to_vec(),
    }
}
fn digest(s: &Value) -> Digest {
    decode_digest_canonical(&unhex(s.as_str().unwrap()).try_into().unwrap()).unwrap()
}
fn cm(n: &Value) -> Digest {
    pool_v1_note_commitment(
        &digest(&n["owner"]),
        n["value"].as_u64().unwrap() as u32,
        M31(77),
        &digest(&n["salt"]),
    )
}
fn opening(n: &Value) -> NoteOpeningV1 {
    NoteOpeningV1::new(
        encode_digest_canonical(&digest(&n["owner"])),
        n["value"].as_u64().unwrap() as u32,
        77,
        encode_digest_canonical(&digest(&n["salt"])),
    )
    .unwrap()
}
fn output(n: &Value) -> PoolV1OutputNoteWitnessV1 {
    PoolV1OutputNoteWitnessV1 {
        owner_key: digest(&n["owner"]),
        salt: digest(&n["salt"]),
        value: n["value"].as_u64().unwrap() as u32,
    }
}
fn durable(path: &Path, data: &[u8]) {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .mode(0o600)
        .open(path)
        .unwrap();
    f.write_all(data).unwrap();
    f.sync_all().unwrap();
    fs::File::open(path.parent().unwrap())
        .unwrap()
        .sync_all()
        .unwrap();
}
fn resources(limit: u32) -> Vec<Instruction> {
    vec![ix(
        p("ComputeBudget111111111111111111111111111111"),
        vec![],
        [vec![2], limit.to_le_bytes().to_vec()].concat(),
    )]
}
fn check(s: Finalized) {
    assert_eq!(s, Finalized::Success);
}
fn checkpoint(
    b: &mut Bridge,
    d: &Deployment,
    master: Pubkey,
    lanes: &[Pubkey],
    payer: Pubkey,
    sequence: u64,
) -> Pubkey {
    let cp = pool_v1_pair_forest_checkpoint_address(&d.pool, &master, sequence).0;
    let mut a = vec![rw(master)];
    a.extend(lanes.iter().copied().map(ro));
    a.extend([rw(cp), signer(payer, true), ro(Pubkey::default())]);
    check(
        b.named(
            &format!("checkpoint-{sequence}"),
            &[
                resources(1_400_000),
                vec![ix(
                    d.pool,
                    a,
                    encode_pair_forest_checkpoint_instruction_v1(),
                )],
            ]
            .concat(),
            &["payer"],
        )
        .unwrap(),
    );
    cp
}
struct RetainedKeeper<'a> {
    private: &'a Path,
    spend: usize,
}
impl keeper::RetainKeeper for RetainedKeeper<'_> {
    fn retain_note(&mut self, note: &notes::Note, lane: u8, index: u64) -> Result<(), Error> {
        let name = format!("keeper-{}-{index}.json", self.spend);
        durable(&self.private.join(name),serde_json::to_vec(&json!({"key":hex(&encode_digest_canonical(note.nullifier_key())),"owner":hex(note.opening().owner_key()),"salt":hex(note.opening().salt()),"value":1,"lane":lane,"index":index,"recovery":"retain: this rehearsal does not redeem keeper notes; current pin supports full redemption"})).unwrap().as_slice());
        Ok(())
    }
}
fn main() {
    aspis_wallet::install_silent_panic_hook();
    let args: Vec<_> = std::env::args().collect();
    let phase = &args[1];
    let root = PathBuf::from(&args[2]);
    let record = root.join("public");
    let private = root.join("private");
    fs::create_dir_all(&root).unwrap();
    if !private.exists() {
        fs::DirBuilder::new().mode(0o700).create(&private).unwrap();
    }
    let python = std::env::var("ASPIS_LOCAL_PYTHON").unwrap();
    let mut b = Bridge::new(
        &python,
        &args[3],
        private.to_str().unwrap(),
        record.to_str().unwrap(),
    );
    let keys = b.call(json!({"op":"keys"})).unwrap();
    let payer = pk(&keys["payer"]);
    let gov = pk(&keys["governance"]);
    let mint = pk(&keys["mint"]);
    let source = pk(&keys["source"]);
    let destination = pk(&keys["destination"]);
    let pool = p(POOL);
    let registry = p(REGISTRY);
    let verifier = p(VERIFIER);
    let token = p(TOKEN);
    let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
    let lanes: Vec<_> = (0..8)
        .map(|l| {
            pool_v1_pair_forest_lane_address(&pool, &master, l)
                .unwrap()
                .0
        })
        .collect();
    let reg = aspis_registry::pool_v1_verifier_registry_v2_address(&registry, &master).0;
    let entry =
        aspis_registry::pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE).0;
    let d = Deployment {
        pool,
        mint,
        registry_program: registry,
        verifier,
        token_program: token,
    };
    let vault = pool_v1_vault_token_account_address(&pool, &master).0;
    if phase == "prepare" {
        ledger::DeviceLedger::provision_anchor(&private.join("device-anchor")).unwrap();
        let notes:Vec<_>=[1000,600,400,350].into_iter().map(|v| {
            let n=notes::generate_note(v,77).unwrap();
            json!({"key":hex(&encode_digest_canonical(n.nullifier_key())),"owner":hex(n.opening().owner_key()),"salt":hex(n.opening().salt()),"value":v})
        }).collect();
        let mut view = [0; 32];
        getrandom::fill(&mut view).unwrap();
        durable(
            &private.join("notes.json"),
            serde_json::to_vec(&json!({"notes":notes,"view":hex(&view)}))
                .unwrap()
                .as_slice(),
        );
        let genesis = root.join("genesis");
        fs::create_dir(&genesis).unwrap();
        use base64::{engine::general_purpose::STANDARD, Engine};
        // Agave 2.3.0's CLI maps "none" to Some(default pubkey), so preload
        // genuine immutable loader-v3 metadata around the exact pinned ELF bytes.
        let artifacts = PathBuf::from(std::env::var("ASPIS_LOCAL_ARTIFACTS").unwrap());
        let loader = p("BPFLoaderUpgradeab1e11111111111111111111111");
        for (name, id, expected) in [
            (
                "verifier.so",
                verifier,
                "97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678",
            ),
            (
                "pool.so",
                pool,
                "ef97f4f224d8ab2c654f94b4e5718e5ab01fc6f5a8109e345809c63af72d6a3e",
            ),
            (
                "upload.so",
                p(UPLOAD),
                "9b2ab3d41695d81bfb79b93931d9323515fcc28a35fd725253be5e41bdc45874",
            ),
            (
                "registry.so",
                registry,
                "7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab",
            ),
            (
                "noop/spl_noop.so",
                ciphertext_carrier::POOL_V1_TX_V1_CIPHERTEXT_CARRIER_PROGRAM_V2,
                "79ece80b350da5e04b53288585a3b5ba662019227d52f443c716c4c0b94387c9",
            ),
        ] {
            use sha2::{Digest as _, Sha256};
            let elf = fs::read(artifacts.join(name)).unwrap();
            assert_eq!(hex(&Sha256::digest(&elf)), expected);
            let data_address = Pubkey::find_program_address(&[id.as_ref()], &loader).0;
            let program = [
                2u32.to_le_bytes().to_vec(),
                data_address.to_bytes().to_vec(),
            ]
            .concat();
            let mut programdata = vec![0; 45];
            programdata[..4].copy_from_slice(&3u32.to_le_bytes());
            programdata.extend_from_slice(&elf);
            for (key, data, executable) in [(id, program, true), (data_address, programdata, false)]
            {
                let dump = json!({"pubkey":key.to_string(),"account":{"lamports":solana_program::rent::Rent::default().minimum_balance(data.len()),"data":[STANDARD.encode(&data),"base64"],"owner":loader.to_string(),"executable":executable,"rentEpoch":0,"space":data.len()}});
                durable(
                    &genesis.join(format!("{key}.json")),
                    serde_json::to_vec(&dump).unwrap().as_slice(),
                );
            }
        }
        durable(&record.join("setup-identities.json"),serde_json::to_vec(&json!({"status":"target not yet established","keys":keys,"master":master.to_string(),"lanes":lanes.iter().map(ToString::to_string).collect::<Vec<_>>(),"genesis_pages":0})).unwrap().as_slice());
        println!(
            "Status: target not yet established. Prepared retained notes; no genesis history pages."
        );
        return;
    }
    let n: Value = serde_json::from_slice(&fs::read(private.join("notes.json")).unwrap()).unwrap();
    let notes = n["notes"].as_array().unwrap();
    let view =
        ViewingSecretKeyV1::from_bytes(unhex(n["view"].as_str().unwrap()).try_into().unwrap())
            .unwrap();
    let viewing = view.public_key().unwrap();
    if phase == "finalize" {
        finish(
            &mut b,
            &d,
            &keys,
            &record,
            json!({"scope":"pilot times recovered separately from exact attempt receipts"}),
        );
        return;
    }
    let ledgerpath = private.join("device-ledger");
    if !ledgerpath.exists() {
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&ledgerpath)
            .unwrap();
    }
    let ledger =
        ledger::DeviceLedger::open_anchored(&ledgerpath, &private.join("device-anchor")).unwrap();
    let cpseed = "wallet2-verifier-checkpoint";
    let verifiercp = Pubkey::create_with_seed(&payer, cpseed, &verifier).unwrap();
    if phase == "resume_before_upload" {
        assert!(b
            .call(json!({"op":"pre_upload_resume"}))
            .unwrap()
            .as_bool()
            .unwrap());
    } else {
        assert_eq!(phase, "run");
        b.rpc(
            "requestAirdrop",
            json!([payer.to_string(), 20_000_000_000u64]),
        )
        .unwrap();
        let at = b.slot().unwrap() + 35;
        b.wait_until_slot(at).unwrap();
        // Local SPL setup, independent retained governance authority avoids ABI aliasing.
        for (name, address, size) in [
            ("mint", mint, 82usize),
            ("source", source, 165),
            ("destination", destination, 165),
        ] {
            let rent = b.rent(size).unwrap();
            let create = solana_program::system_instruction::create_account(
                &payer,
                &address,
                rent,
                size as u64,
                &token,
            );
            let data = if name == "mint" {
                [vec![20, 6], payer.to_bytes().to_vec(), vec![0]].concat()
            } else {
                [vec![18], gov.to_bytes().to_vec()].concat()
            };
            check(
                b.named(
                    &format!("create-{name}"),
                    &[create, ix(token, vec![rw(address), ro(mint)], data)]
                        .iter()
                        .cloned()
                        .map(|mut i| {
                            if name == "mint" && i.program_id == token {
                                i.accounts = vec![rw(mint)];
                            }
                            i
                        })
                        .collect::<Vec<_>>(),
                    &["payer", name],
                )
                .unwrap(),
            );
        }
        check(
            b.named(
                "mint-supply",
                &[ix(
                    token,
                    vec![rw(mint), rw(source), signer(payer, false)],
                    [vec![7], 2000u64.to_le_bytes().to_vec()].concat(),
                )],
                &["payer"],
            )
            .unwrap(),
        );
        let loader = p("BPFLoaderUpgradeab1e11111111111111111111111");
        let rd = Pubkey::find_program_address(&[registry.as_ref()], &loader).0;
        let vd = Pubkey::find_program_address(&[verifier.as_ref()], &loader).0;
        let rh: [u8; 32] =
            unhex("7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab")
                .try_into()
                .unwrap();
        let vh: [u8; 32] =
            unhex("97faf0cda9c7b798db862ba6226a677ab253c607e988f7f77d83fdc37ecc5678")
                .try_into()
                .unwrap();
        let activation = match b.account(entry, registry) {
            Ok(bytes) => {
                aspis_statement::pool_v1::verifier_registry::decode_verifier_registry_entry_v2(
                    &bytes,
                )
                .unwrap()
                .activation_slot
            }
            Err(_) => b.slot().unwrap() + 150,
        };
        check(
            b.named(
                "registry-init",
                &[ix(
                    registry,
                    vec![
                        rw(reg),
                        signer(gov, false),
                        signer(payer, true),
                        ro(Pubkey::default()),
                        ro(registry),
                        ro(rd),
                    ],
                    aspis_registry::encode_initialize_registry_v2(
                        master.to_bytes(),
                        [7; 32],
                        20,
                        rh,
                    ),
                )],
                &["payer", "governance"],
            )
            .unwrap(),
        );
        check(
            b.named(
                "registry-schedule",
                &[
                    resources(1_400_000),
                    vec![ix(
                        registry,
                        vec![
                            rw(reg),
                            rw(entry),
                            signer(gov, false),
                            signer(payer, true),
                            ro(Pubkey::default()),
                            ro(verifier),
                            ro(vd),
                        ],
                        aspis_registry::encode_schedule_profile_v2(
                            0,
                            verifier.to_bytes(),
                            PROFILE,
                            RELEASE,
                            POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
                            activation,
                            vh,
                        ),
                    )],
                ]
                .concat(),
                &["payer", "governance"],
            )
            .unwrap(),
        );
        b.wait_until_slot(activation + 1).unwrap();
        for (label, op, revision, mut a) in [
            (
                "registry-activate",
                aspis_registry::RegistryMutationOpcodeV1::Activate,
                1,
                vec![rw(reg), rw(entry)],
            ),
            (
                "registry-freeze",
                aspis_registry::RegistryMutationOpcodeV1::Freeze,
                2,
                vec![rw(reg)],
            ),
        ] {
            a.push(signer(gov, false));
            check(
                b.named(
                    label,
                    &[ix(
                        registry,
                        a,
                        aspis_registry::encode_simple_mutation_v2(op, revision).unwrap(),
                    )],
                    &["payer", "governance"],
                )
                .unwrap(),
            );
        }
        let initialization = PoolInitializationV1 {
            asset_mint: mint.to_bytes(),
            token_program: token.to_bytes(),
            asset_id: M31(77),
            deployment_domain: [5; 32],
            verifier_policy: VerifierPolicyV1 {
                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
                registry_program: registry.to_bytes(),
                registry_authority: [0; 32],
                policy_binding: [7; 32],
            },
        };
        let mut a = vec![rw(master)];
        a.extend(lanes.iter().copied().map(rw));
        a.extend([
            ro(mint),
            rw(vault),
            ro(token),
            signer(payer, true),
            ro(Pubkey::default()),
        ]);
        check(
            b.named(
                "pool-init",
                &[
                    resources(400000),
                    vec![ix(
                        pool,
                        a,
                        encode_pair_forest_initialize_instruction_v1(&initialization).unwrap(),
                    )],
                ]
                .concat(),
                &["payer"],
            )
            .unwrap(),
        );
        // Each payment OPEN now creates its own verifier buffer; no shared
        // user-funded buffer is allocated by fresh setup.

    }
    let source_data = b.account(source, token).unwrap();
    let source_amount = u64::from_le_bytes(source_data[64..72].try_into().unwrap());
    if source_amount != 0 && phase == "run" {
        let deposit = aspis_wallet::deposit::deposit_instruction(
            &d,
            [5; 32],
            payer,
            gov,
            source,
            0,
            true,
            Delivery {
                opening: &opening(&notes[0]),
                viewing_key: &viewing,
            },
        )
        .unwrap();
        check(
            b.named(
                "deposit",
                &[resources(1_400_000), vec![deposit]].concat(),
                &["payer", "governance"],
            )
            .unwrap(),
        );
    } else {
        // Resume after the finalized deposit: validate its public opening from
        // the retained transaction, rather than funding the same note twice.
        let prior = b.call(json!({"op":"deposited_opening"})).unwrap();
        assert_eq!(prior["owner"], notes[0]["owner"]);
        assert_eq!(prior["salt"], notes[0]["salt"]);
        assert_eq!(prior["amount"].as_u64(), Some(1000));
    }
    let mut leaves: Vec<Vec<Digest>> = vec![vec![]; 8];
    let inputlane = pool_v1_pair_forest_deposit_lane_v1(&cm(&notes[0])).unwrap() as usize;
    leaves[inputlane].push(
        PoolV1PairLeafWitnessV1::single_output(cm(&notes[0]))
            .unwrap()
            .leaf_digest()
            .unwrap(),
    );
    let mut input_lane = inputlane;
    let mut input_index = 0usize;
    let mut input_pair = PoolV1PairLeafWitnessV1::single_output(cm(&notes[0])).unwrap();
    let mut timings = Vec::new();
    for spend_index in 0..2 {
        let withdrawal = spend_index == 1;
        let inputnote = &notes[spend_index];
        let change = &notes[if withdrawal { 3 } else { 2 }];
        let nf = pool_v1_nullifier(&digest(&inputnote["key"]), &digest(&inputnote["salt"]));
        let outlane = pool_v1_pair_forest_output_lane_v1(&nf).unwrap() as usize;
        if phase == "resume_before_upload" {
            let prefix = format!("keeper-{spend_index}-");
            let mut retained: Vec<Value> = fs::read_dir(&private)
                .unwrap()
                .filter_map(|e| {
                    let e = e.unwrap();
                    if !e.file_name().to_string_lossy().starts_with(&prefix) {
                        return None;
                    }
                    Some(serde_json::from_slice(&fs::read(e.path()).unwrap()).unwrap())
                })
                .collect();
            retained.sort_by_key(|n| n["index"].as_u64().unwrap());
            for n in retained {
                let lane = n["lane"].as_u64().unwrap() as usize;
                assert_eq!(leaves[lane].len() as u64, n["index"].as_u64().unwrap());
                leaves[lane].push(
                    PoolV1PairLeafWitnessV1::single_output(cm(&n))
                        .unwrap()
                        .leaf_digest()
                        .unwrap(),
                );
            }
        }
        // Public missing-page failure is observed before proving or funding.
        let before_lane = decode_pool_v1_pair_forest_lane_state_v1(
            &b.account(lanes[outlane], pool).unwrap(),
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap();
        let page_key = pool_v1_root_page_address(
            &pool,
            &lanes[outlane],
            root_history_location(before_lane.tree.next_leaf_index).page_number,
        )
        .0;
        if before_lane.tree.next_leaf_index == 0 {
            assert!(b.account(page_key, pool).is_err());
            assert_eq!(
                keeper::check_page(lanes[outlane], 0, &before_lane.tree.root, &[]),
                Err(Error::OutputLaneUnprovisioned)
            );
        }
        // First output lane is filled through its last slot, then a public
        // keeper deposit rolls it to page 1. No genesis history allocation.
        let target_index = if spend_index == 0 {
            256
        } else if before_lane.tree.next_leaf_index == 0
            || before_lane.tree.next_leaf_index % 256 == 255
        {
            before_lane.tree.next_leaf_index + 1
        } else {
            before_lane.tree.next_leaf_index
        };
        for index in before_lane.tree.next_leaf_index..target_index {
            let name = format!("keeper-{spend_index}-{index}");
            let mut retention = RetainedKeeper {
                private: &private,
                spend: spend_index,
            };
            let (deposit, commitment) = if index == 0 || index % 256 >= 254 {
                let plan = keeper::provision_step(
                    &mut b,
                    &d,
                    [5; 32],
                    77,
                    outlane as u8,
                    payer,
                    gov,
                    source,
                    &viewing,
                    &mut retention,
                )
                .unwrap()
                .unwrap();
                (plan.instruction, plan.commitment)
            } else {
                // Fill the rollover fixture with the same public AS8D path.
                let note = keeper::operator_note_for_lane(outlane as u8, 77, 1024).unwrap();
                keeper::RetainKeeper::retain_note(&mut retention, &note, outlane as u8, index)
                    .unwrap();
                (
                    aspis_wallet::deposit::deposit_instruction(
                        &d,
                        [5; 32],
                        payer,
                        gov,
                        source,
                        index,
                        false,
                        Delivery {
                            opening: note.opening(),
                            viewing_key: &viewing,
                        },
                    )
                    .unwrap(),
                    note.commitment(),
                )
            };
            check(
                b.named(
                    &name,
                    &[resources(1_400_000), vec![deposit]].concat(),
                    &["payer", "governance"],
                )
                .unwrap(),
            );
            leaves[outlane].push(
                PoolV1PairLeafWitnessV1::single_output(commitment)
                    .unwrap()
                    .leaf_digest()
                    .unwrap(),
            );
            if index == 255 {
                println!(
                    "Status: target not yet established. Keeper rolled lane {outlane} to page 1."
                );
            }
        }
        let cp = checkpoint(&mut b, &d, master, &lanes, payer, spend_index as u64);
        let checkpoint =
            decode_pool_v1_pair_forest_checkpoint_v1(&b.account(cp, pool).unwrap()).unwrap();
        let lane = decode_pool_v1_pair_forest_lane_state_v1(
            &b.account(lanes[outlane], pool).unwrap(),
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap();
        let mut roots = Vec::new();
        let mut siblings = [POOL_V1_PAIR_EMPTY_ROOTS[0]; 20];
        for l in 0..8 {
            let mut nodes = leaves[l].clone();
            let mut index = input_index;
            for level in 0..20 {
                if l == input_lane {
                    siblings[level] = nodes
                        .get(index ^ 1)
                        .copied()
                        .unwrap_or(POOL_V1_PAIR_EMPTY_ROOTS[level]);
                    index >>= 1;
                }
                if nodes.is_empty() {
                    nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level + 1]);
                } else {
                    if nodes.len() % 2 == 1 {
                        nodes.push(POOL_V1_PAIR_EMPTY_ROOTS[level]);
                    }
                    nodes = nodes
                        .chunks(2)
                        .map(|s| pool_v1_tree_parent(&s[0], &s[1]))
                        .collect();
                }
            }
            roots.push(nodes[0]);
        }
        let mut super_siblings = [roots[0]; 3];
        let mut directions = [false; 3];
        let mut index = input_lane;
        for level in 0..3 {
            super_siblings[level] = roots[index ^ 1];
            directions[level] = index % 2 == 1;
            index >>= 1;
            roots = roots
                .chunks(2)
                .map(|s| pool_v1_tree_parent(&s[0], &s[1]))
                .collect();
        }
        assert_eq!(roots[0], checkpoint.global_root);
        let input = PoolV1PairForestInputNoteWitnessV1 {
            pair: aspis_statement::pool_v1::pair_trace::PoolV1PairInputNoteWitnessV1 {
                nullifier_key: digest(&inputnote["key"]),
                salt: digest(&inputnote["salt"]),
                value: inputnote["value"].as_u64().unwrap() as u32,
                pair_leaf: input_pair,
                selected_second: false,
                membership: PoolV1MembershipWitnessV1 {
                    siblings,
                    index: input_index as u32,
                },
            },
            super_root_siblings: super_siblings,
            super_root_directions: directions,
        };
        let context = PoolV1PaymentRelationContextV1 {
            runtime_binding: PoolV1PaymentRuntimeBindingV1 {
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: checkpoint.checkpoint_sequence,
                anchor_root: checkpoint.global_root,
                asset_id: M31(77),
            },
            spent_nullifiers: &[],
        };
        let live = PoolV1PairLiveSnapshotV1 {
            pool: master.to_bytes(),
            deployment_domain: [5; 32],
            sequence: lane.tree.next_leaf_index,
            next_pair_index: lane.tree.next_leaf_index,
            current_root: lane.tree.root,
            frontier: lane.tree.frontier,
        };
        let payment = if withdrawal {
            PoolV1PairForestTerminalPaymentV1::Withdrawal(PoolV1WithdrawalPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: checkpoint.checkpoint_sequence,
                anchor_root: checkpoint.global_root,
                nullifier: nf,
                asset_id: M31(77),
                amount: 250,
                destination_token_account: destination.to_bytes(),
                change_commitment: cm(change),
            })
        } else {
            PoolV1PairForestTerminalPaymentV1::PrivateTransfer(PoolV1PrivateTransferPublicV1 {
                fee_amount: 0,
                fee_payout_token_account: [0; 32],
                delivery_digest: [0; 32],
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                anchor_sequence: checkpoint.checkpoint_sequence,
                anchor_root: checkpoint.global_root,
                nullifier: nf,
                asset_id: M31(77),
                recipient_commitment: cm(&notes[1]),
                change_commitment: cm(change),
            })
        };
        let request = PoolV1PairForestTerminalRequestV1 {
            verifier_profile: PROFILE,
            verifier_release: RELEASE,
            pool_program: pool.to_bytes(),
            public: payment,
        };
        let transfer_witness = PoolV1PairForestPrivateTransferWitnessV1 {
            input,
            recipient: output(&notes[1]),
            change: output(change),
        };
        let withdrawal_witness = PoolV1PairForestWithdrawalWitnessV1 {
            input,
            change: output(change),
        };
        let recipient_opening = opening(&notes[1]);
        let change_opening = opening(change);
        // Seal the ciphertexts once, before proving: their digest is inside the proved statement.
        let sealed = SealedDelivery::seal(
            &request,
            live.next_pair_index,
            if withdrawal {
                None
            } else {
                Some(Delivery {
                    opening: &recipient_opening,
                    viewing_key: &viewing,
                })
            },
            Delivery {
                opening: &change_opening,
                viewing_key: &viewing,
            },
        )
        .unwrap();
        let request = sealed.bind(request);
        let prepared = if withdrawal {
            spend::PreparedSpend::withdrawal(request, sealed.clone(), &withdrawal_witness, context, live, 2)
        } else {
            spend::PreparedSpend::transfer(request, sealed.clone(), &transfer_witness, context, live, 2)
        }
        .unwrap();
        // Direct baseline: same public/witness compilation, fresh OS nonce seeds,
        // separate fresh reservations in the SAME per-device ledger, no broadcast.
        let mut session =
            session::PaymentSession::approve(&mut b, prepared, payer, 2_000_000_000, 2).unwrap();
        let started = Instant::now();
        let mut artifact = session.prove(&mut b, &d, &ledger, p(UPLOAD)).unwrap();
        let wallet_seconds = started.elapsed().as_secs_f64();
        timings.push(json!({"kind":if withdrawal{"withdrawal"}else{"transfer"},"wallet_seconds":wallet_seconds,"same_semantic_inputs":true,"fresh_distinct_nonces":true}));
        println!("Status: target not yet established. Real proof generated, spend {spend_index}, wallet {wallet_seconds:.3}s.");
        let prior_failed = !withdrawal && b.call(json!({"op":"failed_request","request":hex(&encode_pool_v1_pair_forest_terminal_request_v1(&request).unwrap())})).unwrap().as_bool().unwrap();
        if !withdrawal && !prior_failed {
            b.allow_rejection = true;
            let failed = submission::submit_session(
                &mut session,
                &mut b,
                artifact,
                &d,
                payer,
                verifiercp,
                &submission::terminal_resources(1).unwrap(),
                5_000_000,
            )
            .unwrap();
            assert_eq!(failed, Finalized::Rejected);
            b.allow_rejection = false;
            let data = b.account(vault, token).unwrap();
            assert!(u64::from_le_bytes(data[64..72].try_into().unwrap()) >= 1000);
            let reproved = Instant::now();
            // The reproof carries fresh ciphertexts (new HPKE encapsulations), never the failed attempt's.
            let fresh = SealedDelivery::seal(
                &aspis_wallet::delivery::without_delivery(request),
                live.next_pair_index,
                Some(Delivery {
                    opening: &recipient_opening,
                    viewing_key: &viewing,
                }),
                Delivery {
                    opening: &change_opening,
                    viewing_key: &viewing,
                },
            )
            .unwrap();
            assert_ne!(fresh.digest(), aspis_wallet::delivery::request_delivery_digest(&request));
            session.reseal(fresh).unwrap();
            artifact = session.prove(&mut b, &d, &ledger, p(UPLOAD)).unwrap();
            assert_ne!(
                aspis_wallet::delivery::request_delivery_digest(artifact.request()),
                aspis_wallet::delivery::request_delivery_digest(&request)
            );
            timings.push(json!({"kind":"transfer-reproof","wallet_seconds":reproved.elapsed().as_secs_f64(),"calls":session.calls(),"same_request":aspis_wallet::delivery::without_delivery(*artifact.request())==aspis_wallet::delivery::without_delivery(request),"fresh_delivery_digest":true}));
            assert_eq!(session.calls(), 2);
            assert!(matches!(
                session.prove(&mut b, &d, &ledger, p(UPLOAD)),
                Err(Error::ReproofLimit)
            ));
            durable(&record.join("budget-failure.json"),serde_json::to_vec(&json!({"status":"target not yet established","result":"failure","new_public_transactions":[],"scope":"exhausted explicit re-proof budget; not a planted prover-internal error"})).unwrap().as_slice());
        }
        let result = submission::submit_session(
            &mut session,
            &mut b,
            artifact,
            &d,
            payer,
            verifiercp,
            &submission::terminal_resources(1_400_000).unwrap(),
            5_000_000,
        )
        .unwrap();
        check(result);
        let leaf = if withdrawal {
            PoolV1PairLeafWitnessV1::single_output(cm(change)).unwrap()
        } else {
            PoolV1PairLeafWitnessV1::two_outputs(cm(&notes[1]), cm(change)).unwrap()
        };
        leaves[outlane].push(leaf.leaf_digest().unwrap());
        input_lane = outlane;
        input_index = lane.tree.next_leaf_index as usize;
        input_pair = leaf;
        let after = decode_pool_v1_pair_forest_lane_state_v1(
            &b.account(lanes[outlane], pool).unwrap(),
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap();
        assert_eq!(after.tree.next_leaf_index, lane.tree.next_leaf_index + 1);
    }
    finish(&mut b, &d, &keys, &record, json!(timings));
}

fn finish(b: &mut Bridge, d: &Deployment, keys: &Value, record: &Path, timings: Value) {
    let payer = pk(&keys["payer"]);
    let token = d.token_program;
    let master = pool_v1_pair_forest_master_address(&d.pool, &d.mint).0;
    let vault = pool_v1_vault_token_account_address(&d.pool, &master).0;
    let cpseed = "wallet2-verifier-checkpoint";
    let verifiercp = Pubkey::create_with_seed(&payer, cpseed, &d.verifier).unwrap();
    if b.balance(verifiercp).unwrap() != 0 {
        let mut close = vec![7, cpseed.len() as u8];
        close.extend_from_slice(cpseed.as_bytes());
        let instructions = [
            submission::terminal_resources(200000).unwrap(),
            vec![ix(
                d.verifier,
                vec![rw(verifiercp), signer(payer, true)],
                close,
            )],
        ]
        .concat();
        check(
            b.named("verifier-refund", &instructions, &["payer"])
                .unwrap(),
        );
    }
    assert_eq!(b.balance(verifiercp).unwrap(), 0);
    let source_data = b.account(pk(&keys["source"]), token).unwrap();
    let vault_data = b.account(vault, token).unwrap();
    let dest_data = b.account(pk(&keys["destination"]), token).unwrap();
    let amount = |d: &[u8]| u64::from_le_bytes(d[64..72].try_into().unwrap());
    assert_eq!(amount(&dest_data), 250);
    assert_eq!(
        amount(&source_data) + amount(&vault_data) + amount(&dest_data),
        2000
    );
    let report = json!({"status":"target not yet established","source_tokens":amount(&source_data),"vault_tokens":amount(&vault_data),"destination_tokens":250,"user_unspent_notes_total":750,"keeper_tokens_retained":amount(&vault_data)-750,"timings":timings,"payer_lamports_at_asset_check":b.balance(payer).unwrap(),"refund_destination":payer.to_string(),"genesis_preallocated_pages":0,"verifier_buffer_lamports":0});
    durable(
        &record.join("result.json"),
        serde_json::to_vec_pretty(&report).unwrap().as_slice(),
    );
    println!("{report}");
}
