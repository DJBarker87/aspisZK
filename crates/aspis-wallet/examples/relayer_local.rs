//! Native wallet + HTTP relay local-validator conformance runner.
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
use aspis_wallet::relayer::{HttpRelay, PublicationRequest, RelayTransport};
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
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    171, 236, 133, 28, 206, 63, 197, 225, 87, 78, 218, 242, 231, 36, 130, 19, 204, 69, 61, 48, 89,
    32, 23, 35, 78, 125, 92, 203, 78, 135, 242, 25,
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
    std::panic::set_hook(Box::new(|info| {
        eprintln!("relay test stopped at {:?}", info.location());
    }));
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
    // Demo gate: ASPIS_SOL=1 gives the test mint 9 decimals (SOL's), so the Pool derives a value unit of 1,000 base units. The Pool refuses
    // native (wrapped-SOL) vault and destination accounts (UnsupportedTokenConfiguration, "deferred"), so this is an ordinary mint.
    let sol = std::env::var("ASPIS_SOL").as_deref() == Ok("1");
    let mint = pk(&keys["mint"]);
    let source = pk(&keys["source"]);
    let payout = pk(&keys["payout"]);
    let funding = pk(&keys["funding"]);
    let keeper_payer = pk(&keys["keeper"]);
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
    // Demo gate: publish a checkpoint over the current lanes (any signer may), then exit. Used by the page server
    // before each payment so the proved anchor includes everything on chain.
    if phase == "checkpoint" {
        let sequence: u64 = args[4].parse().unwrap();
        let cp = checkpoint(&mut b, &d, master, &lanes, payer, sequence);
        println!("{cp}");
        return;
    }
    if phase == "prepare" {
        ledger::DeviceLedger::provision_anchor(&private.join("device-anchor")).unwrap();
        let notes:Vec<_>=[1000,600,363,313].into_iter().map(|v| {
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
                "a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61",
            ),
            (
                "pool.so",
                pool,
                "698c317d48a72633cb9e2a34b934d2640141c82bbaea8fd872b2cfd5391e8ccf",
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
        assert!(phase == "run" || phase == "serve");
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
            ("payout", payout, 165),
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
                [vec![20, if sol { 9 } else { 6 }], payer.to_bytes().to_vec(), vec![0]].concat()
            } else {
                [
                    vec![18],
                    if name == "payout" {
                        funding.to_bytes().to_vec()
                    } else {
                        gov.to_bytes().to_vec()
                    },
                ]
                .concat()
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
                    [vec![7], (if sol { 50_000_000u64 } else { 2000u64 }).to_le_bytes().to_vec()].concat(),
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
            unhex("a4ce4742bc3804cbe2d04d379736eb5dcd6849f102140e37a5f9c648f794fd61")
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
    if phase == "run" || phase == "serve" {
        b.rpc(
            "requestAirdrop",
            json!([funding.to_string(), 20_000_000_000u64]),
        )
        .unwrap();
        b.rpc(
            "requestAirdrop",
            json!([keeper_payer.to_string(), 2_000_000_000u64]),
        )
        .unwrap();
        let slot = b_slot(&mut b) + 35;
        b.wait_until_slot(slot).unwrap();
        b.call(json!({"op":"relay_config","deployment":{"pool":pool.to_string(),"mint":mint.to_string(),"registry_program":registry.to_string(),"verifier":verifier.to_string(),"token_program":token.to_string(),"upload_program":UPLOAD},"payout":payout.to_string()})).unwrap();
        b.call(json!({"op":"relay_start"})).unwrap();
    }
    if phase == "serve" {
        // Demo gate: provision every lane's first history page with a public keeper deposit, so any payment's
        // output lane exists; the page's own deposits then use ordinary indexes.
        for lane in 0..8u8 {
            let mut retention = RetainedKeeper { private: &private, spend: 10 + lane as usize };
            if let Some(plan) = keeper::provision_step(&mut b, &d, [5; 32], 77, lane, payer, gov, source, &viewing, &mut retention).unwrap() {
                check(b.named(&format!("provision-{lane}"), &[resources(1_400_000), vec![plan.instruction]].concat(), &["payer", "governance"]).unwrap());
            }
        }
        // Setup is complete and the relayer service and its proxy run inside the helper process.
        // Publish the public facts, then stay alive until killed.
        durable(
            &record.join("demo.json"),
            json!({"pool":pool.to_string(),"mint":mint.to_string(),"registry":registry.to_string(),"verifier":verifier.to_string(),"upload":UPLOAD,"pool_account":master.to_string(),"payer":payer.to_string(),"governance":gov.to_string(),"relayer":std::env::var("ASPIS_RELAYER_ADDRESS").unwrap()}).to_string().as_bytes(),
        );
        println!("serving");
        loop {
            std::thread::sleep(std::time::Duration::from_secs(3600));
        }
    }
    let mut relay = HttpRelay {
        address: std::env::var("ASPIS_RELAYER_ADDRESS").unwrap(),
    };
    let table = relay.fee_table().unwrap();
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
            before_lane.tree.next_leaf_index
                + if before_lane.tree.next_leaf_index == 0 {
                    1
                } else {
                    0
                }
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
                fee_amount: table.fee(77, withdrawal).unwrap(),
                fee_payout_token_account: table.payout,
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
                fee_amount: table.fee(77, withdrawal).unwrap(),
                fee_payout_token_account: table.payout,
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
        println!(
            "Relayer fee: {} pool-asset units (asset 77); shared payout {}",
            table.fee(77, withdrawal).unwrap(),
            payout
        );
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
        let mut prepared = if withdrawal {
            spend::PreparedSpend::withdrawal(request, sealed, &withdrawal_witness, context, live, 2)
        } else {
            spend::PreparedSpend::transfer(request, sealed, &transfer_witness, context, live, 2)
        }
        .unwrap();
        let started = Instant::now();
        b.call(json!({"op":"payment_begin","kind":if withdrawal {"withdrawal"}else{"transfer"}}))
            .unwrap();
        let mut artifact = prepared.prove(&ledger, p(UPLOAD), &mut b).unwrap();
        let mut request = PublicationRequest::from_artifact(artifact).unwrap();
        let mode = std::env::var("ASPIS_RELAYER_CASE").unwrap_or_else(|_| "normal".into());
        if !withdrawal && mode == "lane-moved" {
            let note = keeper::operator_note_for_lane(outlane as u8, 77, 1024).unwrap();
            keeper::RetainKeeper::retain_note(
                &mut RetainedKeeper {
                    private: &private,
                    spend: spend_index,
                },
                &note,
                outlane as u8,
                live.next_pair_index,
            )
            .unwrap();
            let deposit = aspis_wallet::deposit::deposit_instruction(
                &d,
                [5; 32],
                keeper_payer,
                gov,
                source,
                live.next_pair_index,
                false,
                Delivery {
                    opening: note.opening(),
                    viewing_key: &viewing,
                },
            )
            .unwrap();
            check(
                b.named(
                    "lane-move",
                    &[resources(1_400_000), vec![deposit]].concat(),
                    &["keeper", "governance"],
                )
                .unwrap(),
            );
            leaves[outlane].push(
                PoolV1PairLeafWitnessV1::single_output(note.commitment())
                    .unwrap()
                    .leaf_digest()
                    .unwrap(),
            );
        }
        let first = request.encode().unwrap();
        let result = relay.submit(&first).unwrap();
        if result == Finalized::Rejected {
            assert!(!withdrawal && (mode == "refusal" || mode == "lane-moved"));
            // Fresh OS nonce and proof. If the lane changed, recompile using
            // its new live snapshot while preserving the anchored witness.
            let lane = decode_pool_v1_pair_forest_lane_state_v1(
                &b.account(lanes[outlane], pool).unwrap(),
                &POOL_V1_PAIR_EMPTY_ROOTS,
            )
            .unwrap();
            let live = PoolV1PairLiveSnapshotV1 {
                pool: master.to_bytes(),
                deployment_domain: [5; 32],
                sequence: lane.tree.next_leaf_index,
                next_pair_index: lane.tree.next_leaf_index,
                current_root: lane.tree.root,
                frontier: lane.tree.frontier,
            };
            // A fresh proof carries FRESH ciphertexts (new HPKE encapsulations for both notes, sealed for
            // the new live pair index): never the stored bytes of the refused attempt.
            let refused_digest = first[356..388].to_vec();
            let unbound = aspis_wallet::delivery::without_delivery(request.request().to_owned());
            let resealed = SealedDelivery::seal(
                &unbound,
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
            assert_ne!(resealed.digest().to_vec(), refused_digest, "reproof reused the refused digest");
            let rebound = resealed.bind(unbound);
            prepared = spend::PreparedSpend::transfer(
                rebound,
                resealed,
                &transfer_witness,
                context,
                live,
                1,
            )
            .unwrap();
            artifact = prepared.prove(&ledger, p(UPLOAD), &mut b).unwrap();
            request = PublicationRequest::from_artifact(artifact).unwrap();
            let second = request.encode().unwrap();
            assert_ne!(&first[388..388 + 56503], &second[388..388 + 56503]);
            // Different carrier bytes and different statement digest: the two attempts share no ciphertext.
            assert_ne!(&first[356..388], &second[356..388]);
            assert_ne!(&first[388 + 56503..], &second[388 + 56503..]);
            assert!(first[388 + 56503..].chunks(144).all(|a| second[388 + 56503..].chunks(144).all(|b| a != b)));
            check(relay.submit(&second).unwrap());
            b.call(json!({"op":"retry_evidence","reason":mode,"fresh_proof":true,"first":hex(&first),"second":hex(&second)})).unwrap();
        } else {
            check(result)
        }
        b.call(json!({"op":"payment_end","kind":if withdrawal {"withdrawal"}else{"transfer"},"fee":37})).unwrap();
        timings.push(json!({"kind":if withdrawal{"withdrawal"}else{"transfer"},"seconds":started.elapsed().as_secs_f64()}));
        let leaf = if withdrawal {
            PoolV1PairLeafWitnessV1::single_output(cm(change)).unwrap()
        } else {
            PoolV1PairLeafWitnessV1::two_outputs(cm(&notes[1]), cm(change)).unwrap()
        };
        leaves[outlane].push(leaf.leaf_digest().unwrap());
        input_lane = outlane;
        input_index = leaves[outlane].len() - 1;
        input_pair = leaf;
        let after = decode_pool_v1_pair_forest_lane_state_v1(
            &b.account(lanes[outlane], pool).unwrap(),
            &POOL_V1_PAIR_EMPTY_ROOTS,
        )
        .unwrap();
        assert_eq!(after.tree.next_leaf_index, leaves[outlane].len() as u64);
    }
    b.call(json!({"op":"relay_stop"})).unwrap();
    let report = json!({"completed":true,"timings":timings,"payout":payout.to_string(),"funding":funding.to_string()});
    durable(
        &record.join("result.json"),
        serde_json::to_vec_pretty(&report).unwrap().as_slice(),
    );
}
fn b_slot(b: &mut Bridge) -> u64 {
    b.slot().unwrap()
}
