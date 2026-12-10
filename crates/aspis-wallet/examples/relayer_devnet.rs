//! Devnet setup and checkpoint publisher for the hosted demo (not a gate). Derived from `relayer_local`'s setup and
//! `serve` phases, without airdrops, genesis preloading or an embedded relayer: the programs are the deployed devnet ones
//! and the relayer runs as its own service. Keys stay in the run's `private/` directory (helper `relayer_devnet_rpc.py`).
//! Phases: `setup RUN HELPER VERIFIER` (fee payout account, registry, Pool init, keeper provisioning of the 8 lanes),
//! `checkpoint RUN HELPER VERIFIER` (publishes the next checkpoint; prints `sequence address`).
#![allow(deprecated)]
#[path = "local/support.rs"]
mod support;
use aspis_core::field::M31;
use aspis_pool::*;
use aspis_statement::pool_v1::*;
use aspis_wallet::{submission::{Finalized, Rpc}, terminal::Deployment, *};
use serde_json::json;
use solana_program::{
    instruction::{AccountMeta, Instruction},
    pubkey::Pubkey,
};
use std::{fs, io::Write, os::unix::fs::{DirBuilderExt, OpenOptionsExt}, path::{Path, PathBuf}, str::FromStr};
use support::*;
const POOL: &str = "FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t";
const REGISTRY: &str = "9pWwAcBgwhnkA8JWSA6GvjpYqGzSibLF6GqGH8v6EC9Q";
const UPLOAD: &str = "9DYn3ykkW6JEgYVKst7y7Jd9SqxSjoSNUVTgnGCHWqx5";
const TOKEN: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const REGISTRY_HASH: &str = "7ad46f0d4b102a7c9699149d23bf6e065b6151feeaca95977d0a3146167d01ab";
const VERIFIER_HASH: &str = "e3af63e4f6c93632988d99852bb1d61b6f05a1e88b8dd406ad8e877ce48e6340";
const PROFILE: [u8; 32] = [
    0x7e, 0xb0, 0xf1, 0x0d, 0x80, 0xaf, 0xab, 0x5b, 0xac, 0x95, 0x68, 0x00, 0xb9, 0x38, 0x83, 0x10,
    0xd1, 0x38, 0xce, 0x5e, 0xc0, 0x2c, 0x0d, 0xf8, 0xe2, 0x08, 0xee, 0xb7, 0x5e, 0xc5, 0x86, 0x6e,
];
const RELEASE: [u8; 32] = [
    171, 236, 133, 28, 206, 63, 197, 225, 87, 78, 218, 242, 231, 36, 130, 19, 204, 69, 61, 48, 89,
    32, 23, 35, 78, 125, 92, 203, 78, 135, 242, 25,
];
/// Circle's devnet USDC mint (verified on chain: legacy SPL Token, 6 decimals).
const USDC: &str = "4zMMC9srt5Ri5X14GAgXhaHii3GnPAEERYPJgZJDncDU";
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
    if w { AccountMeta::new(p, true) } else { AccountMeta::new_readonly(p, true) }
}
fn ix(p: Pubkey, a: Vec<AccountMeta>, d: impl AsRef<[u8]>) -> Instruction {
    Instruction { program_id: p, accounts: a, data: d.as_ref().to_vec() }
}
fn durable(path: &Path, data: &[u8]) {
    let mut f = fs::OpenOptions::new().create_new(true).write(true).mode(0o600).open(path).unwrap();
    f.write_all(data).unwrap();
    f.sync_all().unwrap();
    fs::File::open(path.parent().unwrap()).unwrap().sync_all().unwrap();
}
fn resources(limit: u32) -> Vec<Instruction> {
    vec![ix(p("ComputeBudget111111111111111111111111111111"), vec![], [vec![2], limit.to_le_bytes().to_vec()].concat())]
}
fn check(s: Finalized) {
    assert_eq!(s, Finalized::Success);
}
struct RetainedKeeper<'a> {
    private: &'a Path,
    spend: usize,
}
impl keeper::RetainKeeper for RetainedKeeper<'_> {
    fn retain_note(&mut self, note: &notes::Note, lane: u8, index: u64) -> Result<(), Error> {
        let name = format!("keeper-{}-{index}.json", self.spend);
        durable(&self.private.join(name), serde_json::to_vec(&json!({"key":hex(&aspis_statement::encode_digest_canonical(note.nullifier_key())),"owner":hex(note.opening().owner_key()),"salt":hex(note.opening().salt()),"value":1,"lane":lane,"index":index})).unwrap().as_slice());
        Ok(())
    }
}
fn main() {
    std::panic::set_hook(Box::new(|info| eprintln!("devnet setup stopped at {:?}", info.location())));
    let args: Vec<_> = std::env::args().collect();
    let phase = &args[1];
    let root = PathBuf::from(&args[2]);
    let verifier = p(&args[4]);
    let record = root.join("public");
    let private = root.join("private");
    fs::create_dir_all(&record).unwrap();
    if !private.exists() {
        fs::DirBuilder::new().mode(0o700).create(&private).unwrap();
    }
    let python = std::env::var("ASPIS_LOCAL_PYTHON").unwrap();
    let mut b = Bridge::new(&python, &args[3], private.to_str().unwrap(), record.to_str().unwrap());
    let keys = b.call(json!({"op":"keys"})).unwrap();
    let payer = pk(&keys["payer"]);
    let gov = pk(&keys["governance"]);
    let mint = p(USDC);
    // The demo wallet: its USDC associated token account is the keeper's source (value-1 provisioning deposits).
    let user = pk(&keys["user"]);
    let ata_program = p("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
    let source = Pubkey::find_program_address(&[user.as_ref(), p(TOKEN).as_ref(), mint.as_ref()], &ata_program).0;
    let payout = pk(&keys["payout"]);
    let funding = pk(&keys["funding"]);
    let (pool, registry, token) = (p(POOL), p(REGISTRY), p(TOKEN));
    let master = pool_v1_pair_forest_master_address(&pool, &mint).0;
    let lanes: Vec<_> = (0..8).map(|l| pool_v1_pair_forest_lane_address(&pool, &master, l).unwrap().0).collect();
    let reg = aspis_registry::pool_v1_verifier_registry_v2_address(&registry, &master).0;
    let entry = aspis_registry::pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE).0;
    let d = Deployment { pool, mint, registry_program: registry, verifier, token_program: token };
    let vault = pool_v1_vault_token_account_address(&pool, &master).0;
    if phase == "checkpoint" {
        let state = decode_pool_v1_pair_forest_master_v1(&b.account(master, pool).unwrap()).unwrap();
        let sequence = state.next_checkpoint_sequence;
        let cp = pool_v1_pair_forest_checkpoint_address(&d.pool, &master, sequence).0;
        let mut a = vec![rw(master)];
        a.extend(lanes.iter().copied().map(ro));
        a.extend([rw(cp), signer(payer, true), ro(Pubkey::default())]);
        check(b.named(&format!("checkpoint-{sequence}"), &[resources(1_400_000), vec![ix(pool, a, encode_pair_forest_checkpoint_instruction_v1())]].concat(), &["payer"]).unwrap());
        println!("{sequence} {cp}");
        return;
    }
    if phase == "provision" {
        // Needs USDC in the demo wallet's associated token account (8 base units: value 1 per lane).
        provision(&mut b, &d, &private, payer, user, source);
        println!("provisioned");
        return;
    }
    assert_eq!(phase, "setup");
    // Circle's devnet USDC (6 decimals, Pool value unit 1). Nothing is minted: the demo wallet's USDC comes from Circle's
    // faucet. Only the relayer's fee payout token account is created here.
    {
        let rent = b.rent(165).unwrap();
        let create = solana_program::system_instruction::create_account(&payer, &payout, rent, 165, &token);
        let init = ix(token, vec![rw(payout), ro(mint)], [vec![18], funding.to_bytes().to_vec()].concat());
        check(b.named("create-payout", &[create, init], &["payer", "payout"]).unwrap());
    }
    let loader = p("BPFLoaderUpgradeab1e11111111111111111111111");
    let rd = Pubkey::find_program_address(&[registry.as_ref()], &loader).0;
    let vd = Pubkey::find_program_address(&[verifier.as_ref()], &loader).0;
    let rh: [u8; 32] = unhex(REGISTRY_HASH).try_into().unwrap();
    let vh: [u8; 32] = unhex(VERIFIER_HASH).try_into().unwrap();
    let activation = b.slot().unwrap() + 150;
    check(b.named("registry-init", &[ix(registry, vec![rw(reg), signer(gov, false), signer(payer, true), ro(Pubkey::default()), ro(registry), ro(rd)], aspis_registry::encode_initialize_registry_v2(master.to_bytes(), [7; 32], 20, rh))], &["payer", "governance"]).unwrap());
    check(b.named("registry-schedule", &[resources(1_400_000), vec![ix(registry, vec![rw(reg), rw(entry), signer(gov, false), signer(payer, true), ro(Pubkey::default()), ro(verifier), ro(vd)], aspis_registry::encode_schedule_profile_v2(0, verifier.to_bytes(), PROFILE, RELEASE, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, activation, vh))]].concat(), &["payer", "governance"]).unwrap());
    b.wait_until_slot(activation + 1).unwrap();
    for (label, op, revision, mut a) in [
        ("registry-activate", aspis_registry::RegistryMutationOpcodeV1::Activate, 1, vec![rw(reg), rw(entry)]),
        ("registry-freeze", aspis_registry::RegistryMutationOpcodeV1::Freeze, 2, vec![rw(reg)]),
    ] {
        a.push(signer(gov, false));
        check(b.named(label, &[ix(registry, a, aspis_registry::encode_simple_mutation_v2(op, revision).unwrap())], &["payer", "governance"]).unwrap());
    }
    let initialization = PoolInitializationV1 {
        asset_mint: mint.to_bytes(),
        token_program: token.to_bytes(),
        asset_id: M31(77),
        deployment_domain: [5; 32],
        verifier_policy: VerifierPolicyV1 {
            flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,
            registry_program: registry.to_bytes(),
            registry_authority: [0; 32],
            policy_binding: [7; 32],
        },
    };
    let mut a = vec![rw(master)];
    a.extend(lanes.iter().copied().map(rw));
    a.extend([ro(mint), rw(vault), ro(token), signer(payer, true), ro(Pubkey::default())]);
    check(b.named("pool-init", &[resources(400000), vec![ix(pool, a, encode_pair_forest_initialize_instruction_v1(&initialization).unwrap())]].concat(), &["payer"]).unwrap());
    durable(
        &record.join("demo.json"),
        json!({"pool":pool.to_string(),"mint":mint.to_string(),"registry":registry.to_string(),"verifier":verifier.to_string(),"upload":UPLOAD,"pool_account":master.to_string(),"registry_account":reg.to_string(),"registry_entry":entry.to_string(),"vault":vault.to_string(),"lanes":lanes.iter().map(ToString::to_string).collect::<Vec<_>>(),"payer":payer.to_string(),"governance":gov.to_string(),"source":source.to_string(),"user":user.to_string(),"payout":payout.to_string(),"funding":funding.to_string(),"activation_slot":activation}).to_string().as_bytes(),
    );
    println!("setup complete; provision after the demo wallet holds USDC");
}
fn provision(b: &mut Bridge, d: &Deployment, private: &Path, payer: Pubkey, user: Pubkey, source: Pubkey) {
    // Keeper provisioning (as the local gate's serve phase): one public deposit of value 1 per lane creates its first
    // history page, so any payment's output lane exists.
    let path = private.join("keeper-view.key");
    if !path.exists() {
        let mut seed = [0; 32];
        getrandom::fill(&mut seed).unwrap();
        durable(&path, &seed);
    }
    let view = ViewingSecretKeyV1::from_bytes(fs::read(&path).unwrap().try_into().unwrap()).unwrap();
    let viewing = view.public_key().unwrap();
    for lane in 0..8u8 {
        let mut retention = RetainedKeeper { private, spend: 10 + lane as usize };
        if let Some(plan) = keeper::provision_step(b, d, [5; 32], 77, lane, payer, user, source, &viewing, &mut retention).unwrap() {
            check(b.named(&format!("provision-{lane}"), &[resources(1_400_000), vec![plan.instruction]].concat(), &["payer", "user"]).unwrap());
        }
    }
}
