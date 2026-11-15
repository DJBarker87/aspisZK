//! V2G review (lane V2G, 15 November 2026), test only. A black-box differential of the Pool deposit handler: this
//! SAME file is compiled into the base tree (093bd37aef4) and into the round tree (568e34ed9c3). Each run calls
//! `process_pair_forest_deposit_with_runtime_v1` on the same deterministic inputs and writes, per input, one line:
//! the result (or the panic), a hash of every account after the call (key, owner, lamports, flags, data), a hash of
//! the CPI log, and the complete sequence of heap requests the handler made (alloc, alloc_zeroed, realloc, dealloc,
//! with size and alignment; the test runtime's own work standing in for a cross-program call is not traced, the
//! Pool's copies after the call are). The two files are compared outside the test (`diff`). Inputs: lanes at chosen and
//! random leaf counts over the whole range 0..=2^20 with random frontier contents, and lane images mutated in the
//! tree, the header and the account. Nothing here is part of the program.

use super::*;
use crate::processor::x2f_test_support::MockCpi;
use crate::state::PoolInitializationV1;
use aspis_statement::pool_v1::{VerifierPolicyV1, POOL_V1_PAIR_FOREST_ALL_LANES_MASK};
use sha2::Digest as _;
use solana_program::instruction::Instruction;
use solana_sdk_ids::{bpf_loader, native_loader, system_program};
use std::{format, string::String, vec, vec::Vec};

// ---------------------------------------------------------------- heap request trace (this thread only, when on)
mod trace {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::Cell;
    use core::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
    use std::alloc::System;

    pub struct Tracing;
    const N: usize = 1 << 16;
    static LOG: [AtomicU64; N] = [const { AtomicU64::new(0) }; N];
    static LEN: AtomicUsize = AtomicUsize::new(0);
    std::thread_local! { static ON: Cell<bool> = const { Cell::new(false) }; }

    fn rec(kind: u64, layout: Layout, size: usize) {
        if ON.try_with(|on| on.get()).unwrap_or(false) {
            let i = LEN.fetch_add(1, Ordering::Relaxed);
            if i < N {
                let align = layout.align().trailing_zeros() as u64;
                LOG[i].store((kind << 62) | (align << 54) | (size as u64 & ((1 << 54) - 1)), Ordering::Relaxed);
            }
        }
    }

    unsafe impl GlobalAlloc for Tracing {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            rec(0, layout, layout.size());
            unsafe { System.alloc(layout) }
        }
        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            rec(1, layout, layout.size());
            unsafe { System.alloc_zeroed(layout) }
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            rec(2, layout, new_size);
            unsafe { System.realloc(ptr, layout, new_size) }
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            rec(3, layout, layout.size());
            unsafe { System.dealloc(ptr, layout) }
        }
    }

    #[global_allocator]
    static GLOBAL: Tracing = Tracing;

    pub fn start() {
        LEN.store(0, Ordering::Relaxed);
        ON.with(|on| on.set(true));
    }

    /// Off while the test runtime stands in for a cross-program call (on chain the callee's work does not use the
    /// Pool's heap); returns the previous state for `resume`.
    pub fn pause() -> bool {
        ON.with(|on| on.replace(false))
    }

    pub fn resume(was: bool) {
        ON.with(|on| on.set(was));
    }

    /// Stop and return the trace as text: `a` alloc, `z` alloc_zeroed, `r` realloc (new size), `f` dealloc, each
    /// `<kind><size>/<align>`; and the bytes the SDK's SBF bump allocator (region 0x300000000, 32 KiB, never frees,
    /// a realloc is a new allocation) would have handed out for this sequence of the handler's own requests. An
    /// estimate for comparison only: the entrypoint's own allocations are not in it.
    pub fn stop() -> (std::string::String, u64) {
        ON.with(|on| on.set(false));
        let len = LEN.load(Ordering::Relaxed);
        assert!(len <= N, "trace overflow");
        let mut out = std::string::String::new();
        let top = 0x3_0000_0000u64 + 32 * 1024;
        let mut pos = top;
        for i in 0..len {
            let v = LOG[i].load(Ordering::Relaxed);
            let kind = v >> 62;
            let align = 1u64 << ((v >> 54) & 0xff);
            let size = v & ((1 << 54) - 1);
            out.push(['a', 'z', 'r', 'f'][kind as usize]);
            out.push_str(&std::format!("{size}/{align} "));
            if kind != 3 {
                pos = pos.saturating_sub(size) & !(align - 1);
            }
        }
        (out, top - pos)
    }
}

// ---------------------------------------------------------------- accounts
#[derive(Clone, Debug)]
struct Acct {
    key: Pubkey,
    owner: Pubkey,
    lamports: u64,
    data: Vec<u8>,
    signer: bool,
    writable: bool,
    executable: bool,
}

impl Acct {
    fn info(&mut self) -> AccountInfo<'_> {
        AccountInfo::new(&self.key, self.signer, self.writable, &mut self.lamports, &mut self.data, &self.owner, self.executable, 0)
    }
}

fn rent_lamports(bytes: usize) -> u64 {
    Rent::default().minimum_balance(bytes).max(1)
}

fn token_data(mint: Pubkey, authority: Pubkey, amount: u64) -> Vec<u8> {
    let mut data = vec![0u8; crate::vault::LEGACY_SPL_TOKEN_ACCOUNT_BYTES];
    data[..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(authority.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    data
}

/// The system effects of `MockCpi` (create, allocate, assign, transfer) and the token transfer the deposit makes
/// (TransferChecked, discriminant 12: the amount moves from the source to the vault).
struct Runtime {
    system: MockCpi,
    log: Vec<String>,
}

impl Runtime {
    fn apply(&mut self, ix: &Instruction, infos: &[AccountInfo<'_>], signed: bool) -> ProgramResult {
        let was = trace::pause();
        let result = self.apply_untraced(ix, infos, signed);
        trace::resume(was);
        result
    }

    fn apply_untraced(&mut self, ix: &Instruction, infos: &[AccountInfo<'_>], signed: bool) -> ProgramResult {
        if ix.program_id == crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID {
            self.log.push(format!(
                "token signed={signed} accounts={:?} infos={:?} data={:?}",
                ix.accounts.iter().map(|m| (m.pubkey, m.is_signer, m.is_writable)).collect::<Vec<_>>(),
                infos.iter().map(|i| *i.key).collect::<Vec<_>>(),
                ix.data
            ));
            if ix.data.first() != Some(&12) || ix.data.len() != 10 || infos.len() != 5 {
                return Err(ProgramError::Custom(0x7e57));
            }
            let amount = u64::from_le_bytes(ix.data[1..9].try_into().unwrap());
            let source = u64::from_le_bytes(infos[0].try_borrow_data()?[64..72].try_into().unwrap());
            let vault = u64::from_le_bytes(infos[2].try_borrow_data()?[64..72].try_into().unwrap());
            let source = source.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
            crate::vault::write_token_amount_for_test(&infos[0], source)?;
            crate::vault::write_token_amount_for_test(&infos[2], vault + amount)
        } else {
            let result = self.system.apply(ix, infos, signed);
            self.log.push(self.system.calls.last().cloned().unwrap_or_default());
            result
        }
    }
}

impl PoolCpiRuntimeV1 for Runtime {
    fn invoke<'info>(&mut self, instruction: &Instruction, account_infos: &[AccountInfo<'info>]) -> ProgramResult {
        self.apply(instruction, account_infos, false)
    }

    fn invoke_signed<'info>(
        &mut self,
        instruction: &Instruction,
        account_infos: &[AccountInfo<'info>],
        _signer_seeds: &[&[&[u8]]],
    ) -> ProgramResult {
        self.apply(instruction, account_infos, true)
    }

    crate::processor::test_cpi_copy_methods!();
}

// ---------------------------------------------------------------- deterministic inputs
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    fn digest(&mut self) -> Digest {
        core::array::from_fn(|_| M31((self.next() % u64::from(aspis_core::field::P)) as u32))
    }
}

const CAP: u64 = POOL_V1_PAIR_CAPACITY;
const E: &[Digest; POOL_V1_PAIR_TREE_DEPTH + 1] = &POOL_V1_PAIR_EMPTY_ROOTS;

/// The root a non-full frontier stands for: level by level from the leaf level, an inactive level pairs the running
/// node with that level's empty root on the right, an active level pairs the stored left sibling with it.
fn reference_root(n: u64, frontier: &[Digest; POOL_V1_PAIR_TREE_DEPTH]) -> Digest {
    let mut node = E[0];
    for level in 0..POOL_V1_PAIR_TREE_DEPTH {
        node = if (n >> level) & 1 == 0 {
            pool_v1_tree_parent(&node, &E[level])
        } else {
            pool_v1_tree_parent(&frontier[level], &node)
        };
    }
    node
}

/// A consistent tree at `n` leaves: random active frontier slots, empty inactive slots, the matching root; a full
/// tree has an empty frontier and an explicit (here random) root.
fn valid_tree(n: u64, rng: &mut Rng) -> IncrementalMerkleTreeV1 {
    let mut frontier: [Digest; POOL_V1_PAIR_TREE_DEPTH] = core::array::from_fn(|level| E[level]);
    if n >= CAP {
        return IncrementalMerkleTreeV1 { next_leaf_index: n, root: rng.digest(), frontier };
    }
    for (level, slot) in frontier.iter_mut().enumerate() {
        if (n >> level) & 1 == 1 {
            *slot = rng.digest();
        }
    }
    IncrementalMerkleTreeV1 { next_leaf_index: n, root: reference_root(n, &frontier), frontier }
}

/// The lane account image written byte by byte (header as the encoder writes it; tree fields raw, no validation).
fn raw_lane_image(lane_id: u8, master: &Pubkey, bump: u8, tree: &IncrementalMerkleTreeV1) -> Vec<u8> {
    let mut image = vec![0u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES];
    image[..4].copy_from_slice(&POOL_V1_PAIR_FOREST_LANE_MAGIC);
    image[4] = POOL_V1_PAIR_FOREST_LANE_VERSION;
    image[5] = lane_id;
    image[6] = POOL_V1_PAIR_FOREST_LANE_COUNT as u8;
    image[7] = POOL_V1_PAIR_TREE_DEPTH as u8;
    image[8..40].copy_from_slice(&POOL_V1_PAIR_FOREST_ACCOUNT_FORMAT_BINDING);
    image[40..72].copy_from_slice(master.as_ref());
    image[72] = bump;
    let t = &mut image[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES..];
    t[..4].copy_from_slice(&POOL_V1_TREE_STATE_MAGIC);
    t[4] = POOL_V1_TREE_STATE_VERSION;
    t[5] = POOL_V1_PAIR_TREE_DEPTH as u8;
    t[6] = POOL_V1_TREE_HASH_VERSION;
    t[7] = POOL_V1_DIGEST_ENCODING_VERSION;
    t[8..16].copy_from_slice(&tree.next_leaf_index.to_le_bytes());
    t[16..48].copy_from_slice(&encode_digest_canonical(&tree.root));
    for (level, node) in tree.frontier.iter().enumerate() {
        t[48 + 32 * level..80 + 32 * level].copy_from_slice(&encode_digest_canonical(node));
    }
    image
}

/// One deposit input: the instruction and the complete account list.
struct Input {
    label: String,
    instruction: Vec<u8>,
    accounts: Vec<Acct>,
}

struct World {
    program_id: Pubkey,
    initialized: Vec<Acct>,
}

impl World {
    fn new() -> Self {
        let program_id = Pubkey::new_from_array([0x5a; 32]);
        let mint = Pubkey::new_from_array([0x6b; 32]);
        let master = pool_v1_pair_forest_master_address(&program_id, &mint).0;
        let mut accounts = vec![Acct {
            key: master,
            owner: program_id,
            lamports: rent_lamports(POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),
            data: vec![0u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES],
            signer: false,
            writable: true,
            executable: false,
        }];
        for lane in 0..POOL_V1_PAIR_FOREST_LANE_COUNT {
            accounts.push(Acct {
                key: pool_v1_pair_forest_lane_address(&program_id, &master, lane as u8).unwrap().0,
                owner: program_id,
                lamports: rent_lamports(POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),
                data: vec![0u8; POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES],
                signer: false,
                writable: true,
                executable: false,
            });
        }
        let mut mint_data = vec![0u8; crate::vault::LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES];
        mint_data[45] = 1;
        accounts.push(Acct { key: mint, owner: crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID, lamports: 1, data: mint_data, signer: false, writable: false, executable: false });
        let vault_authority = crate::pool_v1_vault_authority_address(&program_id, &master).0;
        accounts.push(Acct {
            key: crate::pool_v1_vault_token_account_address(&program_id, &master).0,
            owner: crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID,
            lamports: rent_lamports(crate::vault::LEGACY_SPL_TOKEN_ACCOUNT_BYTES),
            data: token_data(mint, vault_authority, 0),
            signer: false,
            writable: true,
            executable: false,
        });
        accounts.push(Acct { key: crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID, owner: bpf_loader::id(), lamports: 1, data: Vec::new(), signer: false, writable: false, executable: true });
        accounts.push(Acct { key: Pubkey::new_from_array([0x7c; 32]), owner: system_program::id(), lamports: 1_000_000_000_000, data: Vec::new(), signer: true, writable: true, executable: false });
        accounts.push(Acct { key: system_program::id(), owner: native_loader::id(), lamports: 1, data: Vec::new(), signer: false, writable: false, executable: true });
        let initialization = PoolInitializationV1 {
            asset_mint: mint.to_bytes(),
            token_program: crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID.to_bytes(),
            asset_id: M31(4),
            deployment_domain: [5u8; 32],
            verifier_policy: VerifierPolicyV1 { flags: 1, registry_program: [6u8; 32], registry_authority: [0u8; 32], policy_binding: [7u8; 32] },
        };
        let ix = encode_pair_forest_initialize_instruction_v1(&initialization).unwrap();
        {
            let infos: Vec<_> = accounts.iter_mut().map(Acct::info).collect();
            let mut runtime = Runtime { system: MockCpi::new(None), log: Vec::new() };
            process_pair_forest_initialize_with_runtime_v1(&program_id, &infos, &ix, &Rent::default(), &mut runtime).unwrap();
        }
        let master_state = decode_pool_v1_pair_forest_master_v1(&accounts[0].data).unwrap();
        assert_eq!(master_state.initialized_lane_mask, POOL_V1_PAIR_FOREST_ALL_LANES_MASK);
        Self { program_id, initialized: accounts }
    }

    fn master_key(&self) -> Pubkey {
        self.initialized[0].key
    }

    fn lane_key(&self, lane_id: u8) -> Pubkey {
        self.initialized[1 + usize::from(lane_id)].key
    }

    fn lane_bump(&self, lane_id: u8) -> u8 {
        pool_v1_pair_forest_lane_address(&self.program_id, &self.master_key(), lane_id).unwrap().1
    }

    fn page(&self, lane_key: &Pubkey, page_number: u64, roots: &[Digest]) -> Acct {
        let mut data = vec![0u8; POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES];
        if !roots.is_empty() {
            write_new_page_unchecked(&mut data, lane_key, page_number, page_number * POOL_V1_ROOT_HISTORY_CAPACITY as u64, roots);
        }
        Acct {
            key: pool_v1_root_page_address(&self.program_id, lane_key, page_number).0,
            owner: self.program_id,
            lamports: rent_lamports(POOL_V1_ROOT_HISTORY_PAGE_ACCOUNT_BYTES),
            data,
            signer: false,
            writable: true,
            executable: false,
        }
    }

    fn fresh_page(&self, lane_key: &Pubkey, page_number: u64, system_owned: bool) -> Acct {
        let mut page = self.page(lane_key, page_number, &[]);
        if system_owned {
            page.owner = system_program::id();
            page.lamports = 0;
            page.data = Vec::new();
        }
        page
    }

    /// The deposit accounts for a lane whose stored image is `image`, with the page shape the stored leaf count
    /// `n` and root call for (genesis at 0, same page, rollover at a page's last slot). A stored count above the
    /// capacity gets a same-page shape at page 0 (the lane decoder runs first and rejects it).
    #[allow(clippy::too_many_arguments)]
    fn input(&self, label: String, request: &DepositRequestV1<'_>, lane_id: u8, image: Vec<u8>, n: u64, root: Digest, rng: &mut Rng, fresh_system_owned: bool) -> Input {
        let lane_key = self.lane_key(lane_id);
        let mut lane = self.initialized[1 + usize::from(lane_id)].clone();
        lane.data = image;
        let mut master = self.initialized[0].clone();
        master.writable = false;
        let mint = self.initialized[9].clone();
        let authority = Acct { key: Pubkey::new_from_array([0x3a; 32]), owner: system_program::id(), lamports: 1, data: Vec::new(), signer: true, writable: false, executable: false };
        let source = Acct {
            key: Pubkey::new_from_array([0x2b; 32]),
            owner: crate::vault::LEGACY_SPL_TOKEN_PROGRAM_ID,
            lamports: 1,
            data: token_data(mint.key, authority.key, 1_000_000_000),
            signer: false,
            writable: true,
            executable: false,
        };
        let (vault, token, payer, system) = (self.initialized[10].clone(), self.initialized[11].clone(), self.initialized[12].clone(), self.initialized[13].clone());
        let page_cap = POOL_V1_ROOT_HISTORY_CAPACITY as u64;
        let accounts = if n == 0 {
            vec![master, lane, self.fresh_page(&lane_key, 0, fresh_system_owned), mint, source, authority, vault, token, payer, system]
        } else if n <= CAP {
            let location = root_history_location(n);
            let mut roots: Vec<Digest> = (0..location.slot).map(|_| rng.digest()).collect();
            roots.push(root);
            let mut current = self.page(&lane_key, location.page_number, &roots);
            if n % page_cap == page_cap - 1 {
                // rollover: the full current page is read only, the next page is fresh
                current.writable = false;
                let next = self.fresh_page(&lane_key, location.page_number + 1, fresh_system_owned);
                vec![master, lane, current, next, mint, source, authority, vault, token, payer, system]
            } else {
                vec![master, lane, current, mint, source, authority, vault, token]
            }
        } else {
            let current = self.page(&lane_key, 0, &[root]);
            vec![master, lane, current, mint, source, authority, vault, token]
        };
        Input { label, instruction: encode_pair_forest_deposit_instruction_v1(request).unwrap(), accounts }
    }
}

fn sha_hex(bytes: &[u8]) -> String {
    sha2::Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Run the handler on one input; return its record line and whether it returned Ok.
fn run(world: &World, mut input: Input) -> (String, Result<(), String>) {
    let mut runtime = Runtime { system: MockCpi::new(None), log: Vec::new() };
    let infos: Vec<_> = input.accounts.iter_mut().map(Acct::info).collect();
    trace::start();
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        process_pair_forest_deposit_with_runtime_v1(&world.program_id, &infos, &input.instruction, &Rent::default(), &mut runtime)
    }));
    let (heap, bump) = trace::stop();
    let result = match &outcome {
        Ok(Ok(())) => Ok(()),
        Ok(Err(err)) => Err(format!("{err:?}")),
        Err(_) => Err("PANIC".into()),
    };
    // Every account as the AccountInfo shows it after the call (a created account's data lives behind the info).
    let mut state = Vec::new();
    for info in &infos {
        let data = info.try_borrow_data().map(|d| d.to_vec()).unwrap_or_else(|_| b"BORROWED".to_vec());
        state.extend_from_slice(info.key.as_ref());
        state.extend_from_slice(info.owner.as_ref());
        state.extend_from_slice(&info.lamports().to_le_bytes());
        state.extend_from_slice(&[info.is_signer as u8, info.is_writable as u8, info.executable as u8]);
        state.extend_from_slice(&(data.len() as u64).to_le_bytes());
        state.extend_from_slice(&data);
    }
    let lane_after = sha_hex(&infos[1].try_borrow_data().map(|d| d.to_vec()).unwrap_or_default());
    drop(infos);
    let line = format!(
        "{} | result={:?} | state={} | lane={} | cpi={} | ncpi={} | heap_bump_bytes={} | heap={}\n",
        input.label,
        result,
        sha_hex(&state),
        &lane_after[..16],
        sha_hex(runtime.log.join("\n").as_bytes()),
        runtime.log.len(),
        bump,
        heap.trim_end()
    );
    (line, result)
}

fn request(rng: &mut Rng) -> DepositRequestV1<'static> {
    DepositRequestV1 { owner_key: rng.digest(), amount: 1 + (rng.next() % 1_000_000) as u32, salt: rng.digest(), encrypted_note_payload: b"v2g-note" }
}

fn lane_of(world: &World, request: &DepositRequestV1<'_>) -> u8 {
    let master = decode_pool_v1_pair_forest_master_v1(&world.initialized[0].data).unwrap();
    let commitment = pool_v1_note_commitment(&request.owner_key, request.amount, master.identity.asset_id, &request.salt);
    pool_v1_pair_forest_deposit_lane_v1(&commitment).unwrap()
}

/// Leaf counts: small, every power of two and its neighbours, the page boundaries, the last slots, the full tree.
fn chosen_counts() -> Vec<u64> {
    let mut out: Vec<u64> = (0..=9).collect();
    for k in 2..=20u32 {
        let p = 1u64 << k;
        for v in [p - 2, p - 1, p, p + 1] {
            if v <= CAP {
                out.push(v);
            }
        }
    }
    out.extend([254, 255, 256, 257, 511, 512, 513, 767, 768, CAP - 257, CAP - 256, CAP - 255, CAP - 3, CAP - 2, CAP - 1, CAP]);
    out.sort_unstable();
    out.dedup();
    out
}

fn write_out(name: &str, lines: &[String]) {
    if let Ok(dir) = std::env::var("V2G_OUT") {
        let profile = if cfg!(debug_assertions) { "debug" } else { "release" };
        let path = format!("{dir}/{name}-{profile}.txt");
        std::fs::write(&path, lines.concat()).unwrap();
        std::println!("wrote {} lines to {path}", lines.len());
    }
}

/// Consistent lanes: every chosen count with four random frontiers and requests (genesis pages alternately
/// program-owned zeroed and system-owned empty), and 600 uniformly random counts in 0..=2^20.
#[test]
fn v2g_deposit_valid_lanes() {
    // the creation of a system-owned fresh page reads the Rent sysvar (Rent::get); the test stub provides it
    let _rent = crate::processor::x2f_test_support::rent_stub();
    let world = World::new();
    let mut rng = Rng(0x0002_9e37_79b9_7f4a);
    let mut counts: Vec<(u64, usize)> = chosen_counts().into_iter().flat_map(|n| (0..4).map(move |j| (n, j))).collect();
    for j in 0..600 {
        counts.push((rng.next() % (CAP + 1), j));
    }
    let (mut lines, mut ok, mut full) = (Vec::new(), 0, 0);
    for (case, (n, j)) in counts.into_iter().enumerate() {
        let req = request(&mut rng);
        let lane_id = lane_of(&world, &req);
        let tree = valid_tree(n, &mut rng);
        let image = raw_lane_image(lane_id, &world.master_key(), world.lane_bump(lane_id), &tree);
        if n < CAP {
            // the generator's lane is one the handler's codec accepts and re-encodes byte for byte
            let decoded = decode_pool_v1_pair_forest_lane_state_v1(&image, E).expect("consistent lane");
            assert_eq!(encode_pool_v1_pair_forest_lane_state_v1(&decoded, E).unwrap().to_vec(), image);
        }
        let label = format!("valid case={case} n={n} lane={lane_id} amount={} fresh_system_owned={}", req.amount, j % 2 == 1);
        let input = world.input(label, &req, lane_id, image, n, tree.root, &mut rng, j % 2 == 1);
        let (line, result) = run(&world, input);
        if n < CAP {
            assert_eq!(result, Ok(()), "{line}");
            ok += 1;
        } else {
            assert!(result.is_err(), "{line}");
            full += 1;
        }
        lines.push(line);
    }
    std::println!("v2g valid lanes: {ok} accepted, {full} full-tree inputs rejected");
    write_out("valid", &lines);
}

/// Mutated lanes: from consistent lanes at a spread of counts, one change each to the tree fields (root, active and
/// inactive frontier slots, leaf count, non-canonical limbs), to the lane header, or to the account. Every input is
/// run through the handler and recorded, whatever the outcome.
#[test]
fn v2g_deposit_mutated_lanes() {
    // the creation of a system-owned fresh page reads the Rent sysvar (Rent::get); the test stub provides it
    let _rent = crate::processor::x2f_test_support::rent_stub();
    let world = World::new();
    let mut rng = Rng(0x0007_f4a7_c159_e3b5);
    let mut counts = vec![0u64, 1, 2, 3, 5, 7, 8, 13, 127, 128, 255, 256, 257, 511, 4095, 65_535, 65_536, 699_050, CAP - 2, CAP - 1, CAP];
    for _ in 0..30 {
        counts.push(rng.next() % CAP);
    }
    let p = aspis_core::field::P;
    let (mut lines, mut accepted, mut rejected, mut panicked) = (Vec::new(), 0, 0, 0);
    let mut case = 0;
    for &n in &counts {
        for kind in 0..26u32 {
            let req = request(&mut rng);
            let lane_id = lane_of(&world, &req);
            let mut tree = valid_tree(n, &mut rng);
            let active: Vec<usize> = (0..POOL_V1_PAIR_TREE_DEPTH).filter(|l| (n >> l) & 1 == 1).collect();
            let inactive: Vec<usize> = (0..POOL_V1_PAIR_TREE_DEPTH).filter(|l| (n >> l) & 1 == 0).collect();
            let mut bump = world.lane_bump(lane_id);
            let mut master = world.master_key();
            let mut post: Option<Box<dyn Fn(&mut Vec<u8>)>> = None;
            let mut account_change: Option<Box<dyn Fn(&mut Acct)>> = None;
            let what = match kind {
                0 => { let i = (rng.next() % 8) as usize; tree.root[i] = M31((tree.root[i].0 + 1) % p); "root limb +1" }
                1 => { tree.root = rng.digest(); "random root" }
                2 => { if let Some(&l) = active.get((rng.next() as usize) % active.len().max(1)) { let i = (rng.next() % 8) as usize; tree.frontier[l][i] = M31((tree.frontier[l][i].0 + 1) % p); } "active frontier limb +1" }
                3 => { if let Some(&l) = inactive.get((rng.next() as usize) % inactive.len().max(1)) { tree.frontier[l] = rng.digest(); } "inactive frontier slot random" }
                4 => { if let Some(&l) = inactive.get((rng.next() as usize) % inactive.len().max(1)) { tree.frontier[l] = E[l + 1]; } "inactive slot = next level's empty root" }
                5 => { tree.next_leaf_index = n.wrapping_add(1); "count +1" }
                6 => { tree.next_leaf_index = n.wrapping_sub(1); "count -1" }
                7 => { tree.next_leaf_index = CAP + 1; "count CAP+1" }
                8 => { tree.next_leaf_index = u64::MAX; "count u64::MAX" }
                9 => { tree.next_leaf_index = 1 << 63; "count 2^63" }
                10 => { tree.next_leaf_index = CAP; "count CAP (full) with this frontier and root" }
                11 => { tree.next_leaf_index = CAP - 1; tree.root = reference_root(CAP - 1, &tree.frontier); "count CAP-1, root recomputed for this frontier" }
                12 => { tree.next_leaf_index = n ^ (1 << (rng.next() % 20)); tree.root = if tree.next_leaf_index < CAP { reference_root(tree.next_leaf_index, &tree.frontier) } else { tree.root }; "one count bit flipped, root recomputed" }
                13 => { post = Some(Box::new(|img: &mut Vec<u8>| { let o = POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 16; img[o..o + 4].copy_from_slice(&aspis_core::field::P.to_le_bytes()); })); "root limb = P (non-canonical)" }
                14 => { let l = active.first().copied().unwrap_or(0); post = Some(Box::new(move |img: &mut Vec<u8>| { let o = POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 48 + 32 * l; img[o..o + 4].copy_from_slice(&u32::MAX.to_le_bytes()); })); "first active (or level 0) frontier limb = 2^32-1" }
                15 => { let l = inactive.last().copied().unwrap_or(19); post = Some(Box::new(move |img: &mut Vec<u8>| { let o = POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 48 + 32 * l + 28; img[o..o + 4].copy_from_slice(&aspis_core::field::P.to_le_bytes()); })); "last inactive (or level 19) frontier limb = P" }
                16 => { post = Some(Box::new(|img: &mut Vec<u8>| img[7] = 19)); "lane header depth 19" }
                17 => { post = Some(Box::new(|img: &mut Vec<u8>| img[POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES + 5] = 21)); "tree header depth 21" }
                18 => { post = Some(Box::new(|img: &mut Vec<u8>| img[5] ^= 1)); "lane id byte of another lane" }
                19 => { bump = bump.wrapping_sub(1); "stored bump - 1" }
                20 => { master = Pubkey::new_from_array([9u8; 32]); "stored master of another pool" }
                21 => { post = Some(Box::new(|img: &mut Vec<u8>| img[73] = 1)); "reserved byte 73 nonzero" }
                22 => { post = Some(Box::new(|img: &mut Vec<u8>| { img.pop(); })); "lane image one byte short" }
                23 => { post = Some(Box::new(|img: &mut Vec<u8>| img.push(0))); "lane image one byte long" }
                24 => { account_change = Some(Box::new(|a: &mut Acct| a.writable = false)); "lane account read-only" }
                _ => { account_change = Some(Box::new(|a: &mut Acct| a.owner = Pubkey::new_from_array([1u8; 32]))); "lane account owned by another program" }
            };
            let mut image = raw_lane_image(lane_id, &master, bump, &tree);
            if let Some(f) = &post {
                f(&mut image);
            }
            let label = format!("mutated case={case} n={n} kind={kind} ({what}) stored_count={} lane={lane_id}", tree.next_leaf_index);
            let mut input = world.input(label, &req, lane_id, image, tree.next_leaf_index, tree.root, &mut rng, case % 2 == 1);
            if let Some(f) = &account_change {
                f(&mut input.accounts[1]);
            }
            let (line, result) = run(&world, input);
            match result {
                Ok(()) => accepted += 1,
                Err(ref e) if e == "PANIC" => panicked += 1,
                Err(_) => rejected += 1,
            }
            lines.push(line);
            case += 1;
        }
    }
    std::println!("v2g mutated lanes: {case} inputs, {accepted} accepted, {rejected} rejected, {panicked} panicked");
    write_out("mutated", &lines);
}

/// The decoder (check A) and the removed check on one decoded value: for every lane image above whose decode the
/// handler accepts, the second validation with the same table on the same tree is Ok. Version independent; it runs
/// the shared crate's `validate_with_empty_roots`, the function the base's `from_parts` calls.
#[test]
fn v2g_decoded_lane_passes_the_removed_check() {
    let mut rng = Rng(0x00aa_bb00_ccdd_0011);
    let master = Pubkey::new_from_array([8u8; 32]);
    let (mut decoded_ok, mut decoded_err) = (0, 0);
    for case in 0..20_000u32 {
        let n = match case % 4 { 0 => rng.next() % (CAP + 1), 1 => CAP - 1 - (rng.next() % 4), 2 => rng.next() % 1024, _ => (1u64 << (rng.next() % 21)).min(CAP) };
        let mut tree = valid_tree(n, &mut rng);
        match rng.next() % 6 {
            0 => {}
            1 => { let l = (rng.next() % 20) as usize; tree.frontier[l] = rng.digest(); }
            2 => { tree.next_leaf_index ^= 1 << (rng.next() % 21); }
            3 => { let i = (rng.next() % 8) as usize; tree.root[i] = M31((tree.root[i].0 + 1) % aspis_core::field::P); }
            4 => { tree.next_leaf_index = rng.next(); }
            _ => { let l = (rng.next() % 20) as usize; tree.frontier[l] = E[l]; }
        }
        let image = raw_lane_image(3, &master, 254, &tree);
        match decode_pool_v1_pair_forest_lane_state_v1(&image, E) {
            Ok(lane) => {
                assert_eq!(lane.tree, tree);
                assert_eq!(lane.tree.validate_with_empty_roots(E), Ok(()), "case {case}");
                decoded_ok += 1;
            }
            Err(_) => decoded_err += 1,
        }
    }
    std::println!("v2g decoder vs removed check: {decoded_ok} decoded (second check Ok on each), {decoded_err} rejected by the decoder");
}
