"""Construct the client extraction candidate in a disposable folded checkout."""
from hashlib import sha256
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
if root == here.parents[2]:
    sys.exit("supply a separate source directory")
for manifest in ("pin10/folded-client", "pin5/pin5-prover-sources"):
    for line in (here.parent / (manifest + ".sha256")).read_text().splitlines():
        digest, file = line.split()
        if sha256((root / file).read_bytes()).hexdigest() != digest:
            sys.exit(f"wrong input: {file}")

def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError(old)
    return text.replace(old, new)

def splice(text, first, after, new):
    i = text.index(first)
    j = text.index(after, i)
    return text[:i] + new + text[j:]

trace = root / "crates/aspis-statement/src/pool_v1/f5w24_trace.rs"
t = replace(trace.read_text(), "fn write_sentinels_24(", "pub fn write_sentinels_24(")

probe = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
p = probe.read_text()
# The array initialisers capture a mutable cursor across nested closures.
for tag, groups in (("c1", 8), ("c2", 3), ("q1", 3)):
    marker = "fn deserialize_" + tag + "_packed("
    i = p.index(marker)
    j = p.index("    let mut pos", i)
    k = p.index("\n}", j)
    zero = "crate::speed_kernels::M31x4::zero()"
    if tag == "q1":
        init = f"[[{zero}; 256]; 3]"
        index = "[g][j]"
        loops = "for g in 0..3 { for j in 0..256 {"
        close = "} }"
    else:
        init = f"Box::new([[[{zero}; 256]; 4]; {groups}])"
        index = "[g][s][j]"
        loops = f"for g in 0..{groups} {{ for s in 0..4 {{ for j in 0..256 {{"
        close = "} } }"
    p = p[:j] + f"""    let mut pos = 0usize;
    let mut packed = {init};
    {loops}
        packed{index} = read_m31x4_le(&bytes[pos..pos + 16]);
        pos += 16;
    {close}
    Ok(packed)""" + p[k:]
p = replace(p, """for (i, chunk) in bytes.chunks_exact(32).enumerate() {
        out[i].copy_from_slice(chunk);""", """for i in 0..TOP_LEAVES {
        out[i].copy_from_slice(&bytes[32*i..32*i+32]);""")

# Move the three calls that cross the thread-local / function pointer boundary
# into ordinary Rust functions. The original callback objects remain live.
p = replace(p, "    pub(super) fn run(", """    pub(super) struct Callbacks(pub Reserve, pub Option<Sweep>);
    struct Selected(Sweep);
    fn invoke(selected: &Selected, phase: u8, job: &[u8], salt: &[u8]) -> Result<Vec<u8>, Error> {
        (selected.0)(phase, job, salt)
    }
    pub(super) fn run(""")
p = replace(p, "        ACTIVE.with(|slot| {\n            let mut active = slot.try_borrow_mut()",
"""        run_callbacks(public, trace, variant, master, Callbacks(reserve, sweep))
    }

    fn install(digest: [u8; 32], callbacks: Callbacks) -> Result<Reset, Error> {
        let Callbacks(reserve, sweep) = callbacks;
        ACTIVE.with(|slot| {
            let mut active = slot.try_borrow_mut()""")
digest = """        let bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
        let digest = Host.digest(&[&bytes]);
"""
p = replace(p, digest + "        run_callbacks", "        run_callbacks")
p = replace(p, """        let _reset = Reset;
        prove_f5w24_with_master_seed(public, trace, variant, master)""",
"""        Ok(Reset)
    }
    fn release(reset: Reset) { drop(reset); }
    pub(super) fn run_callbacks(
        public: &PairForestTerminalStatement24, trace: &Trace24, variant: Variant,
        master: &[u8; 32], callbacks: Callbacks,
    ) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
""" + digest + """        let reset = install(digest, callbacks)?;
        let result = prove_f5w24_with_master_seed(public, trace, variant, master);
        release(reset);
        result""")
p = replace(p, "        let sweep = ACTIVE.with(|slot| {", """        let sweep = reserve_seed(seed)?;
        match sweep {
            None => super::prove_f5w24_attempt(public, trace, large, small, hash, seed),
            Some(commit) => {
                let (c1, job, salt) = ProverSessionC1::start_attempt(public.clone(), trace, seed)?;
                let (c2, job, salt) = c1.finish_c1(&invoke(&commit, 1, &job, &salt)?)?;
                let (fold, job, salt) = c2.finish_c2(&invoke(&commit, 2, &job, &salt)?)?;
                fold.finish_folded(&invoke(&commit, 3, &job, &salt)?)
            }
        }
    }

    fn reserve_seed(seed: &[u8; 32]) -> Result<Option<Selected>, Error> {
        ACTIVE.with(|slot| {""")
p = splice(p, "            Ok(req.sweep)", "\nfn prove_f5w24_with_master_seed(", """            Ok(req.sweep.map(Selected))
        })
    }
""")
p = replace(p, "            ACTIVE.with(|slot| slot.take());",
            "            clear();")
p = replace(p, "    struct Reset;", """    fn clear() { ACTIVE.with(|slot| slot.take()); }
    struct Reset;""")
# Keep the entropy read before boxing. Only the adapter constructing Callbacks
# needs to mention the higher-ranked function pointer.
p = replace(p, """    let mut master = [0; 32];
    getrandom::fill(&mut master).map_err(|_| Error::Entropy)?;
    wallet_driver::run(public, trace, variant, &master, Box::new(reserve), sweep)""",
"""    client_nonce::prove_f5w24_with_nonce_store(public, trace, variant, client_nonce::Pending(reserve, sweep))
}

mod client_nonce {
    use super::*;
    pub(super) struct Pending<R>(pub R, pub Option<wallet_driver::Sweep>);
    pub(super) trait Pack {
        fn pack(self) -> wallet_driver::Callbacks;
    }
    impl<R: FnMut(&[u8; 32], &[u8; 32]) -> bool + 'static> Pack for Pending<R> {
        fn pack(self) -> wallet_driver::Callbacks { wallet_driver::Callbacks(Box::new(self.0), self.1) }
    }
    pub(super) fn prove_f5w24_with_nonce_store<C: Pack>(
        public: &PairForestTerminalStatement24, trace: &Trace24, variant: Variant, pending: C,
    ) -> Result<(Vec<u8>, [usize; 4], u8), Error> {
        let mut master = [0; 32];
        getrandom::fill(&mut master).map_err(|_| Error::Entropy)?;
        wallet_driver::run_callbacks(public, trace, variant, &master, pending.pack())
    }""")
# Spell out the Option conversion as in the sequential commitments.
p = p.replace("""PrunedArityTree::from_top_leaves(hash, top_leaves, true)
            .ok_or(Error::Allocation)?""", """match PrunedArityTree::from_top_leaves(hash, top_leaves, true) {
            Some(tree) => tree,
            None => return Err(Error::Allocation),
        }""")
# Retain the first error, without returning inside a loop.
p = splice(p, "        let mut row = 5;\n        while row < 16 {\n            self.wide", "        let mask_sum = cube_sum_f(&self.", """        let mut row = 5;
        let mut status = Ok(());
        while row < 16 {
            match absorb_sample(hash, row, &[], &mut self.state, &mut self.sem_bytes) {
                Ok(v) => self.wide[(row - 5) as usize] = v,
                Err(e) => { status = Err(e); break; }
            }
            row += 1;
        }
        status?;
""")
# Only borrow the three channels and the buffer during the nested loop.
i = p.index("            for k in 0..SUBTREE_LEAVES {", p.index("pub fn folded_subtrees_range_24"))
j = p.index("            crate::speed_kernels::hash_folded_active_g_batch(", i)
body = p[i:j].replace("ws.ch", "ch").replace("ws.folded_leaf_bufs", "buf")
p = p[:i] + "            pack_folded(&ws.ch, &mut ws.folded_leaf_bufs);\n" + p[j:]
p += """
fn pack_folded(ch: &[Vec<crate::speed_kernels::M31x4>; 4], buf: &mut Vec<u8>) {
""" + body + "}\n"
# Explicitly expand small fixed-size expressions from the source.
def array(items):
    return "[" + ", ".join(items) + "]"

poseidon = root / "crates/aspis-statement/src/poseidon24.rs"
s = splice(poseidon.read_text(), "        let mut grp = 0;", "        col += 1;",
           "".join(f"        st[{4*i} + col] = M31::reduce_u62(st[{4*i} + col].0 as u64 + sum);\n" for i in range(6)))
s = s.replace("core::array::from_fn(|i| st[i])", array(f"st[{i}]" for i in range(10)))
s = replace(s, "1u64 << 20)", "1u64 << 20u32)")
poseidon.write_text(s)
t = t.replace("core::array::from_fn(|i| out[i])", array(f"out[{i}]" for i in range(10)))
for n in [24, 3]:
    t = t.replace("core::array::from_fn(|_| vec![M31::ZERO; TRACE_ROWS_24])",
                  array(["vec![M31::ZERO; TRACE_ROWS_24]"] * n), 1)
t = t.replace("for (idx, raw) in values.into_iter().enumerate() {",
              "for idx in 0..3 { let raw = values[idx];")
trace.write_text(t)
p += """
pub fn client_sentinel(trace: &mut Trace24, a: M31, b: M31) {
    aspis_statement::pool_v1::f5w24_trace::write_sentinels_24(trace,a,b)
}
"""

wallet = root / "v2-browser-wallet/src/local_payment_v2.rs"
w = wallet.read_text()
witness = w[w.index("    let (_, mem_sibs)"):w.index("    let fee = parse_u32_value")]
witness = witness.replace("master.to_bytes()", "master").replace("d.domain", "domain")
client = replace((here / "wallet.rs").read_text(), "    // WITNESS\n", witness)
# Keep the exact pinned calls to the trace builders as roots.
client += """
pub fn transfer(
    public: &PrivateTransferPublic24, input: &PairInputNoteWitness24,
    recipient: &OutputNoteWitness24, change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24, output_lane: u8, checkpoint_sequence: u64,
) -> Result<(aspis_statement::pool_v1::f5w24_trace::Trace24, PairForestTerminalStatement24), ()> {
    aspis_statement::pool_v1::f5w24_trace::build_transfer_trace_24(
        public, input, recipient, change, snapshot, output_lane, checkpoint_sequence)
}
pub fn withdrawal(
    public: &WithdrawalPublic24, input: &PairInputNoteWitness24,
    change: &OutputNoteWitness24, snapshot: PairLiveSnapshot24,
    output_lane: u8, checkpoint_sequence: u64,
) -> Result<(aspis_statement::pool_v1::f5w24_trace::Trace24, PairForestTerminalStatement24), ()> {
    aspis_statement::pool_v1::f5w24_trace::build_withdrawal_trace_24(
        public, input, change, snapshot, output_lane, checkpoint_sequence)
}
"""
probe.write_text(p + "\npub mod client_wallet {\n" + client + "}\n")
# Replace each moved section at the call site. Keep JSON, string diagnostics,
# instruction decoding, RPC and encryption in the wallet.
w = replace(w, "pub fn dg24(", """use aspis_r1_cost_probe::f5w24_prover::client_wallet as pure;
pub fn dg24(""")
w = replace(w, 'decode_digest24_canonical(&bytes).map_err(|_| "non-canonical digest24".into())',
            'pure::dg24(&bytes).map_err(|_| "non-canonical digest24".into())')
w = replace(w, "        if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {",
            "        let event = if data.starts_with(&POOL_V24_DEPOSIT_MAGIC) {")
w = splice(w, "            let lane = usize::from(dep.lane_id);", "        } else if data.len()",
           "            pure::Event::Deposit(dep.lane_id, dep.expected_leaf_index, dep.owner_key, dep.amount)\n")
w = splice(w, "            let leaf = match req.payment", "    Ok(leaves)", """            pure::Event::Spend(req)
        } else {
            return Err("unexpected Pool instruction in forest24".into());
        };
        use pure::ReplayError::*;
        pure::forest24(&mut leaves, asset_id, event).map_err(|err| match err {
            Position(header, leaf_index) => format!(
                "AS2D expected_leaf_index mismatch: header={header} replay={leaf_index}"),
            Salt => "derive deposit salt: InvalidDepositPosition".to_string(),
            Single => "single leaf".to_string(),
            Transfer => "transfer leaf".to_string(),
            Withdrawal => "withdrawal leaf".to_string(),
            Lane => "out lane".to_string(),
            Output => "ASQ2 output_lane mismatch".to_string(),
        })?;
    }
""")
w = splice(w, "/// Compute width-24 lane Merkle", "pub fn withdrawal_amount_24",
           "pub use pure::{root_and_path_24, super_root_siblings_24};\n\n")
w = splice(w, "    let (input_lane, leaf_idx, selected_second)", '        .ok_or("input commitment',
           "    let (input_lane, leaf_idx, selected_second) = pure::find_input(&anchor_leaves, in_cm)\n")
w = splice(w, "    let (live_expected_root, _)", '        return Err("live output lane',
           "    if !pure::live_matches(&live_lane.tree, &live_leaves[ol_idx]) {\n")
w = splice(w, "    let anchor_roots: [Digest24;", "    let fee = parse_u32_value", """    let (input_w, snapshot) = pure::prepare_24(
        &anchor_leaves, &ckpt, ckpt_seq, input_lane, leaf_idx, selected_second,
        nk, in_val, salt, master.to_bytes(), d.domain, &live_lane,
    ).map_err(|_| "checkpoint global_root mismatch")?;

""")
for kind in ("transfer", "withdrawal"):
    w = replace(w, f"let (trace, stmt) = build_{kind}_trace_24(",
                f"let (trace, stmt) = pure::{kind}(")
w = replace(w, "if owner_key_from_nullifier_key_24(&nk) != owner", "if !pure::owner_matches(&nk, owner)")
w = splice(w, "    let in_cm = compute_note_commitment_24", '        .ok_or("input commitment',
           "    let (input_lane, leaf_idx, selected_second) = pure::locate(&anchor_leaves, &owner, in_val, d.asset_id, &salt)\n")
w = splice(w, "    let nullifier = derive_note_nullifier_24(&nk, &salt);", "    let (lane_pks,",
           '    let (nullifier, output_lane) = pure::output(&nk, &salt).map_err(|_| "output lane")?;\n')
w = replace(w, "let (derived_change_salt, derived_recipient_salt) = derive_output_salts_24(&nk, &salt);",
            "let (derived_change_salt, derived_recipient_salt) = pure::salts(&nk, &salt);")
for first, second in [("change_w.value", "amount"), ("rec_w.value", "change_w.value")]:
    w = replace(w, f"u64::from({first}) + u64::from({second}) + u64::from(fee) != u64::from(in_val)",
                f"!pure::conserves({first}, {second}, fee, in_val)")
wallet.write_text(w)
