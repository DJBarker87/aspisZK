"""Add an isolated benchmark entry to the R13 WASM library."""

BENCH = """
#[cfg(target_arch="wasm32")]
#[wasm_bindgen::prelude::wasm_bindgen]
pub fn bench_split(data: &[u8]) -> Vec<u8> {
    use aspis_core::field::M31;
    use aspis_statement::pool_v1::{f5w24_types::*, f5w24_trace::Trace24};
    use aspis_r1_cost_probe::{f5w24_prover::prove_f5w24_with_nonce_store, transport::Variant};
    let (b, raw) = data.split_at(2037);
    assert_eq!(raw.len(), 27*1024*4);
    let payment = PaymentPublic24::decode(&b[8..324]).unwrap();
    let live = IncrementalMerkleTree24::decode(&b[341..1189]).unwrap();
    let stmt = PairForestTerminalStatement24 {
        payment,
        transition: PairLatePublicStatement24 {
            output_lane: b[324],
            checkpoint_sequence: u64::from_le_bytes(b[325..333].try_into().unwrap()),
            live_snapshot: PairLiveSnapshot24 {
                pool: payment.pool(), deployment_domain: payment.deployment_domain(),
                sequence: u64::from_le_bytes(b[333..341].try_into().unwrap()),
                next_pair_index: live.next_leaf_index, current_root: live.root, frontier: live.frontier,
            },
            candidate_afterstate: PairVerifiedAfterstate24::decode(&b[1189..]).unwrap(),
        },
    };
    assert_eq!(stmt.encode_public_bytes().unwrap(), b);
    let mut trace = Trace24::zero();
    let mut words = raw.chunks_exact(4);
    for col in trace.state.iter_mut().chain(trace.aux.iter_mut()) {
        for x in col { *x = M31(u32::from_le_bytes(words.next().unwrap().try_into().unwrap())); }
    }
    thread_local! {
        static USED: std::cell::RefCell<std::collections::BTreeSet<([u8;32],[u8;32])>>
            = Default::default();
    }
    let (mut proof, _, attempt) = prove_f5w24_with_nonce_store(&stmt, &trace, Variant::S2,
        |a,b| USED.with(|set| set.borrow_mut().insert((*a,*b))), None).unwrap();
    assert_eq!(proof.len(),65372);
    proof.push(attempt);
    proof
}
"""


def install(root):
    # The ordinary single-secret preparation API has no split account secret.
    # Keep it unavailable in this benchmarking build.
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    s = p.read_text()
    begin = s.index("    let mut anchor_roots =", s.index("pub fn prepare_24("))
    end = s.index("\n}", begin)
    p.write_text(s[:begin]+"    Err(())"+s[end:])
    lib = root / "v2-browser-wallet/src/lib.rs"
    lib.write_text(lib.read_text()+BENCH)
