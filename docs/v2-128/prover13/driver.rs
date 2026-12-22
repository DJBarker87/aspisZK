use aspis_core::field::M31;
use aspis_r1_cost_probe::{f5w24_prover::prove_f5w24_fixture_with_ranks, transport::Variant};
use aspis_statement::pool_v1::{f5w24_trace::Trace24, f5w24_types::*};

fn main() {
    let payment = PaymentPublic24::decode(include_bytes!("../src/p13/payment")).unwrap();
    let mut live = include_bytes!("../src/p13/live").chunks_exact(4);
    let mut digest = || {
        std::array::from_fn(|_| M31(u32::from_le_bytes(live.next().unwrap().try_into().unwrap())))
    };
    let stmt = PairForestTerminalStatement24 {
        payment,
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: payment.pool(),
                deployment_domain: payment.deployment_domain(),
                sequence: 1,
                next_pair_index: 1,
                current_root: digest(),
                frontier: std::array::from_fn(|_| digest()),
            },
            candidate_afterstate: PairVerifiedAfterstate24::decode(include_bytes!(
                "../src/p13/afterstate"
            ))
            .unwrap(),
            output_lane: 3,
            checkpoint_sequence: 1,
        },
    };
    stmt.validate().unwrap();
    assert_eq!(
        stmt.encode_public_bytes().unwrap().as_slice(),
        include_bytes!("../src/p13/statement")
    );
    let mut rows = include_bytes!("../src/p13/rows").chunks_exact(4);
    let mut trace = Trace24::zero();
    for x in trace.state.iter_mut().chain(trace.aux.iter_mut()).flatten() {
        *x = M31(u32::from_le_bytes(rows.next().unwrap().try_into().unwrap()));
    }
    assert!(rows.next().is_none());
    let (bytes, ranks, attempt) =
        prove_f5w24_fixture_with_ranks(&stmt, &trace, Variant::S2, &[1; 32]).unwrap();
    assert_eq!(attempt, 0);
    assert_eq!(bytes.as_slice(), include_bytes!("../src/p13/proof"));
    println!(
        "{} bytes match at attempt {}, ranks {:?}",
        bytes.len(),
        attempt,
        ranks
    );
}
