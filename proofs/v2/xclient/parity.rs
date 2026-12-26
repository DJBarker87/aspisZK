// Exercise every range entry on two contiguous pieces, including inactive leaves.
use aspis_r1_cost_probe::{f5w24_prover::*, verifier::Error};

fn sweep(phase: u8, job: &[u8], salt: &[u8]) -> Result<Vec<u8>, Error> {
    let seed = salt.try_into().unwrap();
    let mut ws = WorkerScratch24::new()?;
    let n = if phase == 3 { TOP_LEAVES_COUNT_24 } else { NUM_BLOCKS_24 };
    let mut roots = Vec::new();
    for (start, end) in [(0, n / 3), (n / 3, n)] {
        roots.extend(match phase {
            1 => c1_subtrees_range_24(&mut ws, job, seed, start, end)?,
            2 => c2_subtrees_range_24(&mut ws, job, seed, start, end)?,
            3 => folded_subtrees_range_24(&mut ws, job, seed, start, end)?,
            _ => panic!("unknown phase"),
        });
    }
    assert_eq!(roots.len(), TOP_LEAVES_BYTES_24);
    Ok(roots)
}

fn main() {
    use std::io::Write;
    let proof = v2_browser_wallet::parity(Some(sweep));
    std::io::stdout().write_all(&proof).unwrap();
}
