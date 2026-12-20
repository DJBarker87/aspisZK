"""Build the two fee-37 statements exactly as in v2_record_fixture, including RNG consumption."""
from pathlib import Path
import sys

s = Path('v2_record_fixture.rs').read_text().replace('::prove_f5w24_with_ranks;', '::prove_f5w24_fixture_with_ranks;')
s = s[:s.index('    let (proof, joint_ranks, attempt) =')]
# Only the arithmetic and weight tests advance the fixture RNG.
for name in ('check_ood_and_queries_edge_paths', 'check_merkle_structure_pair_and_dup_folded'):
    s = s.replace(f'    {name}();\n', '')
    i = s.index(f'fn {name}(')
    s = s[:i] + s[s.index('\n}', i) + 2:]
s += r'''
    assert!(kind == "transfer" || kind == "withdrawal");
    assert_eq!(aspis_r1_cost_probe::speed_kernels::num_threads(), 1);
    let byte: u8 = std::env::args().nth(2).unwrap().parse().unwrap();
    let seed = [byte; 32];
    let now = std::time::Instant::now();
    let (proof, ranks, attempt) = prove_f5w24_fixture_with_ranks(
        &stmt, &trace, Variant::S2, HOST_HASH, &seed).unwrap();
    let ns = now.elapsed().as_nanos();
    assert_eq!(proof.len(), PROOF_BYTES);
    f5w24_one_tx::verify_unobserved(&stmt, &proof, hash).unwrap();
    let (checked, base) = check_proof_guard_f5(&stmt, &proof, hash).unwrap();
    assert_eq!(ranks, checked);
    assert_eq!(base, [119; 27]);
    std::fs::write(std::env::args().nth(3).unwrap(), &proof).unwrap();
    println!("{ns}\t{attempt}\t{ranks:?}\t{}", sha_hex(&proof));
}
'''
if sys.argv[1] == 'translated':
    s = s.replace('Variant::S2, HOST_HASH, &seed', 'Variant::S2, &seed')
else:
    assert sys.argv[1] == 'original'
Path('crates/aspis-r1-cost-probe/examples/extract_fixture.rs').write_text(s)
