"""Instrument the native host example after applying v2_private_rank.py."""
from pathlib import Path

ex = Path('crates/aspis-r1-cost-probe/examples')
src = (ex / 'speed_bench.rs').read_text()
src = src.replace('[{},{},{}]', '[{},{},{},{}]').replace('ranks[2],','ranks[2], ranks[3],')
src = src.replace('    let t0 = Instant::now();', '''    use aspis_core::field::decic::Decic as G;
    use aspis_r1_cost_probe::f5w24_rank::hiding_rank_f5;
    let a = G::ONE;
    let b = G { lo: a.hi, hi: a.lo };
    assert!(hiding_rank_f5([319,320,510,510], a, b));
    assert!(!hiding_rank_f5([319,320,510,510], a, a));
    assert!(!hiding_rank_f5([318,320,510,510], a, b));
    assert!(!hiding_rank_f5([319,320,509,510], a, b));
    let t0 = Instant::now();''')
(ex / 'p11.rs').write_text(src)
