"""Instrument a private copy of the signed PIN-5 chain harness."""
from pathlib import Path
import sys

source = Path(__file__).resolve().parents[1] / 'pin5/v2_pin5_chain_fixtures.rs'
text = source.read_text()
anchor = '    Ok((res.compute_units_consumed, tx_bytes, res.return_data.data))'
assert text.count(anchor) == 1
text = text.replace(anchor, '''    if let Some(ix) = ixs.iter().find(|ix| ix.data.starts_with(b"ASQ2")) {
        let calls = res.logs.iter().filter(|s| **s == format!("Program {} invoke [2]", VERIFIER)).count();
        let successes = res.logs.iter().filter(|s| **s == format!("Program {} success", VERIFIER)).count();
        ensure!(calls == 1 && successes == 1, "expected a single successful verifier CPI {calls}/{successes}");
        println!("ASQ2 calls={calls} successes={successes} bytes={} cu={}", ix.data.len(), res.compute_units_consumed);
    }
''' + anchor)
anchor = '    ensure!(tx2_cu <= STRICT_LIMIT as u64);'
assert text.count(anchor) == 1
text = text.replace(anchor, anchor + '''
    std::fs::write(out_dir.join("withdrawal.ix"), &pool_ix_2.data)?;
    println!("withdrawal vault={v_b2}->{} recipient={d_b2}->{} fee={p_b2}->{}",
        token_balance(&s, vault_key), token_balance(&s, DEST), token_balance(&s, PAYOUT));''')
# Record the actual SPL account images on both sides of the one-query suffix.
for phase, anchor in [('before', '    let (tx2_cu, tx2_bytes, ret_2) ='),
                      ('after', '    // Replay rejection check for Step 3.')]:
    assert text.count(anchor) == 1
    text = text.replace(anchor, '''    for (name, key) in [("vault",vault_key),("dest",DEST),("payout",PAYOUT),
                         ("page",out_page_2_pk),("buf",PROOF_KEY)] {
        let data = s.get_account(&addr(key)).unwrap().data;
        std::fs::write(out_dir.join(format!("PHASE-{name}.bin")), data)?;
    }
'''.replace('PHASE', phase) + anchor)
Path(sys.argv[1]).write_text(text)
