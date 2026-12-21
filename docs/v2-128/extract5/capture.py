"""Instrument only a disposable copy of the PIN-5 LiteSVM chain harness."""
from hashlib import sha256
from pathlib import Path
import sys

root = Path(sys.argv[1])
prover = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
chain = root / "stage/proofs/emission/r1-cost-probe/src/bin/v2_pin5_chain_fixtures.rs"
for file, digest in [
    (prover, "12d59c2dbbad3487f6d4998a621b895b71949c7ace9acf8921af61c355ac19c6"),
    (chain, "341a3cb4cc764e55d661feab580f9de8ed482ba67a5f009f74a928721149ea1d"),
    (root / "crates/aspis-statement/src/pool_v1/f5w24_trace.rs",
     "3c720aa222c6dbdb6a992c24ba80852d82451e540c8d2674d64687abd3d944f8"),
]:
    if sha256(file.read_bytes()).hexdigest() != digest:
        raise ValueError(file)

# The successful attempt passes both rank guards. Capture the actual S2
# coefficient arrays given to commit_c1_f5, including the hiding noise.
marker = "    let _base_trace_ranks = trace_guard_w24(&w, &queries, 3)?;"
s = prover.read_text()
assert s.count(marker) == 1
prover.write_text(s.replace(marker, marker + """
    let mut capture = c1_root.to_vec();
    for col in base_coeffs.iter() {
        for x in col { capture.extend_from_slice(&x.0.to_le_bytes()); }
    }
    std::fs::write(std::env::var_os("EXTRACT5_FILE").unwrap(), capture).unwrap();
"""))

# Record the independent inputs at the call site. No simulator signer data.
s = chain.read_text()
for i, kind in [(1, "transfer"), (2, "withdrawal")]:
    marker = f"    let (proof_{i}, joint_ranks_{i}, attempt_{i}) ="
    assert s.count(marker) == 1
    rec = "rec_w_1.owner_key" if i == 1 else "[M31::ZERO; 10]"
    salt = "rec_salt_1" if i == 1 else "[M31::ZERO; 10]"
    value = "rec_w_1.value" if i == 1 else "pub_w.amount"
    s = s.replace(marker, f"""
    std::env::set_var("EXTRACT5_FILE", out_dir.join("{kind}.s2"));
    {{
        let a = &input_w_{i};
        let words = |d: &[M31; 10]| d.map(|x| x.0);
        let pair = &a.pair_leaf;
        let honest = json!({{
            "sk": words(&a.nullifier_key), "salt": words(&a.salt),
            "values": [a.value, {value}, chg_w_{i}.value],
            "recipientOwner": words(&{rec}), "recipientSalt": words(&{salt}),
            "changeOwner": words(&chg_w_{i}.owner_key), "changeSalt": words(&chg_salt_{i}),
            "first": words(&pair.first_commitment), "second": words(&pair.second_commitment),
            "occupied": pair.second_occupied.0, "selected": a.selected_second,
            "index": a.membership_index, "lane": a.input_lane,
            "siblings": a.membership_siblings.iter().chain(a.super_root_siblings.iter())
                .map(words).collect::<Vec<_>>()
        }});
        fs::write(out_dir.join("{kind}.inputs"), serde_json::to_vec(&honest)?)?;
    }}
""" + marker)
chain.write_text(s)
