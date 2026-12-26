"""Observe the signed PIN-7 withdrawal on a private simulator runtime."""
from pathlib import Path
from hashlib import sha256
import csv

p = Path(__file__).resolve().parent
host = Path("harness/stage/proofs/emission/r1-cost-probe")
source = host / "src/bin/v2_pin6_chain_fixtures.rs"
assert sha256(source.read_bytes()).hexdigest() == "5c54397636df07b61184b638720a67497c946f352cfd52e34b7d02abfc631ef8"
s = source.read_text()
i = s.index("        let path = std::env::var_os")
s = s[:i] + "        solana_keypair::Keypair::new_from_array([91; 32])\n" + s[s.index("    })", i):]
assert "read_keypair_file" not in s and ".with_sigverify(true)" in s
pins = {r["artifact"]: r["sha256"] for r in csv.DictReader((p / "pin21-elf.tsv").open(), delimiter="\t")}
for fill, name in [("a5", "aspis_pool.so"), ("5a", "aspis_r1_cost_probe_program.so")]:
    assert sha256((Path("elf") / name).read_bytes()).hexdigest() == pins[name]
    old = f"executable_hash: [0x{fill}; 32]"
    assert s.count(old) == 1
    s = s.replace(old, f"executable_hash: {list(bytes.fromhex(pins[name]))}")
# The earlier codec fixture has zero in the four expiry bytes.
assert s.count("expiry_slot: u32::MAX") == 2 and s.count("s.warp_to_slot(150)") == 1
s = s.replace("expiry_slot: u32::MAX", "expiry_slot: 0").replace("s.warp_to_slot(150)", "s.warp_to_slot(0)")
start = "    let (tx2_cu, tx2_bytes, ret_2) ="
end = "    ensure!(tx2_cu <= STRICT_LIMIT as u64);"
assert s.count(start) == s.count(end) == 1
s = s.replace(start, '    std::fs::create_dir("observing")?;\n' + start)
s = s.replace(end, '    std::fs::rename("observing", "observed")?;\n' + end)
source.with_name("pin7_observe.rs").write_text(s)
script = (p.parent / "compose5/observe.py").read_text()
exec(script[script.index('manifest = host / "Cargo.toml"'):])
