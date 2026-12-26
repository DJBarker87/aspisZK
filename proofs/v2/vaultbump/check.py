"""Compare candidate receipts with the PIN-6 test inventory and proof digests."""
import csv
import json
from pathlib import Path
import sys
from candidate import PINS

if not __debug__:
    raise SystemExit("enable assertions")
here = Path(__file__).resolve().parent
v2 = here.parent
out = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "receipts"
baseline = v2 / "v2-pin6-evidence"
budget = v2 / "cubudget/evidence"
pool = "6e7e3627667acc831ab71718c669706d6221e4ab213eb3981ab302bc28ac2c1a"
verifier = "2c304c5deb4824ae083f724b0e9a217eb351b748664312ea2b3d79ca2a1b1660"
limit = 1_299_999


def read(folder, name):
    return json.loads((folder / (name + ".json")).read_text())


def result(name):
    data = read(out, name)
    assert data["pool_elf_sha256"] == pool
    if name != "negative":
        assert data["verifier_elf_sha256"] == verifier
    return data


def ordered(rows, field):
    by_name = {t[field]: t for t in rows}
    assert len(by_name) == len(rows)
    return by_name


pin = {path.removeprefix("./"): digest for digest, path in
       (line.split() for line in (v2 / "pin18/pin18-sources.sha256").read_text().splitlines())}
assert all(pin[f] == value for f, value in PINS.items())
for tag, old, field, kind, reject, count in [
    ("negative", "N_neg", "name", "kind", "negative", 176),
    ("record", "gates6/record_negative", "test", "expect", "reject", 87),
]:
    rows = result(tag)["tests"]
    expected = read(baseline, old)["tests"]
    assert [(r[field], r[kind]) for r in rows] == [(r[field], r[kind]) for r in expected]
    assert sum(r[kind] == reject for r in rows) == count
    assert all(r["passed"] and (r["state_unchanged"] if r[kind] == reject else r["cu"] <= limit)
               for r in rows)
    print(tag, len(rows), "cases including", count, "rejections")

for tag, old, key in [("probes", "N_worst", "worst_lifecycle_cu"), ("search", "N_worst_cu", "cases")]:
    data = result(tag)
    cases = ordered(data[key], "case")
    expected = ordered(read(baseline, old)[key], "case")
    assert cases.keys() == expected.keys()
    for name, c in cases.items():
        assert c["cu"] <= limit
        if tag == "search":
            assert data["max_trials_per_case"] == 1_500_000 and c["strict_pass"] and c["strict_limit"] == limit
            assert c["stats"]["proof_sha256"] == expected[name]["stats"]["proof_sha256"]

faults = {"init_vault_authority", "deposit_curve", "deposit_other_pda"}
for prefix in ("fee_37", "withdrawal_0", "withdrawal_37"):
    faults.update(prefix + "_" + k for k in
                  ("master_curve", "master_other_pda", "hint", "key", "writable", "owner", "data", "token_owner"))
faults.update("withdrawal_37_" + k for k in ("version", "binding", "reserved", "registry_bump", "entry_bump"))
for bump in (254, 241):
    old = read(baseline, "N_matrix") if bump == 254 else read(budget, "lifecycle")
    previous = ordered(old["cases"], "case")
    for reg in (1, 2):
        data = result(f"matrix-{bump}-{reg}")
        assert data["registry"] == str(reg) and data["spl_bump"] == str(bump)
        assert data["signed_cu_limit"] == limit and not data["preseeded_pool_state"]
        assert len(data["faults"]) == len(faults)
        assert {r.split()[1] for r in data["faults"] if r.startswith("REJECT ") and r.endswith(" unchanged")} == faults
        rows = ordered(data["cases"], "case")
        assert rows.keys() == previous.keys() and len(rows) == 8
        for name, c in rows.items():
            assert c["transaction_cu"] <= limit == c["signed_cu_limit"] and c["replay_unchanged"]
            assert c["proof_sha256"] == previous[name]["proof_sha256"]
            assert c["return_data_sha256"] == previous[name]["return_data_sha256"]
            e = c["expiry"]
            assert e["expired_rejected_payment_expired"] and e["state_unchanged"]
            assert e["tampered_expiry_rejected_by_verifier"] and e["boundary_slot_equals_expiry_ok"]
    for size in (400, 2700):
        data = result(f"rollover-{bump}-{size}")
        assert data["carrier_bytes"] == size and data["bump"] == bump
        assert data["max_trials_per_case"] == 1_500_000
        samples = ordered(data["pairs"], "case")
        assert len(samples) == {(254, 400): 16, (241, 400): 15, (254, 2700): 15, (241, 2700): 19}[bump, size]
        for name, row in samples.items():
            assert row["cu_v1"] <= limit and row["cu_v2"] <= limit
            if name != "fixture":
                assert row["used_sibs"] == [347, 347, 307] and row["total_parents"] == 1061
        if size == 400:
            old_rows = read(budget, "mint" if bump == 241 else "rollover")["cases"]
            for old_row in old_rows:
                name = old_row["case"].replace("mint_", "rollover_").replace("rollover_fixture", "fixture")
                for field in ("proof_sha256", "queries", "used_sibs", "total_parents", "total_odd_sibs"):
                    assert samples[name][field] == old_row["stats"][field]
                assert old_row["cu"] - samples[name]["cu_v2"] == 3000 * (255 - bump) - 62
        print(bump, size, len(samples) - 1, "maximum-capacity proofs, peak CU",
              max(max(c["cu_v1"], c["cu_v2"]) for c in samples.values()))
with (out / "times.tsv").open() as f:
    times = ordered(list(csv.DictReader(f, delimiter="\t")), "job")
    assert all(r["exit"] == r["swaps"] == "0" and float(r["wall_s"]) > 0 for r in times.values())
    assert {p.stem for p in out.glob("*.json")} | {
        "standard", "lifecycle", "sweep", "pool", "verifier", "keeper", "wallet", "cli", "authority", "codec", "registry", "init"
    } == times.keys()
