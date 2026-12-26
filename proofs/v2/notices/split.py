"""Run the split interruption case with the same arguments as signed.py."""
from pathlib import Path

harness = Path(__file__).with_name("signed.py").read_text()
harness = harness[:harness.index('fault("drop")\ndo_shield')]
harness = harness.replace('        f.write(body[8:437])', '''        f.write(body[8:437])
    if open(__file__ + '.mode').read().strip() == 'lose':
        assert r.status in (200,202)
        return self.send(503, b'', 'application/octet-stream')''')
harness = harness.replace("restore=False", "restore=False, plan=False, stop=False").replace(
    "    if result.returncode:", """    if plan:
        assert bool(result.returncode) == stop, command
        return [json.loads(line) for line in result.stdout.splitlines()]
    if result.returncode:""")
harness += r'''
fault("normal")
for _ in range(2):
    do_shield(tab1,"1")
    do_private_send(tab1,"0.500",pq_addr=invoice["address"])
assert total(cli("scan")) == 1000
recipient = click("invoice")["invoice"]
keeper = next(p for p in (sol_run/"private").glob("keeper-*.json") if "journal" not in p.name)
options = ["--approve-split","--expect-fee","37","--keeper",f"{BIN_DIR / 'keeper_v2'}:{keeper}"]
requests = pathlib.Path(str(SERVER_PY)+".requests")
assert requests.stat().st_size == 2*429
fault("lose")
result = cli("transfer","--to",recipient["address"],"--amount","800",*options,plan=True,stop=True)
failure = result[-1]
assert failure["split_result"] == "stopped" and failure["stopped_at_part"] == 1
assert failure["settled_parts"] == [] and failure["outcome_unknown_parts"] == [1]
fault("normal")
parts = result[0]["split_plan"]["parts"]
assert len(parts) == 2 and sum(x["amount"] for x in parts) == 800
for _ in range(45):
    if total(cli("scan")) == 1000-37-parts[0]["amount"]:
        break
    time.sleep(1)
else:
    raise AssertionError("first payment absent from finalised scan")
assert requests.stat().st_size == 3*429
resumed = cli("resume-split",*options,plan=True)
assert [p["state"] for p in resumed[0]["split_plan"]["parts"]] == ["settled","planned"]
assert [p["split_part"] for p in resumed if "split_part" in p] == [2]
assert resumed[-1]["split_result"] == "complete" and cli("split-status")["split_plan"] is None
assert total(cli("scan")) == 126
raw = requests.read_bytes()[2*429:]
assert len(raw) == 858 and raw[:429] != raw[429:]
cu, = [p["verify_cu"] for p in resumed if "verify_cu" in p]
assert 0 < cu <= 1300000
evidence = dict(amounts=[p["amount"] for p in parts],fee=37,unknown=[1],before_resume=1,
                after_resume=2,resumed_part=2,second_cu=cu,final_units=126,
                expiry_slots=[int.from_bytes(raw[i+425:i+429],"little") for i in (0,429)])
OUT_JSON.write_text(json.dumps(evidence,indent=2)+chr(10))
print("PASS",flush=True)
'''
harness += "'''\n" + 'exec(compile(base[:start] + indent(scenario, "    ") + "\\nmain()\\n", "split-scenario", "exec"))'
exec(compile(harness, "split-driver", "exec"))
