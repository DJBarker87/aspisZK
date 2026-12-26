"""Validate the captured transaction and store the distinct public account images."""
from hashlib import sha256
import json
from pathlib import Path

base = Path(__file__).resolve().parent.parent
root = Path("observations")
root.mkdir()
script = (base / "compose5/collect.py").read_text()
exec(script[script.index('blobs = root /'):script.index('assert cpi["return_sha256"]')])
assert cpi["return_sha256"] == pool["return_sha256"]
assert cpi["return_sha256"] == sha256(Path("withdrawal-run/step3_withdrawal_C1_to_C2.return_data.bin").read_bytes()).hexdigest()
request = (blobs / pool["instruction"]).read_bytes()
assert len(request) == 433 and request[425:429] == bytes(4)
assert data(pre[0])[4] == data(pre[0])[20] == 5 and data(pre[0])[50] == request[431] == 254
assert data(pre[0]) == Path("withdrawal-run/step2_master.bin").read_bytes()
assert data(pre[10])[848:] == Path("withdrawal-run/step3_withdrawal_C1_to_C2.proof.bin").read_bytes()
assert (blobs / cpi["instruction"]).read_bytes() == request[:429]
exec(script[script.index('ret = (blobs /'):script.index('(root/"run.txt")')])
import re
log = Path("logs/observe.log").read_text()
transfer, withdrawal = re.findall(r"Step [23] ASQ2 \w+ OK: CU=(\d+)/1299999, .*replay_unchanged=true", log)
record = dict(payer=pre[5]["key"], trace=sha256((root / "trace.json").read_bytes()).hexdigest(),
              transfer_cu=int(transfer), withdrawal_cu=int(withdrawal))
Path("receipts/observation.json").write_text(json.dumps(record, indent=2) + "\n")
