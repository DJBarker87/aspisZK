# Status: target not yet established
#!/usr/bin/env python3
"""Lane F3, Pool: compare the Pool's records of the Solana build (LiteSVM, runs.json of f3_pool_sbf) with the records
of the host build (stdout of f3_pool_host) on the same inputs.

Per run whose inputs reached the host runner:
- the Pool's own "Program log:"/"Program data:" lines in order (input record F3I, account records F3A, every
  Poseidon2 permutation F3P, Merkle-node compression F3N and sponge F3S, the error text, the result record F3X) are
  equal in count, order and bytes; host lines that `msg!` printed directly are read as "Program log: <text>";
- the Pool's cross-program calls (program, data, accounts) are equal to the host runner's emulated calls, in order;
- the result agrees (SBF end line, host end status, the F3X code);
- when both succeed, every instruction account after the run (lamports, owner, data length, data SHA-256) is equal.
Every run: the instrumented and the deployed-configuration Pool ELF, both at the raised compute limit, make the same
decision (transaction error, Pool end line, Pool log lines, calls) and, when they succeed, leave the same account
states. Reported, not compared: the deployed and the frozen Pool ELF at the real 1,400,000 limit, and the frozen ELF at
the raised limit (its decision against the deployed one is listed).

usage: f3_pool_compare.py <runs.json> <host-output.txt> <report.json>
Exit 0 when every comparison is equal, 1 otherwise (the first difference is printed with run and position).
"""
import base64
import json
import sys

runs_path, host_path, report_path = sys.argv[1:4]
runs = json.load(open(runs_path))
host = {}
cur = last = None
for line in open(host_path).read().splitlines():
    if line.startswith("F3HOST begin "):
        cur = line.split(" ", 2)[2]
        host[cur] = {"lines": [], "cpis": [], "refused": [], "end": None, "post": []}
    elif line.startswith("F3HOST end "):
        name = line.split(" ")[2]
        assert name == cur, (name, cur)
        host[cur]["end"] = line.split(" ", 3)[3]
        last, cur = cur, None
    elif line.startswith("F3HOST post "):
        host[last]["post"].append(line[len("F3HOST post "):])
    elif line.startswith("F3HOST cpi-refused "):
        host[cur]["refused"].append(line)
    elif line.startswith("F3HOST cpi "):
        host[cur]["cpis"].append(line[len("F3HOST cpi "):])
    elif cur is not None:
        if line.startswith("Program data: ") or line.startswith("Program log: "):
            host[cur]["lines"].append(line)
        else:
            host[cur]["lines"].append("Program log: " + line)


def fields(line):
    return [base64.b64decode(f) for f in line[len("Program data: "):].split(" ")]


def kind(line):
    if not line.startswith("Program data: "):
        return "log"
    f = fields(line)
    if f[0] == b"F3P":
        return "F3P%d" % f[1][0]
    return f[0].decode(errors="replace")


def result_code(lines):
    for l in reversed(lines or []):
        if l.startswith("Program data: "):
            f = fields(l)
            if f[0] == b"F3X":
                return int.from_bytes(f[1], "little")
    return None


report = {"runs": []}
bad = []
totals = {"runs": 0, "compared": 0, "records": 0, "F3P1": 0, "F3P0": 0, "F3P2": 0, "F3N": 0, "F3S": 0, "decisions_equal": 0}
for r in runs["runs"]:
    name = r["name"]
    totals["runs"] += 1
    ins, dep = r["instrumented"], r["deployed"]
    d14, frz, f14 = r["deployed_at_1400000"], r["frozen"], r["frozen_at_1400000"]
    entry = {"name": name, "ids": r["ids"], "sbf_error": ins["error"], "sbf_pool_end": ins["pool_end"], "deployed_error": dep["error"],
             "transaction_cu_instrumented": ins["transaction_cu"], "transaction_cu_deployed": dep["transaction_cu"], "sbf_record_types": r["records"],
             "deployed_at_1400000": {"error": d14["error"], "transaction_cu": d14["transaction_cu"], "pool_end": d14["pool_end"]},
             "frozen": {"error": frz["error"], "transaction_cu": frz["transaction_cu"]},
             "frozen_at_1400000": {"error": f14["error"], "transaction_cu": f14["transaction_cu"], "pool_end": f14["pool_end"]},
             "frozen_decides_as_deployed": frz["error"] == dep["error"] and frz["cpis"] == dep["cpis"] and (dep["error"] is not None or frz["post"] == dep["post"])}
    ins_logs = [l for l in (ins["pool_lines"] or []) if l.startswith("Program log: ")]
    dep_logs = [l for l in (dep["pool_lines"] or []) if l.startswith("Program log: ")]
    same = (ins["error"] == dep["error"] and ins["pool_end"] == dep["pool_end"] and ins_logs == dep_logs and ins["cpis"] == dep["cpis"]
            and (ins["error"] is not None or ins["post"] == dep["post"]))
    entry["instrumented_equals_deployed"] = same
    if same:
        totals["decisions_equal"] += 1
    else:
        bad.append("%s: instrumented and deployed Pool ELF differ: %r %r / %r %r" % (name, ins["error"], ins["pool_end"], dep["error"], dep["pool_end"]))
    entry["pool_error_text"] = [l[len("Program log: "):] for l in ins_logs]
    if r["host_input"] != "written":
        entry["host"] = r["host_input"]
        report["runs"].append(entry)
        continue
    h = host.get(name)
    if h is None or h["end"] is None:
        bad.append("%s: no complete host output" % name)
        report["runs"].append(entry)
        continue
    totals["compared"] += 1
    sbf_lines, host_lines = ins["pool_lines"], h["lines"]
    first = None
    for i in range(max(len(sbf_lines), len(host_lines))):
        a = sbf_lines[i] if i < len(sbf_lines) else "<none>"
        b = host_lines[i] if i < len(host_lines) else "<none>"
        if a != b:
            first = {"position": i, "sbf": a[:400], "host": b[:400]}
            break
    counts = {}
    for l in sbf_lines:
        k = kind(l)
        counts[k] = counts.get(k, 0) + 1
    cpis_equal = ins["cpis"] == h["cpis"] and not h["refused"]
    sbf_ok = ins["pool_end"] is not None and ins["pool_end"].endswith(" success")
    host_ok = h["end"] == "Ok"
    code_s, code_h = result_code(sbf_lines), result_code(host_lines)
    host_code = 0 if host_ok else (int(h["end"].split(" ")[1]) if h["end"].startswith("Err ") else None)
    consistent = sbf_ok == host_ok and (code_s is None or code_s == host_code) and code_s == code_h
    post_equal = (not sbf_ok) or ins["post"] == h["post"]
    entry.update({"records_sbf": len(sbf_lines), "records_host": len(host_lines), "record_types": counts, "first_difference": first,
                  "cpis_sbf": len(ins["cpis"]), "cpis_host": len(h["cpis"]), "cpis_equal": cpis_equal, "host_refused": h["refused"],
                  "host_end": h["end"], "result_consistent": consistent, "post_state_equal": post_equal})
    if first is not None:
        bad.append("%s: first difference at record %d:\n  sbf : %s\n  host: %s" % (name, first["position"], first["sbf"][:200], first["host"][:200]))
    elif not cpis_equal:
        bad.append("%s: calls differ: sbf %r host %r refused %r" % (name, ins["cpis"], h["cpis"], h["refused"]))
    elif not consistent:
        bad.append("%s: results differ: sbf %r %r host %r" % (name, ins["pool_end"], code_s, h["end"]))
    elif not post_equal:
        diff = [(a, b) for a, b in zip(ins["post"], h["post"]) if a != b]
        bad.append("%s: account states after the run differ: %r" % (name, diff[:3]))
    else:
        totals["records"] += len(sbf_lines)
        for k, v in counts.items():
            if k in totals:
                totals[k] += v
    report["runs"].append(entry)
report["target_status"] = "Status: target not yet established"
report["totals"] = totals
report["differences"] = bad
report["status"] = "EQUAL" if not bad else "DIFFERENT"
json.dump(report, open(report_path, "w"), indent=1)
print(json.dumps(totals))
print("status", report["status"])
for b in bad[:20]:
    print(b)
sys.exit(0 if not bad else 1)
