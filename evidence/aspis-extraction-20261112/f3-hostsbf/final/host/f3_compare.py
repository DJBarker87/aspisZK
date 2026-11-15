# Status: target not yet established
#!/usr/bin/env python3
"""Lane F3: compare the verifier's records of the Solana build (LiteSVM, runs.json of f3_sbf) with the records of
the host build (stdout of f3_host) on the same inputs.

Per run whose inputs reached the host runner: the verifier's "Program log:" and "Program data:" lines in order
(input record F3I, account records F3A, every digest F3D, the error text, the result record F3X) must be equal in
count, order and bytes. Host lines that `msg!` printed directly are read as "Program log: <text>". The digest
records are classified by the shape of the digest's input (Merkle parent: three parts of 1, 32 and 32 bytes with
tag 0x12; Merkle leaf: three parts, the first of two bytes; transcript: everything else). Also checked: the host
runner's own end status equals the result record, and the SBF verifier's end line agrees with it.

Every run (also those whose verifier was never invoked): the instrumented and the deployed-configuration ELF make
the same decision (verifier end line, the verifier's log lines, the transaction error).

Mutants: the verifier's error text is compared with the corpus verdict of the library-level run (reported, not a
failure condition: the corpus calls the verifier function directly, the program first checks account lengths).

usage: f3_compare.py <runs.json> <host-output.txt> <report.json>
Exit 0 when every comparison is equal, 1 otherwise (the first difference is printed with run and position).
"""
import base64
import json
import sys

runs_path, host_path, report_path = sys.argv[1:4]
runs = json.load(open(runs_path))
host = {}
cur = None
for line in open(host_path).read().splitlines():
    if line.startswith("F3HOST begin "):
        cur = line.split(" ", 2)[2]
        host[cur] = {"lines": [], "end": None}
    elif line.startswith("F3HOST end "):
        name = line.split(" ")[2]
        assert name == cur, (name, cur)
        host[cur]["end"] = line.split(" ", 3)[3]
        cur = None
    elif cur is not None:
        if line.startswith("Program data: ") or line.startswith("Program log: "):
            host[cur]["lines"].append(line)
        else:
            host[cur]["lines"].append("Program log: " + line)


def fields(line):
    return [base64.b64decode(f) for f in line[len("Program data: "):].split(" ")]


def classify(shape):
    n = shape[0]
    parts = [(int.from_bytes(shape[1 + 6 * i:5 + 6 * i], "little"), shape[5 + 6 * i], shape[6 + 6 * i]) for i in range(min(n, 8))]
    if n == 3 and [p[0] for p in parts] == [1, 32, 32] and parts[0][1] == 0x12:
        return "merkle_parent"
    if n == 3 and parts[0][0] == 2:
        return "merkle_leaf"
    return "transcript"


def result_code(lines):
    for l in reversed(lines):
        if l.startswith("Program data: "):
            f = fields(l)
            if f[0] == b"F3X":
                return int.from_bytes(f[1], "little")
    return None


report = {"runs": [], "totals": {}}
bad = []
totals = {"runs": 0, "compared": 0, "records": 0, "merkle_parent": 0, "merkle_leaf": 0, "transcript": 0, "decisions_equal": 0}
for r in runs["runs"]:
    name = r["name"]
    totals["runs"] += 1
    ins, dep = r["instrumented"], r["deployed"]
    entry = {"name": name, "kind": r["kind"], "corpus_verdict": r["corpus_verdict"], "sbf_error": ins["error"], "sbf_verifier_end": ins["verifier_end"]}
    # decisions of the two SBF builds
    ins_logs = [l for l in ins["verifier_lines"] if l.startswith("Program log: ")]
    dep_logs = dep["verifier_log_lines"] or []
    same_decision = (ins["error"] == dep["error"] and (ins["verifier_end"] or None) == dep["verifier_end"] and ins_logs == dep_logs
                     and ins["verifier_invocations"] == dep["verifier_invocations"])
    entry["instrumented_equals_deployed_decision"] = same_decision
    entry["deployed_error"] = dep["error"]
    if same_decision:
        totals["decisions_equal"] += 1
    else:
        bad.append("%s: instrumented and deployed ELF decide differently: %r %r / %r %r" % (name, ins["error"], ins["verifier_end"], dep["error"], dep["verifier_end"]))
    entry["verifier_error_text"] = [l[len("Program log: "):] for l in ins_logs]
    if r["corpus_verdict"] is not None:
        entry["corpus_verdict_matches_error_text"] = ("r1:error:" + r["corpus_verdict"]) in entry["verifier_error_text"]
    if r["host_input"] != "written":
        entry["host"] = "not run: " + r["host_input"]
        report["runs"].append(entry)
        continue
    h = host.get(name)
    if h is None or h["end"] is None:
        bad.append("%s: no complete host output" % name)
        entry["host"] = "missing"
        report["runs"].append(entry)
        continue
    sbf_lines, host_lines = ins["verifier_lines"], h["lines"]
    totals["compared"] += 1
    first = None
    for i in range(max(len(sbf_lines), len(host_lines))):
        a = sbf_lines[i] if i < len(sbf_lines) else "<none>"
        b = host_lines[i] if i < len(host_lines) else "<none>"
        if a != b:
            first = {"position": i, "sbf": a[:400], "host": b[:400]}
            break
    counts = {"merkle_parent": 0, "merkle_leaf": 0, "transcript": 0}
    for l in sbf_lines:
        if l.startswith("Program data: "):
            f = fields(l)
            if f[0] == b"F3D":
                counts[classify(f[2])] += 1
    entry.update({"records_sbf": len(sbf_lines), "records_host": len(host_lines), "digests": counts, "host_end": h["end"], "first_difference": first})
    code_s, code_h = result_code(sbf_lines), result_code(host_lines)
    host_status_code = 0 if h["end"] == "Ok" else (int(h["end"].split(" ")[1]) if h["end"].startswith("Err ") else None)
    sbf_end_ok = ins["verifier_end"].endswith(" success")
    entry["result_code_sbf"], entry["result_code_host"] = code_s, code_h
    consistent = code_s is not None and code_s == code_h == host_status_code and sbf_end_ok == (code_s == 0)
    entry["result_consistent"] = consistent
    if first is not None:
        bad.append("%s: first difference at record %d:\n  sbf : %s\n  host: %s" % (name, first["position"], first["sbf"][:200], first["host"][:200]))
    elif not consistent:
        bad.append("%s: result codes sbf %r host %r host end %r sbf end %r" % (name, code_s, code_h, h["end"], ins["verifier_end"]))
    else:
        totals["records"] += len(sbf_lines)
        for k in counts:
            totals[k] += counts[k]
    report["runs"].append(entry)
for name in host:
    if not any(r["name"] == name for r in runs["runs"]):
        bad.append("%s: host output for an unknown run" % name)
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
