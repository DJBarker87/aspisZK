#!/usr/bin/env python3
"""Compile the landing's audit modules against the finished clean replay (LEAN_PATH, no links), one at a time, capped.
usage: run_replay_audits.py <OFFLOADS> <replay dir> <source dir name with plan.json and src/> <out dir name>"""
import hashlib, json, os, pathlib, subprocess, sys
O, R, S, A = pathlib.Path(sys.argv[1]), *sys.argv[2:5]
sel = set(json.loads((O / R / "plan.json").read_text())["modules"]); src = json.loads((O / S / "plan.json").read_text())["modules"]
drop = {"FundAxioms", "FundAxiomsV10", "FundV3Audit"}
todo = [m for m in src if m not in sel and m not in drop]
out = O / A; out.mkdir(); (out / "objects").mkdir(); (out / "src").mkdir()
base = [l.strip().replace("OFFLOADS", str(O)) for l in (O / R / "ENVIRONMENT.txt").read_text().split("LEAN_PATH:")[1].split("\n") if l.strip()]
env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "ELAN"))}
env["LEAN_PATH"] = ":".join([str(out / "objects")] + base); env["PATH"] = str(O / "base-20261125/toolchain/bin") + ":" + env["PATH"]; env["STREAMB_CAP_G"] = "8"
lean = next(p for p in (O / "base-20261125/toolchain/bin/lean", O / "base-20261125/work2/toolchain/bin/lean") if p.exists())
done = set(); rows = []
while todo:
    ready = [m for m in todo if all(d in sel or d in done for d in src[m]["deps"])]
    if not ready:
        print("BLOCKED", todo); break
    m = ready[0]; todo.remove(m); rel = m.replace(".", "/") + ".lean"; data = (O / S / "src" / rel).read_bytes()
    (out / "src" / rel).parent.mkdir(parents=True, exist_ok=True); (out / "src" / rel).write_bytes(data)
    ol = out / "objects" / (m.replace(".", "/") + ".olean"); ol.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["bash", str(pathlib.Path.home() / "streamb-slots/turn.sh")], env=env, check=False, capture_output=True)
    p = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
        "/usr/bin/time", "-f", "TIME %e %M %W", "timeout", "1800", str(lean), f"--root={out/'src'}", "-j1", "-M7000", "-DElab.async=false", "-o", str(ol), str(out / "src" / rel)],
        env=env, capture_output=True, text=True, cwd=out / "src")
    (out / f"{m}.out").write_text(p.stdout); (out / f"{m}.err").write_text(p.stderr)
    t = [l for l in p.stderr.splitlines() if l.startswith("TIME")]; rows.append((m, p.returncode, t[-1] if t else "", hashlib.sha256(data).hexdigest()[:16], "sorryAx" in p.stdout))
    print(*rows[-1], flush=True)
    if p.returncode == 0: done.add(m)
(out / "AUDITS.tsv").write_text("module\texit\twall_rss_swap\tsource_sha16\tsorryAx\n" + "".join("\t".join(map(str, r)) + "\n" for r in rows))
