"""Check selected files in dependency order. Reuse only matching focused receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import time


def reserve():
    limits = subprocess.check_output(["systemctl", "--user", "show", "*.scope", "-p", "MemoryMax"], text=True)
    return sum(map(int, re.findall(r"MemoryMax=(\d+)", limits)))


def check(manifest, workers):
    pending = {}
    for line in Path(manifest).read_text().splitlines():
        digest, path = line.split()
        file = Path(path)
        assert sha256(file.read_bytes()).hexdigest() == digest
        key = file.relative_to("src").with_suffix("").as_posix()
        pending[key] = (digest, [m.replace(".", "/") for m in re.findall(r"^import ([\w.]+)", file.read_text(), re.M)])
    done, failed, active, dirty = set(), set(), {}, set()
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or active:
            for key, (digest, deps) in list(pending.items()):
                if len(active) == workers:
                    break
                if any(dep in pending or dep in active.values() or dep in failed for dep in deps):
                    continue
                log = Path("logs")/(key.replace("/",".")+".log")
                obj = Path("lib")/(key+".olean")
                parents = [Path("lib")/(d+".olean") for d in deps if d.startswith("Rank5/")]
                if (obj.exists() and log.exists() and not dirty.intersection(deps)
                    and all(f.stat().st_mtime_ns <= obj.stat().st_mtime_ns for f in parents)
                    and re.search(r"^STATS\t\S+\t0\t[\d.]+\t\d+\t0\t"+digest+"$", log.read_text(), re.M)):
                    done.add(key)
                else:
                    # Allow room for starts not yet visible to systemd.
                    while reserve() + (1+len(active))*8*2**30 > 54*2**30:
                        if not active:
                            time.sleep(5)
                            continue
                        break
                    else:
                        dirty.add(key)
                        active[pool.submit(subprocess.call, ["bash","tools/d1sound/one.sh",key])] = key
                    if key not in dirty:
                        break
                del pending[key]
            if not active:
                break
            for job in wait(active, return_when=FIRST_COMPLETED).done:
                (failed if job.result() else done).add(active.pop(job))
    print(len(done), "passed", sorted(failed), "failed", len(pending), "pending")
    if failed or pending:
        raise SystemExit(1)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("manifest")
    cli.add_argument("-j", type=int, default=1, choices=[1,2,3])
    args = cli.parse_args()
    check(args.manifest, args.j)
