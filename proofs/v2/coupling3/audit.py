"""Check imports and receipts in the focused build directory."""
from hashlib import sha256
from pathlib import Path
import os
import re

here = Path(__file__).resolve().parent
base = Path(os.environ["PIN5_BASE"])
cache = Path(os.environ["PROVER_CACHE"])
frozen = {r.split()[0]: r.split()[-1] for r in
          (here.parent / "prover12/runs.tsv").read_text().splitlines()[1:]}
seen, local, cached = set(), [], {}


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def visit(name):
    if name in seen:
        return
    seen.add(name)
    obj = Path("lib", name + ".olean")
    src = Path("src", name + ".lean")
    for root in (Path("."), base, cache):
        if (root / obj).is_file():
            break
    else:
        if name.split("/")[0] not in {"BCHLink", "Lean", "Lake", "Std", "Aeneas",
                                      "Mathlib", "Batteries", "Init", "Qq", "Aesop"}:
            raise ValueError(f"Missing import {name}")
        return
    path = root / src
    if root == cache:
        assert digest(path) == frozen[name], name
    elif root == base and src.exists():
        assert digest(path) == digest(src), name
    for dep in re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(), re.M):
        visit(dep.replace(".", "/"))
    if root == Path("."):
        assert not obj.is_symlink()
        local.append(name)
    else:
        cached[name] = digest(path)


visit("PrivacyBits")
assert set(local) == {p.stem for p in Path("lib").glob("*.olean")}
runs = ["module\texit\twall_s\trss_kib\tswaps\tsource_sha256"]
reports = ["module\tdeclaration\tdependencies"]
targets = {"V2.Coupling." + x for x in (
    "Pathwise.path", "Pathwise.privatePath", "Universal.universal", "Universal.universalFor", "Universal.physical", "Universal.privacy",
    "Route.exactLaw", "Mask.payment", "Mask.reached", "Mask.consecutiveAvailable",
    "Mask.fresh", "Mask.joint", "Mask.eventDistance", "Guard.translated", "Guard.decision",
    "Replay.arithmetic", "Wallet.valid", "Wallet.transition", "Publication.after", "Settlement.complete",
    "CampaignLog.bits", "CampaignLog.pathComparison", "Universal.conditions", "Universal.through", "Universal.execution",
    "Universal.stopAtLive", "Mask.exactSchedule", "Mask.material", "Replay.replay", "columnValue",
    "Publication.compare", "Settlement.settlement", "CampaignLog.marginal", "CampaignLog.comparison")}
for name in local:
    row = Path("logs", name + ".time").read_text().strip()
    module, status, wall, rss, swaps, sha = row.split("\t")
    assert (module, status, swaps, sha) == (name, "0", "0", digest(Path("src", name + ".lean")))
    assert float(wall) > 0 and 0 < int(rss) < 8 * 1024**2
    runs.append(row)
    log = Path("logs", name + ".log").read_text()
    assert not re.search(r"sorryAx|uses .sorry.|: error|ofReduceBool|trustCompiler", log)
    for decl, deps in re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]", log, re.M):
        targets.discard(decl)
        reports.append(f"{name}\t{decl}\t{' '.join(deps.split())}")
assert not targets, targets
Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("\n".join(reports) + "\n")
closure = "".join(f"{cached[name]}  {name}.lean\n" for name in sorted(cached))
print(len(cached), "cached sources", sha256(closure.encode()).hexdigest())
print(len(local), "focused jobs,", len(reports)-1, "axiom reports")
