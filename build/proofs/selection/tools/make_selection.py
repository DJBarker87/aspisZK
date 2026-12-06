#!/usr/bin/env python3
"""Build SELECTION.tsv: one source per Lean module for artefact/aspis-20261124.

Inputs are read from git objects only (run inside a clone that has the commits):
  soundness: manifest-soundness/*-resolution.json at SOUND_REV
  privacy:   compose MANIFEST.tsv, code MANIFEST.tsv, and the specification
             environment, which is exactly proofs/privacy/certificates/ at SPEC_REV
             and the certificate environment's MANIFEST.tsv (instance),
             and the unified privacy environment's three manifests (unify)
Rules (agreed by the soundness and privacy leads, 25 November 2026):
  shared       module in both trees: the soundness canonical source
  sound-only   module only in the soundness tree: its canonical source
  privacy-only module only in the privacy trees: its selected source
  library      third-party library module (Aeneas = patched x20 build, Mathlib and
               its dependencies): by reference, no source row
  emission     emitted modules (ProverAspis.*, AspisX1.*, AspisX2.*): one source each since the
               node-format switch (26 November 2026): the soundness manifests' source for AspisX1 and
               AspisX2, the unified privacy environment's source for ProverAspis
  A module of the unified privacy environment takes that environment's source over the older privacy
  inputs (it is what the privacy side compiles), except where PRIVACY_PICKS names another input.
A module with two different sources inside one rule class is written with rule
'conflict' and every candidate, for the leads to settle.
"""
import json, subprocess, sys, collections, hashlib

SOUND_REV = "50f402a1c5e"
SOUND_DIR = "history/research/future-version/refine/manifest-soundness"
# 26 November 2026, after the node-format switch: the campaign closure at the new format (x22) and the fund
# environment re-keyed to it. The x20 manifests are records of the previous format and are not selection inputs.
SOUND = ["x21-fund-root-switch", "x22-root-switch"]
PRIV = [("compose", "47a33a7680e44e9b84afd39bfb719e5b3e267976", "evidence/repro-20261124/compose/MANIFEST.tsv"),
        ("code", "84d7fb237ab0036c77be7162977b739f887f16fd", "evidence/repro-20261124/code/MANIFEST.tsv"),
        ("instance", "931f76314fea3b0b97c94ba1b5edb9f12b10e339", "evidence/repro-20261124/instance/MANIFEST.tsv")]
SPEC = ("spec", "9c0df5bf43ebbc07f90574161d3aaedc554438d9", "proofs/privacy/certificates/")
# The unified privacy environment (25 November 2026): what the privacy side compiles. Its manifests are in the
# table's own format (module, rule, source_path, commit, sha256, imports); each row's own commit is the source commit.
UNIFY = ("unify", "cd508b61930", ["history/runs/unify-20261125/MANIFEST-66.tsv",
                                  "history/runs/unify-20261125/MANIFEST-cert-prereqs-66.tsv",
                                  "history/runs/unify-20261125/MANIFEST-cert-66.tsv",
                                  # the self-check-term carry at the new format (64 modules), added after all
                                  # of them compiled in the unified build of 26 November 2026
                                  "history/runs/epschk66-20261126/MANIFEST-ADD-66.tsv"])
# Privacy lead's picks for modules with two privacy sources (25 November 2026):
# the composition environment's source.
PRIVACY_PICKS = {m: "compose" for m in (
    "CausalInterface14mP", "CausalOneTxEncoderFacts12c", "ComposeInstance43P",
    "MaskValidity2Pivot", "TypedCall", "TypedCallPivot")}
# The unified build's repaired source (privacy lead's ruling U2, 25 November 2026: fixture extension forced by a
# shared structure; no statement changed).
PRIVACY_PICKS["TraceReadDecomposeP"] = "unify"
LIB = {"Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init",
       "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
EMISSION = {"ProverAspis", "AspisX1", "AspisX2"}
# Path of each selected source in this branch's own tree (column tip_path). It is the selection
# path, except for the modules below: their selection path already holds an older copy in this
# tree, which stays unchanged, so the selected bytes are kept under RELOCATED_PREFIX + selection path.
RELOCATED_PREFIX = "artefact/sources/privacy-47a33a7680e/"
RELOCATED = {
    "AspisR1AdapterReconstruct.Funs", "AspisR1PublicSerializer.Funs",
    "AspisR1WithdrawalValidation.Funs", "ExtractedAdapterReconstructSuccess",
    "ExtractedAdapterStageBindingObligations", "ExtractedAdapterTransferBindings",
    "OraclePortStoredProbabilityC7", "PublicExtractedRawBridge431",
    "PublicSerializerFieldsRefinement431", "PublicSerializerFrontier431",
    "PublicSerializerSuccess431", "PublicSerializerWhole431", "R1FinalSoundnessBinPerQuery",
    "WithdrawalValidationAmount431"}

def show(rev, path):
    return subprocess.run(["git", "show", f"{rev}:{path}"], check=True, capture_output=True, text=True).stdout


# ---- Relayer landing of 1 December 2026 (codex/landing-20261201) -------------------------------------------
# Three lanes' manifests at their exact revisions, plus the stage-8 emissions. Where a lane module has the name
# of a selected module, the lane's bytes replace it. Every replaced or new source is resolved to a revision at
# which `git show rev:path` has the manifest's sha256 (RESOLVE below); a row that cannot be resolved stops the run.
BASE_REV = "9773b104dc7"                       # artefact/aspis-20261124, the published selection's branch
LAND_SOUND = ("6af2f8d9632", SOUND_DIR + "/x24-relayer-verifier-refinement-resolution.json", "x24-relayer-verifier-refinement")
LAND_PRIV = ("b369aef260b", "evidence/v2carry-20261127/MANIFEST-ADD-V2-66.tsv", "v2carry")
LAND_FUND = ("f1395f6f6ed", "history/runs/fund-v3-20261201/MANIFEST-ADD-V3.tsv", "fund-v3")
FUND_EXTRA_REVS = ("4f3e98f8243", "d039dc00f86", "6af2f8d9632", "e56c8f396a8")
PIN = "e56c8f396a8"                            # stage-8 relayer pin: the only source of emitted modules
PIN_DIR = {"AspisX1": "verifier", "AspisX2": "pool", "ProverAspis": "client-default"}
LAND_PREFIX = "history/sources/landing-20261201/"
RESOLVE_CACHE = {}
def blob(rev, path):
    r = subprocess.run(["git", "show", f"{rev}:{path}"], capture_output=True)
    return r.stdout if r.returncode == 0 else None
def resolve(path, sha, revs):
    """First revision in revs whose blob at path has sha256 sha (full revision returned)."""
    for rev in revs:
        key = (rev, path)
        if key not in RESOLVE_CACHE:
            b = blob(rev, path)
            RESOLVE_CACHE[key] = None if b is None else hashlib.sha256(b).hexdigest()
        if RESOLVE_CACHE[key] == sha:
            return subprocess.run(["git", "rev-parse", rev], capture_output=True, text=True, check=True).stdout.strip()
    raise SystemExit(f"no revision among {revs} has {path} with sha256 {sha}")
LANDING_LOG = []            # (module, lane, note)

snd = collections.defaultdict(dict)
for name in SOUND:
    for e in json.loads(show(SOUND_REV, f"{SOUND_DIR}/{name}-resolution.json"))["modules"]:
        if e.get("canonical_source_path"):
            snd[e["module"]][e["sha256"]] = (e["canonical_source_path"], e["commit"], name)
        else:
            snd[e["module"]].setdefault(None, (None, None, name))
# Twelve modules about the item-29 emitted node functions, outside the campaign closure (x22) and therefore in
# neither manifest above; sources as the previous-format manifest x20-item-29 records them. Selected after all
# twelve compiled in the unified build of 26 November 2026.
ITEM29 = ("AspisRRKS10Emission", "AspisRRKS24Digest", "AspisRRKS30Dispatch", "AspisRRKS31Body", "AspisRRKS31Parts",
          "AspisRRKS32Node", "AspisRRKS32Separation", "AspisRRKS32Width", "AspisRRKS33Operands",
          "AspisRRKS40Terminal", "AspisRRKS41Count", "AspisRRKS42Gate")
for e in json.loads(show(SOUND_REV, f"{SOUND_DIR}/x20-item-29-resolution.json"))["modules"]:
    if e["module"] in ITEM29:
        assert e["module"] not in snd
        snd[e["module"]][e["sha256"]] = (e["canonical_source_path"], e["commit"], "x20-item-29 (item-29 emission group)")
# Relayer landing, soundness lane: the x24 closure (roots AspisRRKSC5Final and AspisStage2TransportOCALib) replaces the
# soundness source of every module it names.
LAND_SND = {}
for e in json.loads(show(LAND_SOUND[0], LAND_SOUND[1]))["modules"]:
    if e.get("canonical_source_path"):
        LAND_SND[e["module"]] = (e["canonical_source_path"], e["commit"], e["sha256"])
pv = collections.defaultdict(dict)
for env, rev, path in PRIV:
    for i, line in enumerate(show(rev, path).splitlines()):
        if i == 0:
            continue
        c = line.split("\t")
        pv[c[0]].setdefault(c[2], (c[1], rev[:11], env))

import hashlib
env_, rev_, root_ = SPEC
for path in subprocess.run(["git", "ls-tree", "-r", "--full-tree", "--name-only", rev_, "--", root_], check=True,
                           capture_output=True, text=True).stdout.split():
    if path.endswith(".lean"):
        data = subprocess.run(["git", "show", f"{rev_}:{path}"], check=True, capture_output=True).stdout
        mod = path[len(root_):-5].replace("/", ".")
        pv[mod].setdefault(hashlib.sha256(data).hexdigest(), (path, rev_[:11], env_))
# 26 November 2026: the older privacy inputs (compose, code, instance, spec) are retired as selection inputs.
# The unified privacy environment is what the privacy side compiles; the 74 modules that only the older inputs
# named are the ones its DROPPED.tsv lists, and the unified build showed that 11 of them do not compile in one
# tree with the soundness sources. Their manifests stay in the repository as records.
pv = collections.defaultdict(dict)
PRIVACY_PICKS = {}
env_, rev_, paths_ = UNIFY
unify = collections.defaultdict(dict)
LAND_V2 = {}
for path in paths_:
    for i, line in enumerate(show(rev_, path).splitlines()):
        if i == 0:
            continue
        c = line.split("\t")
        unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# Retained counterexamples, corrections and probes (privacy lead, 26 November 2026): six modules outside the
# unified environment's manifests whose imports are all inside them; sources as its DROPPED.tsv records them.
RETAINED = ("EarlyTraceGuardConverse", "G4aInstanceNote", "SpecToyPivot", "MaskValidityPivot",
            "ProverCompleteness")
for i, line in enumerate(show(rev_, "history/runs/unify-20261125/DROPPED.tsv").splitlines()):
    c = line.split("\t")
    if i and c[0] in RETAINED:
        pv[c[0]][c[4]] = (c[2], c[3][:11], "retained")
assert set(RETAINED) <= set(pv), "a retained module has no DROPPED.tsv row"
# The last step of the one-spend privacy proof (certificates 64 to 70 and the join), carried to the current
# format and added after all 768 modules compiled in the unified build (privacy lead, 26 November 2026).
P4 = ("7e3b993729a", "history/runs/p4carry-20261126/MANIFEST-ADD-P4-66.tsv")
for i, line in enumerate(show(P4[0], P4[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The one-spend theorem with the derivable hypotheses removed (privacy lead, 26 November 2026): six new modules.
CLEAN = ("41c51aff6c2", "history/runs/clean-20261126/MANIFEST-ADD-CLEAN-66.tsv")
for i, line in enumerate(show(CLEAN[0], CLEAN[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The quick-prover theorem (the guards imply the model's check), carried to the current format (privacy lead,
# 26 November 2026): 242 modules. Not on the bar for main; required before the demonstration's release.
GUARD = ("7dcff32d20a", "history/runs/guardcarry-20261126/MANIFEST-ADD-GUARD-66.tsv")
for i, line in enumerate(show(GUARD[0], GUARD[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The quick-prover corollary: one-spend privacy for the prover whose public check is the two guards (privacy lead,
# 27 November 2026).
QPC = ("428f569f1e7", "history/runs/qpcorollary-20261127/MANIFEST-ADD-QPC-66.tsv")
for i, line in enumerate(show(QPC[0], QPC[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The one-payment privacy bound at a real payment (privacy lead, 1 December 2026): 73 modules.
SAT = ("e2284748bea", "history/runs/satisfier-20261127/MANIFEST-ADD-SAT-66.tsv")
for i, line in enumerate(show(SAT[0], SAT[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The privacy audit closure (privacy lead, 1 December 2026): 184 modules.
V1 = ("c63043dc96c", "history/runs/v1close-20261130/MANIFEST-ADD-V1-66.tsv")
for i, line in enumerate(show(V1[0], V1[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[1]][c[3]] = (c[2], V1[0], env_)
# Relayer landing, privacy lane (v2 carry): 5,988 modules. Its bytes replace the unified environment's source of the
# same module.
for i, line in enumerate(show(LAND_PRIV[0], LAND_PRIV[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]] = {c[4]: (c[2], c[3][:11], LAND_PRIV[2])}
    LAND_V2[c[0]] = (c[1], c[2], c[3], c[4])
# 2 December: exact carried manifest rows; do not merge either lane's tip tree.
LAND_CARRIES = (
    ("c52c7aa84e6", "evidence/v2carry-20261127/v1-s7/MANIFEST-ADD-V1S7.tsv", "v1-s7"),
    ("c52c7aa84e6", "evidence/v2carry-20261127/guard-s7/MANIFEST-ADD-GUARD-S7.tsv", "guard-s7"),
    ("a593f37ca0e", "evidence/v2carry-20261127/MANIFEST-ADD-SAT-S7.tsv", "sat-s7"),
)
import csv, io
for mr, mp, lane in LAND_CARRIES:
    for c in csv.DictReader(io.StringIO(show(mr, mp)), delimiter="\t"):
        source_rev = resolve(c["source_path"], c["sha256"], (c["commit"], mr))
        unify[c["module"]] = {c["sha256"]: (c["source_path"], source_rev, lane)}
        LANDING_LOG.append((c["module"], "carry-20261202", lane + " manifest " + mp + "@" + mr))
for mr, mp, mod, lane in (
    ("4758999a64c", "proofs/privacy/one-payment-relayer/lean/QPCClearCorollary.lean", "QPCClearCorollary", "qpc-clear"),
    *(("331b269a6a2", "proofs/privacy/wallet-store/lean/" + m + ".lean", m, "sat-store")
      for m in ("AspisStoreUniform", "SatStoreInhabited", "SatStoreHeadline")),
):
    b = blob(mr, mp)
    assert b is not None, (mr, mp)
    unify[mod] = {hashlib.sha256(b).hexdigest(): (mp, mr, lane)}
    LANDING_LOG.append((mod, "optional-20261202", mp + "@" + mr))
# Relayer landing, soundness lane: x24 rows replace soundness sources.
for m, (path, commit, sha) in LAND_SND.items():
    snd[m] = {sha: (path, commit, LAND_SOUND[2])}
# Lane disagreement: a module that the privacy v2 manifest and the soundness x24 manifest both name with different
# bytes (28 modules). Both lanes' environments compiled their own bytes; the privacy bytes are the ones the other
# privacy modules (and the stage-5 wire widths) were replayed against, so they are selected and the disagreement is
# listed for the leads (LANDING-DISAGREEMENTS.tsv).
for m, (rule, path, commit, sha) in LAND_V2.items():
    if m in LAND_SND and LAND_SND[m][2] != sha:
        snd[m] = {sha: (path, commit[:11], LAND_PRIV[2])}
        LANDING_LOG.append((m, "v2-vs-x24", "soundness lead confirmed privacy bytes: v2 " + sha[:12] + " (selected) x24 " + LAND_SND[m][2][:12] + " " + LAND_SND[m][0]))
# The refreshed V10 manifest is authoritative; no historical ledger row overrides it.
for c in csv.DictReader(io.StringIO(show(LAND_FUND[0], LAND_FUND[1])), delimiter="\t"):
    rev = resolve(c["source_path"], c["sha256"], (LAND_FUND[0],) + FUND_EXTRA_REVS)
    m = c["module"]
    if m in LAND_SND and LAND_SND[m][2] != c["sha256"]:
        raise SystemExit("fund/soundness disagreement: " + m)
    snd[m] = {c["sha256"]: (c["source_path"], rev, LAND_FUND[2])}
for m, cand in unify.items():
    if PRIVACY_PICKS.get(m, "unify") == "unify":
        pv[m] = dict(cand)
    else:
        for k, v in cand.items():
            pv[m].setdefault(k, v)
for m, env in PRIVACY_PICKS.items():
    pv[m] = {k: v for k, v in pv[m].items() if v[2] == env}

rows, count = [], collections.Counter()
for m in sorted(set(snd) | set(pv)):
    top = m.split(".")[0]
    if top in LIB:
        rule, cands = "library", {}
    elif top in EMISSION:
        rule, cands = "emission", {**{k: v for k, v in snd.get(m, {}).items() if k}, **pv.get(m, {})}
    elif m in snd and m in pv:
        rule, cands = "shared", {k: v for k, v in snd[m].items() if k}
    elif m in snd:
        rule, cands = "sound-only", {k: v for k, v in snd[m].items() if k}
    else:
        rule, cands = "privacy-only", pv[m]
    if rule == "emission":
        # Stage-8 pin only: never the stale copies on the privacy or fund branches, nor the earlier emissions.
        path = f"proofs/extracted/relayer-base/{PIN_DIR[top]}/src/{m.replace('.', '/')}.lean"
        b = blob(PIN, path)
        assert b is not None, path
        sha = hashlib.sha256(b).hexdigest()
        for k, v in cands.items():
            LANDING_LOG.append((m, "emission-repoint", f"{v[0]}@{v[1]} {k[:12]} -> {path}@{PIN} {sha[:12]} " + ("same bytes" if k == sha else "DIFFERENT bytes")))
        cands = {sha: (path, PIN, "relayer-stage8")}
    if rule in ("shared", "sound-only", "privacy-only", "emission") and len(cands) != 1:
        rule = "conflict" if cands else "no-source"
    count[rule] += 1
    if not cands:
        rows.append((m, rule, "", "", "", ""))
    for sha, (path, rev, env) in sorted(cands.items()):
        rows.append((m, rule, path, rev or "", sha, env))

# ---- tip paths: this branch must hold every selected source -----------------------------------------------------
old = {}
for i, line in enumerate(show(BASE_REV, "build/proofs/selection/SELECTION.tsv").splitlines()):
    if i:
        c = line.split("\t"); old[(c[0], c[4])] = c
old_mod = collections.defaultdict(list)
for (m, sh), c in old.items():
    old_mod[m].append(c)
base_tree = {}
for line in subprocess.run(["git", "ls-tree", "-r", BASE_REV], check=True, capture_output=True, text=True).stdout.splitlines():
    meta, name = line.split("\t", 1)
    base_tree[name] = meta.split()[2]
LANE_REVS = (LAND_SOUND[0], LAND_PRIV[0], LAND_FUND[0]) + FUND_EXTRA_REVS + (PIN,)
final, installs, status = [], [], []
for r in rows:
    m, rule, path, rev, sha, env = r
    if rule == "library":
        final.append(r + ("",)); continue
    o = old.get((m, sha))
    if o and o[2] == path:
        final.append(r[:3] + (o[3],) + r[4:] + (o[6],)); continue          # unchanged: keep the published row
    full = resolve(path, sha, (rev,) + LANE_REVS) if rev else resolve(path, sha, LANE_REVS)
    oid = subprocess.run(["git", "rev-parse", f"{full}:{path}"], capture_output=True, text=True, check=True).stdout.strip()
    if path in base_tree and base_tree[path] != oid:
        tip = LAND_PREFIX + path
    else:
        tip = path
    if base_tree.get(tip) != oid:
        installs.append((tip, oid, full, path))
    final.append((m, rule, path, full[:11], sha, env, tip))
    prev = old_mod.get(m)
    status.append((m, rule, "new" if not prev else "changed", prev[0][4] if prev else "", prev[0][2] if prev else "", sha, path, env))
for m in sorted(old_mod):
    if m not in count and m not in {r[0] for r in rows}:
        status.append((m, old_mod[m][0][1], "left", old_mod[m][0][4], old_mod[m][0][2], "", "", ""))

out = sys.argv[1] if len(sys.argv) > 1 else "SELECTION.tsv"
with open(out, "w") as f:
    f.write("module\trule\tsource_path\tcommit\tsha256\tfrom\ttip_path\n")
    for r in final:
        f.write("\t".join(r) + "\n")
d = out.rsplit("/", 1)[0] + "/" if "/" in out else ""
with open(d + "SUPERSEDED-20261201.tsv", "w") as f:
    f.write("module\trule\tchange\told_sha256\told_source\tnew_sha256\tnew_source\tfrom\n")
    for r in sorted(status):
        f.write("\t".join(r) + "\n")
with open(d + "LANDING-LOG-20261201.tsv", "w") as f:
    f.write("module\tkind\tnote\n")
    for r in sorted(LANDING_LOG):
        f.write("\t".join(r) + "\n")
with open(d + "LANDING-INSTALL-20261201.tsv", "w") as f:        # blobs to add to this branch: tip_path, blob, revision, source_path
    for r in installs:
        f.write("\t".join(r) + "\n")
print(dict(count), "| changed/new/left:", dict(collections.Counter(x[2] for x in status)), "| blobs to install:", len(installs))
