#!/usr/bin/env python3
"""Build SELECTION.tsv: one source per Lean module for artefact/aspis-20261124.

Inputs are read from git objects only (run inside a clone that has the commits):
  soundness: manifest-soundness/*-resolution.json at SOUND_REV
  privacy:   compose MANIFEST.tsv, code MANIFEST.tsv, and the specification
             environment, which is exactly lean/ at SPEC_REV
             and the certificate environment's MANIFEST.tsv (instance),
             and the unified privacy environment's three manifests (unify)
Rules (agreed by the soundness and privacy leads, 25 November 2026):
  shared       module in both trees: the soundness canonical source
  sound-only   module only in the soundness tree: its canonical source
  privacy-only module only in the privacy trees: its selected source
  library      third-party library module (Aeneas = patched x20 build, Mathlib and
               its dependencies): by reference, no source row
  emission     prover emission modules (ProverAspis.*, AspisX1.*, AspisX2.*): kept per
               environment as each environment's recipe pins them; not unified here
A module with two different sources inside one rule class is written with rule
'conflict' and every candidate, for the leads to settle.
"""
import json, subprocess, sys, collections

SOUND_REV = "cd103c48816"
SOUND_DIR = "docs/research/future-version/refine/manifest-soundness"
SOUND = ["x20-item-29", "x20-rr-ks", "x20-rr-ksc-final", "x20-rr-lean", "x21-fund"]
PRIV = [("compose", "47a33a7680e44e9b84afd39bfb719e5b3e267976", "evidence/repro-20261124/compose/MANIFEST.tsv"),
        ("code", "84d7fb237ab0036c77be7162977b739f887f16fd", "evidence/repro-20261124/code/MANIFEST.tsv"),
        ("instance", "931f76314fea3b0b97c94ba1b5edb9f12b10e339", "evidence/repro-20261124/instance/MANIFEST.tsv")]
SPEC = ("spec", "9c0df5bf43ebbc07f90574161d3aaedc554438d9", "lean/")
# The unified privacy environment (25 November 2026): what the privacy side compiles. Its manifests are in the
# table's own format (module, rule, source_path, commit, sha256, imports); each row's own commit is the source commit.
UNIFY = ("unify", "6c1c460b2c7", ["evidence/unify-20261125/MANIFEST.tsv",
                                  "evidence/unify-20261125/MANIFEST-cert-prereqs.tsv",
                                  "evidence/unify-20261125/MANIFEST-cert.tsv"])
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

snd = collections.defaultdict(dict)
for name in SOUND:
    for e in json.loads(show(SOUND_REV, f"{SOUND_DIR}/{name}-resolution.json"))["modules"]:
        if e.get("canonical_source_path"):
            snd[e["module"]][e["sha256"]] = (e["canonical_source_path"], e["commit"], name)
        else:
            snd[e["module"]].setdefault(None, (None, None, name))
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
env_, rev_, paths_ = UNIFY
for path in paths_:
    for i, line in enumerate(show(rev_, path).splitlines()):
        if i == 0:
            continue
        c = line.split("\t")
        pv[c[0]].setdefault(c[4], (c[2], c[3][:11], env_))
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
    if rule in ("shared", "sound-only", "privacy-only") and len(cands) != 1:
        rule = "conflict" if cands else "no-source"
    count[rule] += 1
    if not cands:
        rows.append((m, rule, "", "", "", ""))
    for sha, (path, rev, env) in sorted(cands.items()):
        rows.append((m, rule, path, rev or "", sha, env))

out = sys.argv[1] if len(sys.argv) > 1 else "SELECTION.tsv"
with open(out, "w") as f:
    f.write("module\trule\tsource_path\tcommit\tsha256\tfrom\ttip_path\n")
    for r in rows:
        tip = (RELOCATED_PREFIX + r[2] if r[0] in RELOCATED else r[2]) if r[1] != "library" else ""
        f.write("\t".join(r + (tip,)) + "\n")
print(dict(count))
