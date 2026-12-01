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
  emission     emitted modules (ProverAspis.*, AspisX1.*, AspisX2.*): one source each since the
               node-format switch (26 November 2026): the soundness manifests' source for AspisX1 and
               AspisX2, the unified privacy environment's source for ProverAspis
  A module of the unified privacy environment takes that environment's source over the older privacy
  inputs (it is what the privacy side compiles), except where PRIVACY_PICKS names another input.
A module with two different sources inside one rule class is written with rule
'conflict' and every candidate, for the leads to settle.
"""
import json, subprocess, sys, collections

SOUND_REV = "50f402a1c5e"
SOUND_DIR = "docs/research/future-version/refine/manifest-soundness"
# 26 November 2026, after the node-format switch: the campaign closure at the new format (x22) and the fund
# environment re-keyed to it. The x20 manifests are records of the previous format and are not selection inputs.
SOUND = ["x21-fund-root-switch", "x22-root-switch"]
PRIV = [("compose", "47a33a7680e44e9b84afd39bfb719e5b3e267976", "evidence/repro-20261124/compose/MANIFEST.tsv"),
        ("code", "84d7fb237ab0036c77be7162977b739f887f16fd", "evidence/repro-20261124/code/MANIFEST.tsv"),
        ("instance", "931f76314fea3b0b97c94ba1b5edb9f12b10e339", "evidence/repro-20261124/instance/MANIFEST.tsv")]
SPEC = ("spec", "9c0df5bf43ebbc07f90574161d3aaedc554438d9", "lean/")
# The unified privacy environment (25 November 2026): what the privacy side compiles. Its manifests are in the
# table's own format (module, rule, source_path, commit, sha256, imports); each row's own commit is the source commit.
UNIFY = ("unify", "cd508b61930", ["evidence/unify-20261125/MANIFEST-66.tsv",
                                  "evidence/unify-20261125/MANIFEST-cert-prereqs-66.tsv",
                                  "evidence/unify-20261125/MANIFEST-cert-66.tsv",
                                  # the self-check-term carry at the new format (64 modules), added after all
                                  # of them compiled in the unified build of 26 November 2026
                                  "evidence/epschk66-20261126/MANIFEST-ADD-66.tsv"])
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
for path in paths_:
    for i, line in enumerate(show(rev_, path).splitlines()):
        if i == 0:
            continue
        c = line.split("\t")
        unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# Retained counterexamples, corrections and probes (privacy lead, 26 November 2026): six modules outside the
# unified environment's manifests whose imports are all inside them; sources as its DROPPED.tsv records them.
RETAINED = ("EarlyTraceGuardConverse", "G4aInstanceNote", "SpecToy", "SpecToyPivot", "MaskValidityPivot",
            "ProverCompleteness")
for i, line in enumerate(show(rev_, "evidence/unify-20261125/DROPPED.tsv").splitlines()):
    c = line.split("\t")
    if i and c[0] in RETAINED:
        pv[c[0]][c[4]] = (c[2], c[3][:11], "retained")
assert set(RETAINED) <= set(pv), "a retained module has no DROPPED.tsv row"
# The last step of the one-spend privacy proof (certificates 64 to 70 and the join), carried to the current
# format and added after all 768 modules compiled in the unified build (privacy lead, 26 November 2026).
P4 = ("7e3b993729a", "evidence/p4carry-20261126/MANIFEST-ADD-P4-66.tsv")
for i, line in enumerate(show(P4[0], P4[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The one-spend theorem with the derivable hypotheses removed (privacy lead, 26 November 2026): six new modules.
CLEAN = ("41c51aff6c2", "evidence/clean-20261126/MANIFEST-ADD-CLEAN-66.tsv")
for i, line in enumerate(show(CLEAN[0], CLEAN[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The quick-prover theorem (the guards imply the model's check), carried to the current format (privacy lead,
# 26 November 2026): 242 modules. Not on the bar for main; required before the demonstration's release.
GUARD = ("7dcff32d20a", "evidence/guardcarry-20261126/MANIFEST-ADD-GUARD-66.tsv")
for i, line in enumerate(show(GUARD[0], GUARD[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The quick-prover corollary: one-spend privacy for the prover whose public check is the two guards (privacy lead,
# 27 November 2026).
QPC = ("428f569f1e7", "evidence/qpcorollary-20261127/MANIFEST-ADD-QPC-66.tsv")
for i, line in enumerate(show(QPC[0], QPC[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The one-payment privacy bound at a real payment (privacy lead, 1 December 2026): 73 modules.
SAT = ("e2284748bea", "evidence/satisfier-20261127/MANIFEST-ADD-SAT-66.tsv")
for i, line in enumerate(show(SAT[0], SAT[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[0]][c[4]] = (c[2], c[3][:11], env_)
# The privacy audit closure (privacy lead, 1 December 2026): 184 modules.
V1 = ("c63043dc96c", "evidence/v1close-20261130/MANIFEST-ADD-V1-66.tsv")
for i, line in enumerate(show(V1[0], V1[1]).splitlines()):
    if i == 0:
        continue
    c = line.split("\t")
    unify[c[1]][c[3]] = (c[2], V1[0], env_)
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
    if rule in ("shared", "sound-only", "privacy-only", "emission") and len(cands) != 1:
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
