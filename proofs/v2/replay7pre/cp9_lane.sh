#!/usr/bin/env bash
# REPLAY7PRE lane script derived from docs/v2-128/clientproof9/check.sh.
# Mechanical differences from the original (no theorem statement is touched):
#   1. proof6/Stages is renamed ClientStages in the staged copy, because
#      V2.Refine.Stages (refine/Stages.lean) and V2.ClientProof.Buffer.Stages
#      (clientproof6/Stages.lean) share the top-level module name Stages
#      (REFEREE-CLIENTPROOF9 finding 1).
#   2. The VREF Types/Funs hash loop only checks files that exist
#      (REFEREE-CLIENTPROOF9 finding 2).
#   3. A source hash that differs from clientproof9/runs.tsv is recorded in
#      sha_mismatch.txt instead of aborting, so that the compile can find
#      downstream breakage; the caller reviews the list.
#   4. The final axioms.tsv comparison is skipped (replaced by the REPLAY7PRE
#      audit); the audit9.py invocation is kept for its generated source.
# Run in an empty directory with the read-only PIN-5 packages on the build host.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
v2=$(cd "$(dirname "$0")/.." && pwd)
here=$v2/clientproof9
[[ -z $(ls -A .) && ( $# == 0 || ( $# == 1 && $1 == --check ) ) ]]
export PIN5_BASE=$(realpath "${PIN5_BASE:?}")
export MAIN=$(realpath "${MAIN:?}")
export VREF=$(realpath "${VREF:-$(dirname "$MAIN")/vref}")
export COUPLING15=$(realpath "${COUPLING15:?}")

# 1. Stage clientproof2..5 sources, then apply faithful core externals for V2, Prover, and Client
bash "$v2/clientproof5/check.sh" --check
mkdir -p ext8/{src,lib/AspisV2,lib/AspisV2Prover,logs/AspisV2,logs/AspisV2Prover}
echo 'name = "ext8"' > ext8/lakefile.toml
python3 -B "$v2/clientproof8/externals8.py" "$PIN5_BASE/src" "$v2/xclient/raw/AspisV2Client" ext8/src client/src
python3 -B "$v2/clientproof8/externals8.py" --check "$PIN5_BASE/src" "$v2/xclient/raw/AspisV2Client" ext8/src client/src

python3 - << 'EOF'
from pathlib import Path
p = Path("proof/src/SharedClient.lean")
t = p.read_text()
if "import RunningC15" not in t:
    assert "import Running\n" in t
    t = t.replace("import Running\n", "import RunningC15\n", 1)
    p.write_text(t)
p = Path("proof3/src/ClientWriteWord.lean")
t = p.read_text()
for old, new in [
    ("core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next",
     "AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next"),
    ("Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
     "AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter"),
    ("simp only [core.array.iter.IntoIter,bind_ok]",
     "simp only [AspisV2Client.core.array.iter.IntoIter,bind_ok]"),
]:
    if new not in t:
        assert old in t, old
        t = t.replace(old, new)
p.write_text(t)
EOF

# 2. Stage proof6, proof8, and proof9 sources
mkdir -p proof6/{src,lib,logs} proof8/{src,lib,logs} proof9/{src,lib,logs}
cp proof5/lakefile.toml proof6/
cp proof5/lakefile.toml proof8/
echo 'name = "proof9"' > proof9/lakefile.toml
cp "$v2/clientproof6"/*.lean proof6/src/
for job in continuation mono_cont scatter ranges rounds positions; do
  python3 -B "$v2/clientproof6/$job.py"
done

mv proof6/src/Stages.lean proof6/src/ClientStages.lean
sed -i 's/^import Stages$/import ClientStages/' proof6/src/*.lean
cp "$v2/clientproof7/SecretPair7.lean" proof8/src/
cp "$v2/clientproof8"/*.lean proof8/src/
python3 -B "$v2/clientproof8/gen_iso8.py" proof8/src
python3 -B "$v2/clientproof8/comparison8.py" proof8/src
python3 -B "$v2/clientproof8/withdrawal_witness8.py" proof8/src
python3 - << 'EOF'
from pathlib import Path
p = Path("proof8/src/Obligations8.lean")
t = p.read_text()
if "hO.toOraclePair" not in t:
    assert "prove_f5w24_attempt_refines_wire inst hash O hO\n" in t
    t = t.replace("prove_f5w24_attempt_refines_wire inst hash O hO\n",
                  "prove_f5w24_attempt_refines_wire inst hash O hO.toOraclePair\n", 1)
    p.write_text(t)
EOF

cp "$here"/*.lean proof9/src/
proof9_targets=$(python3 -B "$here/audit9.py" --generate)
proof8_targets=$(python3 -B "$here/audit9.py" --proof8-targets)
sixth_base=$(python3 -B "$here/audit9.py" --proof6-base | sed 's/\bStages\b/ClientStages/g')

# 3. Stage unified balanced-B12 cone sources (including patched compose/*)
python3 -B "$here/cone_build9.py" --stage-only

awk -F '\t' 'NR>1 {split($1,x,"/"); print $6 "  " x[1] "/src/" substr($1,length(x[1])+2) ".lean"}' \
  "$here/runs.tsv" | sha256sum -c - 2>/dev/null | grep -v ': OK$' > sha_mismatch.txt || true
echo "sha mismatches vs clientproof9/runs.tsv: $(wc -l < sha_mismatch.txt)"
if [[ $# == 1 ]]; then echo "Client proof 9 sources staged"; exit 0; fi

prior=$(python3 -B "$v2/clientproof2/audit.py" --prior)
second=$(awk -F '[/\t]' '$1=="proof" && $2!="AuditClientTwo"{print $2}' "$v2/clientproof2/runs.tsv")
third=$(awk -F '[/\t]' '$1=="proof3" && $2!="AuditClientThree"{print $2}' "$v2/clientproof3/runs.tsv")
fourth=$(awk -F '[/\t]' '$1=="proof4" && $2!="AuditClientFour"{print $2}' "$v2/clientproof4/runs.tsv")
fifth=$(awk -F '[/\t]' '$1=="proof5" && $2!="AuditClientFive"{print $2}' "$v2/clientproof5/runs.tsv")
: "${BCHLINK_LIB:?}" "${AENEAS_LEAN:?}" "${LEAN_BIN_DIR:?}"

# Verify PIN-5 Funs/Types hashes and no module collisions across upstream read-only packages
for base in "$PIN5_BASE" "$MAIN" "$VREF" "$COUPLING15/bal" "$COUPLING15/join" "$BCHLINK_LIB/.."; do
  [[ ! -e $base/lib/AspisV2Client ]]
  for m in $prior $second $third $fourth $fifth $sixth_base $proof8_targets $proof9_targets; do
    if [[ -e $base/lib/$m.olean ]]; then
      echo "Module name collision for $m" >&2
      exit 1
    fi
  done
  for part in AspisV2 AspisV2Prover AspisV2Pool; do
    if [[ -e $base/lib/$part || -e $base/src/$part ]]; then
      for m in Funs Types; do
        [[ -f $base/src/$part/$m.lean ]] || continue
        sha=$(awk -v p="/raw/$part/$m.lean" 'index($2,p){print $1}' "$v2/pin18/pin18-raw-lean.sha256")
        echo "$sha  $base/src/$part/$m.lean" | sha256sum --quiet -c -
      done
    fi
  done
done
(cd "$COUPLING15" && awk -F '\t' 'NR>1{split($1,x,"/");print $6 "  " x[1] "/src/" x[2] ".lean"}' \
  "$v2/coupling15/runs.tsv" | sha256sum -c - 2>/dev/null | grep -v ': OK$' > "$OLDPWD/c15_sha_mismatch.txt" || true)

# 4. Compile faithful externals + byte-identical PIN-5 V2 & Prover libraries
export IMPORTS="$PWD/ext8/lib"
(cd ext8 && bash "$v2/coupling12/run.sh" \
  AspisV2/{TypesExternal,Types,FunsExternal,Funs} \
  AspisV2Prover/{TypesExternal,Types,FunsExternal,Funs})

# 5. Compile unified balanced-B12 cone (pin5_below9, bal9, pin5_above9, vref9, main_cone9, join9)
# REPLAY7PRE: optionally reuse the objects of this lane's own earlier run (same
# source bytes, same toolchain) for packages that compiled before an upstream stop.
for pkg in ${OLD_CONE_PKGS:-}; do
  if [[ -n ${OLD_CONE:-} && -d $OLD_CONE/$pkg/lib ]]; then
    mkdir -p $pkg/lib $pkg/logs
    cp -a "$OLD_CONE/$pkg/lib/." "$pkg/lib/"
    cp -a "$OLD_CONE/$pkg/logs/." "$pkg/logs/"
  fi
done
python3 -B "$here/cone_build9.py"

# 6. Compile client and proof2..9 in ONE unified environment (no split LEAN_PATH)
export IMPORTS="$PWD/ext8/lib"
(cd client && bash "$v2/coupling12/run.sh" AspisV2Client/{TypesExternal,Types,FunsExternal,Funs})
export IMPORTS="$PWD/client/lib:$PWD/join9/lib:$PWD/main_cone9/lib:$PWD/vref9/lib:$PWD/pin5_above9/lib:$PWD/bal9/lib:$PWD/pin5_below9/lib:$PWD/ext8/lib:$PIN5_BASE/lib:$MAIN/lib"
(cd local && bash "$v2/coupling12/run.sh" $prior)
export IMPORTS="$PWD/local/lib:$IMPORTS"
(cd proof && bash "$v2/coupling12/run.sh" $second)
export IMPORTS="$PWD/proof/lib:$IMPORTS"
(cd proof3 && bash "$v2/coupling12/run.sh" $third)
export IMPORTS="$PWD/proof3/lib:$IMPORTS"
(cd proof4 && bash "$v2/coupling12/run.sh" $fourth)
export IMPORTS="$PWD/proof4/lib:$IMPORTS"
(cd proof5 && bash "$v2/coupling12/run.sh" $fifth)
export IMPORTS="$PWD/proof5/lib:$IMPORTS"
(cd proof6 && bash "$v2/coupling12/run.sh" $sixth_base)
export IMPORTS="$PWD/proof6/lib:$IMPORTS"
(cd proof8 && bash "$v2/coupling12/run.sh" $proof8_targets)
export IMPORTS="$PWD/proof8/lib:$IMPORTS"
(cd proof9 && bash "$v2/coupling12/run.sh" $proof9_targets)
echo "cp9 lane compile finished"
