#!/usr/bin/env bash
# F2 (tool record, not a proof): compile the package's C files (from f2_compile.sh) and link them with the
# closure objects (from f2_cobj.sh) and the Lean runtime into one native executable.
# Usage: f2_link.sh <build dir> <closure obj dir> <exe path> [-O level for package C, default 2]
set -u
TCD="${F2_LEAN_TOOLCHAIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0-rc2}"
D="$1"
CL="$2"
EXE="$3"
OPT="${4:-2}"
mkdir -p "$D/obj"
: > "$D/link.txt"
for M in F2/Base AspisX2/TypesExternal AspisX2/Types F2/Runtime AspisX2/FunsExternal AspisX2/Funs F2Main; do
  n=$(echo "$M" | tr / .)
  /usr/bin/time -v -o "$D/obj/$n.cc.time" "$TCD/bin/leanc" -c "-O$OPT" -DNDEBUG -o "$D/obj/$n.o" "$D/c/$M.c" > "$D/obj/$n.cc.log" 2>&1
  rc=$?
  echo "cc $M -O$OPT exit $rc peak_kb $(grep 'Maximum resident' "$D/obj/$n.cc.time" | awk '{print $NF}') wall $(grep 'Elapsed' "$D/obj/$n.cc.time" | awk '{print $NF}')" >> "$D/link.txt"
  [ "$rc" = 0 ] || exit "$rc"
done
ls "$D/obj/"*.o "$CL/"*.o > "$D/link.rsp"
/usr/bin/time -v -o "$D/link.time" "$TCD/bin/leanc" -o "$EXE" "@$D/link.rsp" > "$D/link.log" 2>&1
rc=$?
echo "link exit $rc objects $(wc -l < "$D/link.rsp") peak_kb $(grep 'Maximum resident' "$D/link.time" | awk '{print $NF}') wall $(grep 'Elapsed' "$D/link.time" | awk '{print $NF}') exe_bytes $(stat -c %s "$EXE" 2>/dev/null || wc -c < "$EXE") sha256 $(sha256sum "$EXE" 2>/dev/null | cut -d' ' -f1)" >> "$D/link.txt"
cat "$D/link.txt"
exit "$rc"
