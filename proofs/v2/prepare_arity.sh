#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?supply a new directory}
variant=${2:-a4t}

case "$variant" in
    a4|a4t|a2|a2t) ;;
    *)
        echo "unknown variant: $variant (expected a4, a4t, a2, or a2t)" >&2
        exit 1
        ;;
esac

bash "$here/prepare_f5h.sh" "$out"
cd "$out/source"
cp "$here/arity_merkle.py" "$here/arity_trim.py" "$here/arity_fixture.rs" "$here/review_arity.sh" .
cp "$here/arity_fixture.rs" crates/aspis-r1-cost-probe/examples/arity_fixture.rs

case "$variant" in
    a4)
        python3 arity_merkle.py 4
        ;;
    a4t)
        python3 arity_merkle.py 4
        python3 arity_trim.py
        ;;
    a2)
        python3 arity_merkle.py 2
        ;;
    a2t)
        python3 arity_merkle.py 2
        python3 arity_trim.py
        ;;
esac

if [ -f "$here/arity-${variant}-sources.sha256" ]; then
    cp "$here/arity-${variant}-sources.sha256" arity-sources.sha256
    shasum -a 256 -c arity-sources.sha256
fi
