#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: prepare_v2_zkfix.sh <new_dir> [--with-test-exports]}
extra=${2:-}

bash "$here/prepare_v2_record.sh" "$out" "$extra"
cd "$out/source"

cp "$here/v2_zkfix_seed.py" \
   "$here/v2_zkfix_reject.py" \
   "$here/v2_zkfix_tests.rs" \
   "$here/v2_zkfix_worker_test.py" .

cp "$here/v2_zkfix_tests.rs" crates/aspis-r1-cost-probe/examples/v2_zkfix_tests.rs

python3 v2_zkfix_seed.py .
python3 v2_zkfix_reject.py .

if [ -f "$here/v2-zkfix-sources.sha256" ]; then
    cp "$here/v2-zkfix-sources.sha256" .
    if [ "$extra" != "--with-test-exports" ]; then
        if command -v sha256sum >/dev/null 2>&1; then
            sha256sum -c v2-zkfix-sources.sha256
        else
            shasum -a 256 -c v2-zkfix-sources.sha256
        fi
    fi
fi
