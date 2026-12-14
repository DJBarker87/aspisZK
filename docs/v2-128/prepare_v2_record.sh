#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: prepare_v2_record.sh <new_dir> [--with-test-exports]}
extra=${2:-}

bash "$here/prepare_domain2.sh" "$out" 21 21 --speed
cd "$out/source"

cp "$here/v2_opt8_d21_cu.py" \
   "$here/v2_record_fixture.rs" \
   "$here/v2_record_negative.rs" \
   "$here/v2_record_test_exports.py" \
   "$here/v2_worst_harness.py" \
   "$here/v2_worst_cu.rs" \
   "$here/v2-record-sources.sha256" .

cp "$here/v2_record_fixture.rs" crates/aspis-r1-cost-probe/examples/v2_record_fixture.rs

python3 v2_opt8_d21_cu.py .

if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c v2-record-sources.sha256
else
    shasum -a 256 -c v2-record-sources.sha256
fi

if [ "$extra" = "--with-test-exports" ]; then
    python3 v2_record_test_exports.py .
fi
