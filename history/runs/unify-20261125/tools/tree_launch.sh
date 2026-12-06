#!/bin/bash
set -eu
: "${TREE:?}" "${BASE_ROOT:?}" "${AENEAS_DIRECT:?}" "${PACKAGES_ROOT:?}" "${OUTPUT:?}" "${TURN_SH:?}" "${TOOLCHAIN_ROOT:?}" "${REVISION:?}"
exec python3 "$TREE/evidence/unify-20261125/tools/tree_runner.py" --tree "$TREE" --base-root "$BASE_ROOT" --aeneas-direct "$AENEAS_DIRECT" --packages-root "$PACKAGES_ROOT" --output "$OUTPUT" --admission "$TURN_SH" --toolchain-root "$TOOLCHAIN_ROOT" --revision "$REVISION"
