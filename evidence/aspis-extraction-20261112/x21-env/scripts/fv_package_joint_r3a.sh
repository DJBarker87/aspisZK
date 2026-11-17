#!/bin/bash
# Status: target not yet established. Tool record, nothing proved.
# Run after the existing X7 emission driver. Never wrap this orchestrator in fv_slot:
# it admits each compile separately, at the default 8 GiB cap.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
exec python3 "$(dirname "$0")/fv_package_joint_r3a.py" "$@"
