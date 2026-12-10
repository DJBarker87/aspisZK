#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"; cd "$W"
[ -f run/private/test-provider.enabled ] || python3 -c "import base64,os;print(base64.urlsafe_b64encode(os.urandom(18)).decode().rstrip('='))" > run/private/test-provider.enabled
chmod 600 run/private/test-provider.enabled
export W
systemd-run --user --scope -p MemoryMax=4500M -p MemoryHigh=4G -p MemorySwapMax=0 --unit=dh-drive "$VENV/bin/python" scripts/drive.py "$@" > logs/drive-$1.log 2>&1
rc=$?
echo "exit=$rc" >> logs/drive-$1.log
exit $rc
