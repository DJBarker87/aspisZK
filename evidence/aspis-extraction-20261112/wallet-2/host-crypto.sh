#!/usr/bin/env bash
# Status: target not yet established. Ancillary reference dependency/build only.
# Replace interpreter/stdlib symlinks with identical copies; no key path is touched.
set -euo pipefail
W="$HOME/project-offloads/future-version-20261111/wallet-2"
export PATH="$HOME/.cargo/bin:$PATH" CARGO_TARGET_DIR="$W/target" CARGO_BUILD_JOBS=2
mkdir -p "$W/tmp" "$W/pip-cache"
export TMPDIR="$W/tmp" PIP_CACHE_DIR="$W/pip-cache"
python3 - <<'PY'
import pathlib,shutil,hashlib,json
root=pathlib.Path.home()/'project-offloads/future-version-20261111/wallet-2/venv'
records=[]
for p in sorted(root.rglob('*')):
    if not p.is_symlink():continue
    target=p.resolve(strict=True);temp=p.with_name(p.name+'.regular-copy')
    if target.is_dir():
        shutil.copytree(target,temp);p.unlink();temp.rename(p)
        records.append(dict(path=str(p.relative_to(root)),type='directory copy'))
    else:
        before=hashlib.sha256(target.read_bytes()).hexdigest();shutil.copy2(target,temp);temp.replace(p)
        assert hashlib.sha256(p.read_bytes()).hexdigest()==before
        records.append(dict(path=str(p.relative_to(root)),sha256=before,type='identical executable copy'))
assert not any(p.is_symlink() for p in root.rglob('*'))
print(json.dumps(dict(status='target not yet established',venv_regular_copies=records),indent=2))
PY
"$W/venv/bin/pip" install cryptography==44.0.3
cd "$W/src/crates/aspis-wallet"
cargo +1.94.1 build --release --locked --example note_commitments
"$W/venv/bin/python" -c 'import cryptography; print(cryptography.__version__)'
