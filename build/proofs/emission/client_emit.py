#!/usr/bin/env python3
"""Client (prover) emission of ProverAspis, client-default or client-quick, from a checkout of this repository.

Same steps as the pin3 host recipe (OFFLOADS/pin-20261202-v2/tools/client-emit.py), with the two host-only inputs
now committed next to this file:
  config/client-lib-overlay.rs  the `cemit2_extraction_roots` module. It is inserted into
                                crates/aspis-r1-cost-probe/src/lib.rs, in a staged COPY of the tree, immediately
                                before `#[cfg(feature = "r1p-check")] pub mod publication_binding;`. It holds two
                                wrapper functions, compiled only under feature "prover", each of which calls the
                                payment compiler entry once. Charon needs them as extraction roots. It is not part of
                                the pinned source and never part of any deployed or browser build.
  config/node-c-command.json    the Charon command and environment of the item-29 NODE-C run, with placeholders.
The only argument added for client-quick is the feature aspis-r1-cost-probe/release-quick.

usage: client_emit.py <client-default|client-quick> <repository checkout> <work dir>
env:   ASPIS_TOOLS_BIN (charon, charon-driver, aeneas), CARGO_BIN (default ~/.cargo/bin),
       ASPIS_TOOL_HASHES=check|record (default check), SOURCE_REVISION (recorded only).
Writes <work dir>/emit-<flavour>/{C/out.llbc, raw/ProverAspis/*.lean, command.json, identity.json, *.log}.
A tool record; nothing here is a proof.
"""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, sys

HERE = Path(__file__).resolve().parent
OVERLAY_SHA = '3b66939dcda503426e00aa38aa11987d3492a541a3087305109a6117872bd154'
TOOL_SHA = {'charon': '57aa2359bb3e9a84480f7e4802dcdc700ef05709de30ec0eb97581b3f9c5f851',
            'charon-driver': '6a6552bce70d59e041fb96a67c08294377ef16d3f77a7876fea7f1250ee37845',
            'aeneas': '230ee9f0c4902ea3415a01960f6887e2d4c71bc82e8b4e78dfac398da657df91'}
MARKER = '#[cfg(feature = "r1p-check")]\npub mod publication_binding;'
sha = lambda f: hashlib.sha256(Path(f).read_bytes()).hexdigest()


def main():
    p, repo, work = sys.argv[1], Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve()
    assert p in ('client-default', 'client-quick')
    flavour = p.removeprefix('client-')
    tools = Path(os.environ['ASPIS_TOOLS_BIN'])
    tool_hashes = {k: sha(tools / k) for k in TOOL_SHA}
    if os.environ.get('ASPIS_TOOL_HASHES', 'check') == 'check':
        assert tool_hashes == TOOL_SHA, f'tool hashes differ from the pin record: {tool_hashes}'
    overlay = (HERE / 'config/client-lib-overlay.rs').read_text()
    assert hashlib.sha256(overlay.encode()).hexdigest() == OVERLAY_SHA, 'overlay file changed'
    rec = json.loads((HERE / 'config/node-c-command.json').read_text())

    # Stage a copy of the tree (without .git) and insert the overlay into the copy only.
    tree = work / f'client-src-{flavour}'
    if tree.exists():
        shutil.rmtree(tree)
    shutil.copytree(repo, tree, symlinks=True, ignore=shutil.ignore_patterns('.git', 'target'))
    lib = tree / 'crates/aspis-r1-cost-probe/src/lib.rs'
    s = lib.read_text()
    assert s.count(MARKER) == 1
    lib.write_text(s.replace(MARKER, overlay + MARKER))

    E = work / f'emit-{p}'
    assert not E.exists(), f'{E} exists'
    (E / 'C').mkdir(parents=True)
    (E / 'raw').mkdir()
    target = work / 'charon-client'
    cargo_bin = os.environ.get('CARGO_BIN', os.path.expanduser('~/.cargo/bin'))
    fill = lambda x: (x.replace('<CHARON>', str(tools / 'charon')).replace('<SOURCE_TREE>', str(tree))
                       .replace('<CARGO_TARGET_DIR>', str(target)).replace('<LLBC>', str(E / 'C/out.llbc'))
                       .replace('<CARGO_BIN>', cargo_bin)) if isinstance(x, str) else x
    cmd = [fill(x) for x in rec['cmd']]
    assert all(c not in cmd for c in ('aspis_z4b_probe', 'aspis_r1_cert_check', 'aspis_r1_cert_build'))
    if p == 'client-quick':
        cmd[cmd.index('--features') + 1] += ',aspis-r1-cost-probe/release-quick'
    env = os.environ.copy()
    for k in ('RUSTFLAGS', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'CARGO_ENCODED_RUSTFLAGS',
              'CHARON_TOOLCHAIN_IS_IN_PATH', 'CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS'):
        env.pop(k, None)
    for k, v in rec['env'].items():
        if v is None:
            env.pop(k, None)
        else:
            env[k] = fill(v)
    env['CARGO_TARGET_DIR'] = str(target)
    lock = tree / 'build/proofs/emission/r1-cost-probe/Cargo.lock'
    before = sha(lock)
    assert before == rec['client_lock_sha256'], 'build/proofs/emission/r1-cost-probe/Cargo.lock differs from the NODE-C record'
    record = dict(source_revision=os.environ.get('SOURCE_REVISION'), cmd=cmd, cwd=str(tree),
                  env={k: env.get(k) for k in rec['env']}, tools=tool_hashes, overlay_sha256=OVERLAY_SHA,
                  only_non_path_argument_change='release-quick feature' if p.endswith('quick') else None)
    (E / 'command.json').write_text(json.dumps(record, indent=2) + '\n')
    with (E / 'charon.log').open('w') as f:
        subprocess.run(['/usr/bin/time', '-v', '-o', str(E / 'charon.time')] + cmd, cwd=tree, env=env,
                       stdout=f, stderr=subprocess.STDOUT, check=True)
    assert sha(lock) == before
    doc = json.loads((E / 'C/out.llbc').read_text())
    assert doc.get('has_errors') is False
    del doc
    acmd = [str(tools / 'aeneas'), '-max-recdepth', '16384', '-diagnose-translation', '-sequential', '-no-progress-bar',
            '-backend', 'lean', '-namespace', 'ProverAspis', '-dest', str(E / 'raw'), '-subdir', 'ProverAspis',
            '-split-files', str(E / 'C/out.llbc')]
    with (E / 'aeneas.log').open('w') as f:
        subprocess.run(['/usr/bin/time', '-v', '-o', str(E / 'aeneas.time')] + acmd, stdout=f,
                       stderr=subprocess.STDOUT, check=True)
    (E / 'identity.json').write_text(json.dumps(dict(source_revision=record['source_revision'],
                                                     llbc_sha256=sha(E / 'C/out.llbc'), lock_unchanged=True,
                                                     has_errors=False, release_quick=p.endswith('quick'),
                                                     tools=tool_hashes), indent=2) + '\n')
    print(p, 'emission succeeded', flush=True)


if __name__ == '__main__':
    main()
