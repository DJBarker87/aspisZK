"""Apply the service and CLI changes to a clean copy of the PIN-5 workspace."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def check(path, expected):
    if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"unexpected overlay input: {path.name}")


def apply(root):
    if root == HERE.parents[2]:
        raise SystemExit("use a separate build tree")
    service = root / "v2-wallet-service"
    cli = root / "docs/v2-128/cli-wallet/src/main.rs"
    manifest = service / "Cargo.toml"
    lock = root / "Cargo.lock"
    check(lock, "972047c525cd2eb6a1d446856c029afa4e7ba53d37111847f9ae895c0b3105fd")
    check(manifest, "734d56ad7c6a93cb4217f91a568873ba070ee70bb1cd36b14a035c27d3500b25")
    check(cli, "b53f773847b3167c12e245150732f636e52c011ea4d0902c8781194e2cdfabee")
    check(service / "src/lib.rs", "84d7c261ed955df241c77a165cecb0152e6ff23bd241fb6570a16333001193a2")
    check(service / "src/bin/relayer_v2.rs", "c7c60acf4c454308bfd5b83e75ce5813947e96f3dbff0f6c1fceeff62b9a26fa")
    check(service / "src/bin/cosigner_v2.rs", "ac03d20c9c8cbe2d73b45bbcd03fe7b1031aac8b196f0a50531cfd4a60cb0d13")
    base = HERE.parent / "hardenwire/service"
    files = [line.split() for line in (HERE / "inputs.sha256").read_text().splitlines()]
    for digest, name in files:
        check(base / name, digest)
    # Preserve the complete destination lookup and its tests from the current release.
    lib = service / "src/lib.rs"
    current = lib.read_text()
    marker = "#[cfg(test)]\nmod hardening_integration_tests"
    merged = (base / "src/lib.rs").read_text().split(marker)[0] + current[current.index("// BEGIN account-facts"):]
    for _, name in files:
        if name != "src/lib.rs":
            shutil.copyfile(base / name, service / name)
    lib.write_text(merged)
    for name in ("transport.rs", "checks.rs"):
        shutil.copyfile(HERE / name, service / "src" / name)
    # Prevent discovery of the parent checkout when the copy sits inside a worktree.
    env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(root.parent))
    subprocess.run(["git", "apply", "--directory=v2-wallet-service", str(HERE / "service.patch")],
                   cwd=root, env=env, check=True)
    subprocess.run(["git", "apply", "--directory=docs/v2-128/cli-wallet",
                    str(HERE / "wallet.patch")], cwd=root, env=env, check=True)
    manifest.write_text(manifest.read_text() + '''
reqwest = { workspace = true }
rustls = { version = "=0.23.41", default-features = false, features = ["ring", "std", "tls12"] }
''')
    head, body = lock.read_text().split('name = "v2-wallet-service"')
    lock.write_text(head + 'name = "v2-wallet-service"' +
                    body.replace(' "serde_json",', ' "reqwest",\n "rustls",\n "serde_json",', 1))

    for line in (HERE / "outputs.sha256").read_text().splitlines():
        digest, name = line.split()
        check(root / name, digest)


def fixture_setup(root):
    """Build a simulator-only setup tool with retained SPL account keys."""
    src = root / "v2-wallet-service/src/bin/setup_v2.rs"
    check(src, "baa03143b8bf62f256b6528ebc24c72222dbb845aa7ca780da54a531f4fd3187")
    text = src.read_text()
    for name, variable, tag in (("mint_kp", "seed", '"mint"'), ("da_kp", "da_seed", '"authority"'),
                                ("kp", "s", "tag")):
        begin = text.index(f"let mut {variable} = [0u8; 32];", text.index("if is_spl {"))
        end = text.index(";", text.index(f"let {name} = SigningKey::", begin)) + 1
        text = (text[:begin] + f'let {name} = load_key(&key_dir.join({tag}));' + text[end:])
    fixture = src.with_name("fixture_setup.rs")
    fixture.write_text(text)
    check(fixture, "4f9b142bce7a807b511ebcdb4f37e67f9627a866edb90d375d7c7defc48a9498")


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve()
    apply(root)
    if "--fixtures" in sys.argv[2:]:
        fixture_setup(root)
