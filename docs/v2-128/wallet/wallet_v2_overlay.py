#!/usr/bin/env python3
"""Reproducible Python overlay assembling the Aspis V2 browser wallet and local
V2 relayer/setup/keeper service on top of a reconstructed V2-PIN-5 + AspisV2Prover tree.

Leaves ALL V1 wallet files (`demo-solflare-browser/`, `crates/aspis-wallet/`,
`crates/aspis-pool-wallet-v1/`, `crates/aspis-pq-notes/`) and ALL verifier SBF
files untouched.
"""
from pathlib import Path
import shutil
import sys


NONCE_STORE_WRAPPER = '''
/// Production browser/wallet V2 prover with durable nonce reservation before every attempt.
///
/// Draws a fresh 32-byte seed from the platform CSPRNG (`getrandom` / `crypto.getRandomValues`)
/// on every attempt and reserves `(SHA-256(public_statement), seed)` in the caller's durable
/// nonce store BEFORE touching the prover trace. Fails closed (`Error::Entropy`) if entropy
/// fails or the nonce store refuses or reports a duplicate reservation.
pub fn prove_f5w24_with_nonce_store<F>(
    public: &PairForestTerminalStatement24,
    trace: &Trace24,
    variant: Variant,
    mut reserve: F,
) -> Result<(Vec<u8>, [usize; 4], u8), Error>
where
    F: FnMut(&[u8; 32], &[u8; 32]) -> bool,
{
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let pub_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    let hash = Host;
    let stmt_hash = hash.digest(&[&pub_bytes]);
    let shared1024 = SharedLoPoints::new(STREAM_BLOCK)?;
    let shared256 = SharedLoPoints::new(SUBTREE_LEAVES)?;
    for attempt in 0..MAX_ATTEMPTS {
        let mut seed = [0u8; 32];
        getrandom::fill(&mut seed).map_err(|_| Error::Entropy)?;
        if !reserve(&stmt_hash, &seed) {
            return Err(Error::Entropy);
        }
        match prove_f5w24_attempt(public, trace, &shared1024, &shared256, hash, &seed) {
            Ok((proof, ranks)) => return Ok((proof, ranks, attempt)),
            Err(Error::Rejected) => continue,
            Err(e) => return Err(e),
        }
    }
    Err(Error::AttemptsExhausted)
}
'''


def patch_prover_nonce_store(root: Path, wallet_src_dir: Path) -> None:
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_prover.rs"
    text = p.read_text()
    changed = False
    if "pub fn prove_f5w24_with_nonce_store" not in text:
        anchor = "pub fn prove_f5w24_with_ranks("
        assert text.count(anchor) == 1, f"expected 1 match for {anchor} in {p}"
        text = text.replace(anchor, NONCE_STORE_WRAPPER + "\n" + anchor, 1)
        changed = True
    session_patch = (wallet_src_dir / "prover_session_patch.rs").read_text()
    if "pub struct ProverSessionC1" not in text:
        text = text + "\n" + session_patch
        changed = True
    if changed:
        p.write_text(text)


def copy_tree(src: Path, dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    shutil.copytree(src, dst)


def apply(tree_root: Path, wallet_src_dir: Path) -> None:
    patch_prover_nonce_store(tree_root, wallet_src_dir)

    # 1. Assemble v2-browser-wallet/ crate
    bw = tree_root / "v2-browser-wallet"
    if bw.exists():
        shutil.rmtree(bw)
    bw.mkdir(parents=True)
    shutil.copy2(wallet_src_dir / "Cargo.toml", bw / "Cargo.toml")
    shutil.copy2(tree_root / "demo-solflare-browser/Cargo.lock", bw / "Cargo.lock")
    copy_tree(wallet_src_dir / "src", bw / "src")
    copy_tree(wallet_src_dir / "test", bw / "test")

    # 2. Assemble v2-browser-wallet/web/ from shared V1 UI helpers + dedicated V2 modules.
    # V2 overrides (balance.js, flow-worker.js, guards-worker.js, index.html, keys.js,
    # ordinary.js, page.js, rpc_bridge.js) are copied directly from wallet/web/.
    v1_web = tree_root / "demo-solflare-browser/web"
    v2_web = bw / "web"
    v2_web.mkdir(parents=True)
    for name in [
        "dupnf.js",
        "progress.js",
        "qr-scan.js",
        "ui.css",
        "preview.js",
        "pq-address.js",
        "provider-test.js",
        "worker.js",
    ]:
        src_file = v1_web / name
        if src_file.exists():
            content = src_file.read_text()
            if name in ("pq-address.js", "provider-test.js", "worker.js"):
                content = content.replace("./pkg/demo_solflare_browser.js", "./pkg/v2_browser_wallet.js")
            if name == "worker.js":
                content = content.replace("'aspis-rpc-bridge'", "'aspis-v2-rpc-bridge'")
            (v2_web / name).write_text(content)
    if (v1_web / "vendor").exists():
        copy_tree(v1_web / "vendor", v2_web / "vendor")

    # Overlay dedicated V2 web files and unit tests
    for p in (wallet_src_dir / "web").iterdir():
        if p.is_file():
            shutil.copy2(p, v2_web / p.name)
    if (wallet_src_dir / "test").exists():
        copy_tree(wallet_src_dir / "test", bw / "test")
    shutil.copy2(wallet_src_dir / "demo_server_v2.py", bw / "demo_server_v2.py")

    # 3. Assemble v2-wallet-service/ native binary crate (setup_v2 + relayer_v2)
    svc = tree_root / "v2-wallet-service"
    if svc.exists():
        shutil.rmtree(svc)
    copy_tree(wallet_src_dir / "service", svc)
    shutil.copy2(tree_root / "demo-solflare-browser/Cargo.lock", svc / "Cargo.lock")

    print(f"Applied Aspis V2 wallet overlay to {tree_root}")


if __name__ == "__main__":
    tree = Path(sys.argv[1]).resolve()
    wdir = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else Path(__file__).resolve().parent
    apply(tree, wdir)
