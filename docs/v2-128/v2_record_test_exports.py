#!/usr/bin/env python3
"""Host-only test export overlay for REVIEW-BINCU.md §5 item 7 unit coverage.

Adds `#[cfg(feature = "prover")]` wrappers `verify_parents_pair_f5` and
`merged_tree_check_f5` to `crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs`.
Because SBF verifier builds never enable `feature = "prover"`, this changes
zero bytes of the SBF verifier ELF while allowing `v2_record_fixture` to test
`verify_parents_pair_prefixed_f5` and `merged_tree_f5` directly.
"""

from pathlib import Path
import sys


WRAPPERS = r'''
#[cfg(feature = "prover")]
pub fn verify_parents_pair_f5<H: Digest32>(
    hash: H,
    root0: &[u8; 32],
    root1: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val0: &mut [[u8; 32]; QUERIES],
    val1: &mut [[u8; 32]; QUERIES],
    n: usize,
    nodes0: &[u8],
    nodes1: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES {
        return Err(Error::Parse);
    }
    let mut buf_a0 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    let mut buf_a1 = [PrefixedNode::new_parent_prefixed(); QUERIES];
    for i in 0..n {
        buf_a0[i].0[8..40].copy_from_slice(&val0[i]);
        buf_a1[i].0[8..40].copy_from_slice(&val1[i]);
    }
    verify_parents_pair_prefixed_f5(hash, root0, root1, ix, &mut buf_a0, &mut buf_a1, n, nodes0, nodes1)
}

#[cfg(feature = "prover")]
pub fn merged_tree_check_f5<H: Digest32>(
    proof: &[u8],
    queries: &[u32; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(queries);
    if tree == 2 {
        for k in &mut keys {
            *k = ((*k >> 10) << 8) | (*k & 255);
        }
    }
    merged_tree_f5(proof, &keys, root, tree, hash)
}
'''


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    p = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    s = p.read_text()
    assert "pub fn verify_parents_pair_f5" not in s, "already patched"
    p.write_text(s + "\n" + WRAPPERS)
    print("v2_record_test_exports.py applied cleanly to f5w24_one_tx.rs (prover-cfg only)")


if __name__ == "__main__":
    main()
