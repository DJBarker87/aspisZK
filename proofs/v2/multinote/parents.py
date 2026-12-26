"""Instantiate PIN-5 binary hash calls at each query count for the synthetic benchmark."""
from pathlib import Path

root = Path('src')
lib = (root/'programs/r1-cost-probe/src/lib.rs').read_text()
body = (root/'crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs').read_text()
kernel = lib[lib.index('#[derive(Clone, Copy)]'):lib.index('#[cfg(not(feature="no-entrypoint"))]')]
kernel += body[body.index('#[repr(C, align(8))]\n#[derive(Clone, Copy)]\nstruct PrefixedNode'):
               body.index('#[inline(always)]\nfn batch_leaf_into_f5')]
kernel += body[body.index('#[inline(always)]\nfn parent_level'):body.index('#[inline(always)]\nfn strict_order')].replace(
    '<H: Digest32>', '<H: Digest32, const QUERIES: usize>')
source = Path('multinote/parents.rs').read_text().replace('// PINNED_KERNELS',kernel)
(root/'programs/twoin-bench/src/lib.rs').write_text(source)
