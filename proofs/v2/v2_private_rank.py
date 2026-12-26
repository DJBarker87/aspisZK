"""Apply to a fresh prepare_v2_zkfix.sh source directory."""
from hashlib import sha256
from pathlib import Path
import sys


def apply(root):
    src = root / "crates/aspis-r1-cost-probe/src"
    rank = src / "f5w24_rank.rs"
    prover = src / "f5w24_prover.rs"
    for path, digest in [
        (rank, "f920268394ae9aad338b85c47047f7d75c1df135289b80c2a67da2f71fe03776"),
        (prover, "5936e9d023341958afa59061516895b77e051d6376f6fbf25b34f4e76290a614"),
    ]:
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"expected pinned zkfix input for {path.name}")

    r = rank.read_text()
    r = r[:r.index("//! 2.")] + """//! 2. Cumulative ranks on spare D, selected D, inactive helpers and active helpers.
//!    The two helper multipliers must also be independent over F.
//! 3. Per-column M31 trace guard across all 27 base columns (27 x 119).
""" + r[r.index("\nuse alloc"):]
    r = r[:r.index("pub fn hiding_rank")] + """pub fn hiding_rank_f5(r: [usize; 4], a: G, b: G) -> bool {
    a.lo.mul(b.hi) != a.hi.mul(b.lo) && r[1] == r[0] + 1 && r[3] == r[2]
}
""" + r[r.index("\nfn basis_m31"):]
    r = r[:r.index("/// Joint (H1")] + """/// At 21 queries the matrix has 600 rows and 3,072 columns.
/// Group sizes in elimination order are 744, 280, 1,634 and 414.
""" + r[r.index("pub fn ranks_joint_g"):]
    r = r.replace(") -> [usize; 3]", ") -> [usize; 4]", 1)
    r = r.replace("if active(j % 1024) { 2 } else { 0 }",
                  "if active(j % 1024) { 3 } else { 2 }")
    r = r.replace("NCOLS, &classes, 3);", "NCOLS, &classes, 4);")
    r = r.replace("[res[0], res[1], res[2]]", "[res[0], res[1], res[2], res[3]]")
    r = r.replace("([usize; 3], [usize; 27])", "([usize; 4], [usize; 27])")
    r = r.replace("!hiding_rank_f5(r)", "!hiding_rank_f5(r, g[27], g[28])")
    r = r.replace("68 individual query fibre rows (204", "84 individual query fibre rows (252")
    r = r.replace("68 batched folded-query rows in G (136", "84 batched folded-query rows in G (168")
    p = prover.read_text().replace("[usize; 3]", "[usize; 4]").replace("rank_triple", "ranks")
    p = p.replace("!hiding_rank_f5(ranks)", "!hiding_rank_f5(ranks, gp[27], gp[28])")
    p = p.replace("520 x 3,072", "600 x 3,072")
    for path, text in [(rank, r), (prover, p)]:
        path.write_text(text)
        print(sha256(path.read_bytes()).hexdigest(), "  ", path.relative_to(root), sep="")


if __name__ == "__main__":
    apply(Path(sys.argv[1]))
