#!/usr/bin/env python3
"""Protocol-level sumcheck coefficient trim overlay on top of F5H (8-ary, 4-ary, or 2-ary).

Omits one algebraically redundant coefficient per round message wherever the
verifier can reconstruct it uniquely from the prior running claim:
  1. Ten semantic sumcheck rounds (rows 17..=26, degree 27): omit linear
     coefficient c1; send 27 coefficients [c0, c2, ..., c27] (540 B/round vs
     560 B/round, -200 B total). Verifier reconstructs
         c1 = running - 2*c0 - sum_{j=2}^{27} c_j.
  2. Two opening fold relation rounds (round0, round1, degree 6): omit c4;
     send 6 coefficients [c0, c1, c2, c3, c5, c6] (120 B/round vs 140 B/round,
     -40 B total). Verifier reconstructs
         c4 = claim * QUARTER - c0.
  3. Final six quadratic sumcheck rounds (certificate): already omit c1 and
     send [c0, c2] (240 B total); unchanged.

Total proof-size reduction: -240 bytes. Preserves soundness and zero-knowledge
bijectively (each trimmed message space is in bijection with the accepting
untrimmed round messages conditioned on the already-absorbed running claim).

Applies cleanly on top of F5H (8-ary) OR F5H + arity_merkle.py <4|2>.
"""
from pathlib import Path
import re


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


TRIMMED_WIDE_ROUND_RS = r'''#[inline(never)]
pub fn wide_round_f5(bytes: &[u8], running: F, alpha: F) -> Result<F, Error> {
    if bytes.len() != 27 * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut p = [[0u64; 5]; 28];
    let mut sums = [0u64; 5];
    let mut bad = 0u32;
    for (idx, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        let slot = if idx == 0 { 0 } else { idx + 1 };
        p[slot] = [l0 as u64, l1 as u64, l2 as u64, l3 as u64, l4 as u64];
        sums[0] += p[slot][0];
        sums[1] += p[slot][1];
        sums[2] += p[slot][2];
        sums[3] += p[slot][3];
        sums[4] += p[slot][4];
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    // Reconstruct omitted linear coefficient c1 = running - 2*c0 - sum_{j=2}^{27} c_j.
    let mut k = 0;
    while k < 5 {
        let s = red_u64(sums[k] + p[0][k]);
        let c1 = if running.0[k] >= s {
            running.0[k] - s
        } else {
            running.0[k] + P_U32 - s
        };
        p[1][k] = c1 as u64;
        k += 1;
    }
    let b0 = alpha.0[0] as u64;
    let b1 = alpha.0[1] as u64;
    let b2 = alpha.0[2] as u64;
    let b3 = alpha.0[3] as u64;
    let b4 = alpha.0[4] as u64;
    let mut a = p[27];
    let mut j = 27;
    while j > 0 {
        j -= 1;
        let a0 = a[0];
        let a1 = a[1];
        let a2 = a[2];
        let a3 = a[3];
        let a4 = a[4];
        let c0 = fold_m31(a0 * b0);
        let c1 = fold_m31(a0 * b1 + a1 * b0);
        let c2 = fold_m31(a0 * b2 + a1 * b1 + a2 * b0);
        let c3 = fold_m31(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let c4 = fold_m31(fold_m31(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) + a4 * b0);
        let c5 = fold_m31(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let c6 = fold_m31(a2 * b4 + a3 * b3 + a4 * b2);
        let c7 = fold_m31(a3 * b4 + a4 * b3);
        let c8 = fold_m31(a4 * b4);
        let pj = p[j];
        a = [
            red1(c0 + 6 * c5 + pj[0]) as u64,
            red1(c1 + c5 + 6 * c6 + pj[1]) as u64,
            red1(c2 + c6 + 6 * c7 + pj[2]) as u64,
            red1(c3 + c7 + 6 * c8 + pj[3]) as u64,
            red1(c4 + c8 + pj[4]) as u64,
        ];
    }
    let out = [a[0] as u32, a[1] as u32, a[2] as u32, a[3] as u32, a[4] as u32];
    if out[0] >= P_U32 || out[1] >= P_U32 || out[2] >= P_U32 || out[3] >= P_U32 || out[4] >= P_U32 {
        return Err(Error::Semantic);
    }
    Ok(F(out))
}'''


TRIMMED_FINISH_RELATION_RS = r'''#[inline(never)]
fn finish_relation_round_f5(round_bytes: &[u8], alpha: F, claim: F) -> Result<F, Error> {
    let c0 = field_f(round_bytes, 0);
    let c1 = field_f(round_bytes, 1);
    let c2 = field_f(round_bytes, 2);
    let c3 = field_f(round_bytes, 3);
    // Reconstruct omitted c4 from c0 + c4 = claim * QUARTER.
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_f(round_bytes, 4);
    let c6 = field_f(round_bytes, 5);
    let acc = c6
        .mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0);
    Ok(acc)
}'''


def main() -> None:
    probe_src = Path("crates/aspis-r1-cost-probe/src")

    # 1. Patch f5w24_format.rs
    fmt_path = probe_src / "f5w24_format.rs"
    fmt = fmt_path.read_text()

    # Update MAGIC and DOMAIN_TAG cleanly regardless of base arity (H1->HT, Q1->QT, B1->BT)
    m_magic = re.search(r'pub const MAGIC: &\[u8; 8\] = b"(ASPIS5[HQB])1";', fmt)
    assert m_magic, "Could not find untrimmed MAGIC in f5w24_format.rs"
    fmt = rep_once(
        fmt,
        m_magic.group(0),
        f'pub const MAGIC: &[u8; 8] = b"{m_magic.group(1)}T";',
    )
    m_dom = re.search(r'pub const DOMAIN_TAG: &\[u8\] = b"(v2-quintic-f5h[^"]*)";', fmt)
    assert m_dom and not m_dom.group(1).endswith("-trim"), "Unexpected DOMAIN_TAG"
    fmt = rep_once(
        fmt,
        m_dom.group(0),
        f'pub const DOMAIN_TAG: &[u8] = b"{m_dom.group(1)}-trim";\n'
        "pub const SEM_ROUND_COEFFS: usize = 27;\n"
        "pub const FOLD_ROUND_COEFFS: usize = 6;",
    )
    fmt = rep_once(
        fmt,
        "pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 28 * 5 + 32 + 20 + 10 * (28 * F_BYTES) + (4 * COLS * F_BYTES);",
        "pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 28 * 5 + 32 + 20 + 10 * (SEM_ROUND_COEFFS * F_BYTES) + (4 * COLS * F_BYTES);",
    )
    fmt = rep_once(
        fmt,
        "pub const ROUND_BYTES: usize = 7 * F_BYTES; // 140",
        "pub const ROUND_BYTES: usize = FOLD_ROUND_COEFFS * F_BYTES; // 120",
    )
    fmt = rep_once(
        fmt,
        "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_224);\n"
        "const _: () = assert!(SEMANTIC_BYTES == 9_434);",
        "const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_024);\n"
        "const _: () = assert!(SEMANTIC_BYTES == 9_234);",
    )
    m_pb = re.search(r"const _: \(\) = assert!\(PROOF_BYTES == ([0-9_]+)\);", fmt)
    assert m_pb, "Could not find PROOF_BYTES assert"
    old_pb = int(m_pb.group(1).replace("_", ""))
    new_pb = old_pb - 240
    fmt = rep_once(
        fmt,
        m_pb.group(0),
        f"const _: () = assert!(PROOF_BYTES == {new_pb:_});",
    )
    fmt = rep_once(
        fmt,
        "        17..=26 => Some((2, 28 * F_BYTES)),",
        "        17..=26 => Some((2, SEM_ROUND_COEFFS * F_BYTES)),",
    )
    fmt_path.write_text(fmt)

    # 2. Patch f5w24_verify.rs
    ver_path = probe_src / "f5w24_verify.rs"
    ver = ver_path.read_text()
    wr_start = ver.index("#[inline(never)]\npub fn wide_round_f5(")
    wr_end = ver.index("\n\n#[inline(never)]\npub fn read_state_f5<", wr_start)
    ver = ver[:wr_start] + TRIMMED_WIDE_ROUND_RS + ver[wr_end:]
    ver = rep_once(
        ver,
        "    for row in 17..27u8 {\n        let end = at + 5 + 28 * F_BYTES;",
        "    for row in 17..27u8 {\n        let end = at + 5 + 27 * F_BYTES;",
    )
    ver_path.write_text(ver)

    # 3. Patch f5w24_one_tx.rs
    otx_path = probe_src / "f5w24_one_tx.rs"
    otx = otx_path.read_text()
    fr_start = otx.index("#[inline(never)]\nfn finish_relation_round_f5(")
    fr_end = otx.index("\n\n#[inline(never)]\nfn final_rounds_f5<", fr_start)
    otx = otx[:fr_start] + TRIMMED_FINISH_RELATION_RS + otx[fr_end:]
    otx_path.write_text(otx)

    # 4. Patch f5w24_prover.rs
    pr_path = probe_src / "f5w24_prover.rs"
    pr = pr_path.read_text()
    pr = rep_once(
        pr,
        "        let mut payload = Vec::with_capacity(28 * F_BYTES);\n"
        "        for c in &poly {\n"
        "            payload.extend_from_slice(&c.to_le_bytes());\n"
        "        }",
        "        let mut payload = Vec::with_capacity(27 * F_BYTES);\n"
        "        payload.extend_from_slice(&poly[0].to_le_bytes());\n"
        "        for c in &poly[2..] {\n"
        "            payload.extend_from_slice(&c.to_le_bytes());\n"
        "        }",
    )
    pr = rep_once(
        pr,
        "    let c0 = round_poly_f5(&q, &weights);\n"
        "    let c0_bytes = encode_f_slice(&c0);",
        "    let c0 = round_poly_f5(&q, &weights);\n"
        "    let c0_bytes = encode_f_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);",
    )
    pr = rep_once(
        pr,
        "    let c1 = round_poly_f5(&q1, &w1);\n"
        "    let c1_bytes = encode_f_slice(&c1);",
        "    let c1 = round_poly_f5(&q1, &w1);\n"
        "    let c1_bytes = encode_f_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);",
    )
    pr_path.write_text(pr)

    print(
        f"Applied arity_trim.py cleanly (PROOF_BYTES={old_pb} -> {new_pb}, "
        "10 semantic rounds -200 B, round0/round1 -40 B)."
    )


if __name__ == "__main__":
    main()
