#!/usr/bin/env python3
"""Overlay B3 for native quintic F: 29-column width-24 F-linear rank guard and prover.

Transforms Phase A `f5_rank.rs` and `f5_prover.rs` into:
  - `crates/aspis-r1-cost-probe/src/f5w24_rank.rs` (207 active copy rows, 280 selected mask, 1,561 spare)
  - `crates/aspis-r1-cost-probe/src/f5w24_prover.rs` (27 base M31 cols + H + D, active rank guard)

Leaves all Phase A (`f5_*`) and release modules untouched.
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:120]!r}"
    return s.replace(old, new, 1)


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    if new in s:
        return
    path.write_text(rep_once(s, old, new))


def main() -> None:
    src = Path("crates/aspis-r1-cost-probe/src")

    # 1. f5w24_rank.rs
    rk = (src / "f5_rank.rs").read_text()
    rk = rk.replace("crate::f5_weights", "crate::f5w24_weights")
    rk = rk.replace("PointWeightsF5", "PointWeightsF5W24")
    rk = rep_once(
        rk,
        "    assert_eq!((0..1024).filter(|&j| active(j)).count(), 214);",
        "    assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);",
    )
    (src / "f5w24_rank.rs").write_text(rk)

    # 2. f5w24_prover.rs
    pr = (src / "f5_prover.rs").read_text()
    pr = pr.replace("crate::f5_format", "crate::f5w24_format")
    pr = pr.replace("crate::f5_one_tx", "crate::f5w24_one_tx")
    pr = pr.replace("crate::f5_rank", "crate::f5w24_rank")
    pr = pr.replace("crate::f5_verify", "crate::f5w24_verify")
    pr = pr.replace("crate::f5_weights", "crate::f5w24_weights")
    pr = pr.replace("PointWeightsF5", "PointWeightsF5W24")
    pr = rep_once(
        pr,
        "use aspis_prover::state_only_hiding::{\n"
        "    apply_pool_v1_pair_forest_mask_material_v1, InMemoryStateOnlyMaskNonceStore,\n"
        "};\n"
        "use aspis_statement::pool_v1::f5_copy::host_helper::build_pool_v1_pair_forest_copy_helper_f5;\n"
        "use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};\n"
        "use aspis_statement::pool_v1::pool_v1_pair_forest_copy_active_row_masks_v1;\n"
        "use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;\n"
        "use aspis_statement::pool_v1::pair_forest_trace::PoolV1PairForestMergedC1CompilationV1;",
        "use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};\n"
        "use aspis_statement::pool_v1::f5w24_copy::{\n"
        "    build_copy_helper_f5w24, Variant24, ACTIVE_ROW_MASKS_24,\n"
        "};\n"
        "use aspis_statement::pool_v1::f5w24_terminal::terminal_f5w24;\n"
        "use aspis_statement::pool_v1::f5w24_trace::{apply_hiding_noise_24, Trace24};\n"
        "use aspis_statement::pool_v1::f5w24_types::{PairForestTerminalStatement24, PaymentPublic24};",
    )
    pr = pr.replace("base_coeffs: &[[M31; 1024]; 26]", "base_coeffs: &[[M31; 1024]; 27]")
    pr = pr.replace("Vec::with_capacity(26)", "Vec::with_capacity(27)")
    pr = pr.replace("let off = s * C1_POINT_BYTES + 26 * 4;", "let off = s * C1_POINT_BYTES + 27 * 4;")
    pr = pr.replace(
        "b\"UNPROVED:V2:F5:",
        "b\"UNPROVED:V2:F5W24:",
    )

    # Replace prove_f5_attempt signature, trace noise, base_rows, copy helper, terminal calls, and all_coeffs
    pr = rep_once(
        pr,
        "fn prove_f5_attempt<H: Digest32>(\n"
        "    public: Public<'_>,\n"
        "    compiled: &PoolV1PairForestMergedC1CompilationV1,",
        "fn prove_f5w24_attempt<H: Digest32>(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    trace: &Trace24,",
    )
    pr = rep_once(
        pr,
        "    let public_bytes = public.public_bytes().map_err(|_| Error::Semantic)?;",
        "    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;",
    )
    pr = rep_once(
        pr,
        "    let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();\n"
        "    let (reserved, material) = attempt\n"
        "        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(\n"
        "            hash,\n"
        "            binding,\n"
        "            context,\n"
        "            &mut nonce_store,\n"
        "        )\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let mut noised_c1 = compiled.semantic_c1.clone();\n"
        "    let applied = apply_pool_v1_pair_forest_mask_material_v1(&mut noised_c1, material)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let masks = pool_v1_pair_forest_copy_active_row_masks_v1().map_err(|_| Error::Semantic)?;\n"
        "\n"
        "    let d_rows = derive_balanced_d(hash, &reserved.mask_nonce(), &ctx_bytes, &masks);\n"
        "    let h_pad_rows = derive_balanced_h_padding(hash, &reserved.mask_nonce(), &ctx_bytes, &masks);\n"
        "\n"
        "    let base_rows: [[M31; 1024]; 26] = core::array::from_fn(|i| {\n"
        "        let src: &[M31] = if i < 16 {\n"
        "            &noised_c1.c1[i]\n"
        "        } else {\n"
        "            &applied.mask_only_c1[i - 16]\n"
        "        };\n"
        "        src.try_into().unwrap()\n"
        "    });\n"
        "    let base_coeffs: [[M31; 1024]; 26] =\n"
        "        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));\n"
        "    let d_coeffs = Variant::S2.coefficients(&d_rows);\n"
        "\n"
        "    let c1_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, 0x72);",
        "    let _ = (&binding, &attempt);\n"
        "    let mask_nonce = context.mask_nonce;\n"
        "    let mut noised = trace.clone();\n"
        "    apply_hiding_noise_24(&mut noised, raw_hash, &mask_nonce);\n"
        "    let masks = ACTIVE_ROW_MASKS_24;\n"
        "\n"
        "    let d_rows = derive_balanced_d(hash, &mask_nonce, &ctx_bytes, &masks);\n"
        "    let h_pad_rows = derive_balanced_h_padding(hash, &mask_nonce, &ctx_bytes, &masks);\n"
        "\n"
        "    let base_rows: [[M31; 1024]; 27] = core::array::from_fn(|i| noised.base_column_array(i));\n"
        "    let base_coeffs: [[M31; 1024]; 27] =\n"
        "        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));\n"
        "    let d_coeffs = Variant::S2.coefficients(&d_rows);\n"
        "\n"
        "    let c1_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, 0x72);",
    )
    pr = rep_once(
        pr,
        "    let h_active = build_pool_v1_pair_forest_copy_helper_f5(\n"
        "        &compiled.trace,\n"
        "        public.transition().live_snapshot.next_pair_index,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "    )\n"
        "    .map_err(|_| Error::Semantic)?;",
        "    let variant24 = match public.payment {\n"
        "        PaymentPublic24::PrivateTransfer(_) => Variant24::PrivateTransfer,\n"
        "        PaymentPublic24::Withdrawal(_) => Variant24::Withdrawal,\n"
        "    };\n"
        "    let h_active = build_copy_helper_f5w24(\n"
        "        &noised.state,\n"
        "        public.transition.live_snapshot.next_pair_index,\n"
        "        variant24,\n"
        "        wide[13],\n"
        "        wide[14],\n"
        "    );",
    )
    pr = rep_once(
        pr,
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 26 {\n"
        "            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()\n"
        "        } else if l == 26 {\n"
        "            h_rows.to_vec()\n"
        "        } else {\n"
        "            d_rows.to_vec()\n"
        "        }\n"
        "    });",
        "    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()\n"
        "        } else if l == 27 {\n"
        "            h_rows.to_vec()\n"
        "        } else {\n"
        "            d_rows.to_vec()\n"
        "        }\n"
        "    });",
    )
    pr = rep_once(
        pr,
        "            let term = public\n"
        "                .terminal_f5(claims, x, &wide)\n"
        "                .map_err(|_| Error::Semantic)?;",
        "            let term = terminal_f5w24(public, claims, x, &wide)\n"
        "                .map_err(|_| Error::Semantic)?;",
    )
    pr = rep_once(
        pr,
        "    let term_check = public\n"
        "        .terminal_f5(&claims, &alpha, &wide)\n"
        "        .map_err(|_| Error::Semantic)?;",
        "    let term_check = terminal_f5w24(public, &claims, &alpha, &wide)\n"
        "        .map_err(|_| Error::Semantic)?;",
    )
    pr = rep_once(
        pr,
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 26 {\n"
        "            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))\n"
        "        } else if l == 26 {\n"
        "            h_coeffs\n"
        "        } else {\n"
        "            d_coeffs\n"
        "        }\n"
        "    });",
        "    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {\n"
        "        if l < 27 {\n"
        "            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))\n"
        "        } else if l == 27 {\n"
        "            h_coeffs\n"
        "        } else {\n"
        "            d_coeffs\n"
        "        }\n"
        "    });",
    )
    pr = rep_once(pr, "debug_assert_eq!(mask_at(&alpha), extras[27]);", "debug_assert_eq!(mask_at(&alpha), extras[28]);")
    pr = rep_once(
        pr,
        "pub fn prove_f5_fixture_with_ranks(\n"
        "    public: Public<'_>,\n"
        "    compiled: &PoolV1PairForestMergedC1CompilationV1,",
        "pub fn prove_f5w24_fixture_with_ranks(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    trace: &Trace24,",
    )
    pr = rep_once(
        pr,
        "match prove_f5_attempt(public, compiled, &domain, hash, raw_hash, &seed) {",
        "match prove_f5w24_attempt(public, trace, &domain, hash, raw_hash, &seed) {",
    )
    pr = rep_once(
        pr,
        "pub fn prove_f5_fixture(\n"
        "    public: Public<'_>,\n"
        "    compiled: &PoolV1PairForestMergedC1CompilationV1,\n"
        "    variant: Variant,\n"
        "    raw_hash: HashFn,\n"
        "    fixture_seed: &[u8; 32],\n"
        ") -> Result<Vec<u8>, Error> {\n"
        "    prove_f5_fixture_with_ranks(public, compiled, variant, raw_hash, fixture_seed).map(|(p, _, _)| p)\n"
        "}",
        "pub fn prove_f5w24_fixture(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    trace: &Trace24,\n"
        "    variant: Variant,\n"
        "    raw_hash: HashFn,\n"
        "    fixture_seed: &[u8; 32],\n"
        ") -> Result<Vec<u8>, Error> {\n"
        "    prove_f5w24_fixture_with_ranks(public, trace, variant, raw_hash, fixture_seed).map(|(p, _, _)| p)\n"
        "}",
    )
    (src / "f5w24_prover.rs").write_text(pr)

    # Export in lib.rs
    edit_once(
        src / "lib.rs",
        "#[cfg(feature = \"prover\")]\npub mod f5_prover;",
        "#[cfg(feature = \"prover\")]\npub mod f5_prover;\n"
        "#[cfg(feature = \"prover\")]\npub mod f5w24_rank;\n"
        "#[cfg(feature = \"prover\")]\npub mod f5w24_prover;",
    )
    print("Applied f5w24_prover.py cleanly.")


if __name__ == "__main__":
    main()
