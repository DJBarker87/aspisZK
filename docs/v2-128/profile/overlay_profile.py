#!/usr/bin/env python3
"""Self-contained SBF v3 CU phase-bracketing overlay for Aspis V2 ASQ2.

Applies `bincu_mark` static-syscall markers (`sol_log_64_` + `sol_log_compute_units_`
with magic `0x42494e43`) to a disposable copy of a reconstructed V2 source tree
(`V2-PIN-2` or `V2-PIN-3`). Never apply to a pinned/release tree.
"""
from pathlib import Path
import sys

HELPER_PUB = '''
#[inline(never)]
pub(crate) fn bincu_mark(id: u64) {
    #[cfg(target_os = "solana")]
    unsafe {
        let sol_log_64_: extern "C" fn(u64, u64, u64, u64, u64) = core::mem::transmute(1546269048usize);
        let sol_log_compute_units_: extern "C" fn() = core::mem::transmute(1387942038usize);
        sol_log_64_(0x42494e43, id, 0, 0, 0);
        sol_log_compute_units_();
    }
    #[cfg(not(target_os = "solana"))]
    let _ = id;
}
'''

HELPER_PRIV = HELPER_PUB.replace("pub(crate) fn bincu_mark", "fn bincu_mark")


def edit(root: Path, rel: str, edits: list[tuple[str, str]], add_helper: str = "") -> None:
    p = root / rel
    s = p.read_text()
    for a, b in edits:
        cnt = s.count(a)
        assert cnt == 1, f"{rel}: expected 1 match, got {cnt} for:\n{a}"
        s = s.replace(a, b, 1)
    if add_helper and "fn bincu_mark(" not in s:
        s = s + add_helper
    p.write_text(s)


def main() -> None:
    if len(sys.argv) < 2:
        raise SystemExit("usage: overlay_profile.py <scratch-source-root>")
    root = Path(sys.argv[1]).resolve()

    # 1. Verifier program entrypoint
    edit(
        root,
        "programs/r1-cost-probe/src/lib.rs",
        [
            (
                '            if data.len() >= 4 && &data[..4] == b"ASQ2" {\n'
                '                let output = r1_pool_adapter_w24::process_w24(program_id, accounts, data)?;\n'
                '                set_return_data_v1(&output);\n'
                '                return Ok(());\n'
                '            }',
                '            if data.len() >= 4 && &data[..4] == b"ASQ2" {\n'
                '                bincu_mark(1);\n'
                '                bincu_mark(2);\n'
                '                let output = r1_pool_adapter_w24::process_w24(program_id, accounts, data)?;\n'
                '                bincu_mark(90);\n'
                '                set_return_data_v1(&output);\n'
                '                bincu_mark(91);\n'
                '                return Ok(());\n'
                '            }',
            ),
        ],
        HELPER_PUB,
    )

    # 2. Verifier Pool adapter (rewritten V2-PIN-2 form)
    edit(
        root,
        "programs/r1-cost-probe/src/r1_pool_adapter_w24.rs",
        [
            (
                "    let current_slot = Clock::get()?.slot;\n"
                "    let deployment_domain = auth_master_and_registry_w24(",
                "    crate::bincu_mark(10);\n"
                "    let current_slot = Clock::get()?.slot;\n"
                "    let deployment_domain = auth_master_and_registry_w24(",
            ),
            (
                "    check_checkpoint_w24(&pool_key, &req, master_acct.key, &deployment_domain, checkpoint_acct)?;\n\n"
                "    let proof_data = match proof_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };\n"
                "    let lane_data = match lane_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };",
                "    check_checkpoint_w24(&pool_key, &req, master_acct.key, &deployment_domain, checkpoint_acct)?;\n"
                "    crate::bincu_mark(11);\n\n"
                "    let proof_data = match proof_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };\n"
                "    let lane_data = match lane_acct.try_borrow_data() { Ok(v) => v, Err(e) => return Err(e) };",
            ),
            (
                "    f5w24_one_tx::verify_unobserved_with_slices(\n"
                "        &stmt,\n"
                "        Some(slices),\n"
                "        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],\n"
                "        super::SolanaDigest,\n"
                "    )\n"
                "    .map_err(super::error)?;\n\n"
                "    encode_result_w24(&req, live_seq, pay_bytes, afterstate_bytes)",
                "    crate::bincu_mark(12);\n"
                "    f5w24_one_tx::verify_unobserved_with_slices(\n"
                "        &stmt,\n"
                "        Some(slices),\n"
                "        &proof_data[TREE_STATE_24_BYTES..TREE_STATE_24_BYTES + PROOF_BYTES_24],\n"
                "        super::SolanaDigest,\n"
                "    )\n"
                "    .map_err(super::error)?;\n"
                "    crate::bincu_mark(89);\n\n"
                "    encode_result_w24(&req, live_seq, pay_bytes, afterstate_bytes)",
            ),
        ],
    )

    # 3. Verifier semantic transcript & PreparedF5W24 (rewritten V2-PIN-2 form)
    edit(
        root,
        "crates/aspis-r1-cost-probe/src/f5w24_verify.rs",
        [
            (
                "    let root = &sem_prefix[..32];\n    let mut state = if let Some(s) = slices {",
                "    bincu_mark(20);\n    let root = &sem_prefix[..32];\n    let mut state = if let Some(s) = slices {",
            ),
            (
                "    let mut wide = [F::ZERO; 17];",
                "    bincu_mark(21);\n    let mut wide = [F::ZERO; 17];",
            ),
            (
                "    for row in 0..27u8 {\n"
                "        match read_row(row, sem_prefix, at, hash, state, running) {",
                "    for row in 0..27u8 {\n"
                "        if row == 17 { bincu_mark(22); }\n"
                "        match read_row(row, sem_prefix, at, hash, state, running) {",
            ),
            (
                "    let tail = &sem_prefix[at..];\n"
                "    let payload27 = parse_record_f5(27, tail)?;\n"
                "    let values = decode_f_slice(payload27, 4 * COLS)?;",
                "    bincu_mark(23);\n"
                "    let tail = &sem_prefix[at..];\n"
                "    let payload27 = parse_record_f5(27, tail)?;\n"
                "    let values = decode_f_slice(payload27, 4 * COLS)?;\n"
                "    bincu_mark(24);",
            ),
            (
                "    let terminal = terminal_f5w24(public, claims, &alpha, &wide)\n"
                "        .map_err(|_| Error::Semantic)?;",
                "    let terminal = terminal_f5w24(public, claims, &alpha, &wide)\n"
                "        .map_err(|_| Error::Semantic)?;\n"
                "    bincu_mark(29);",
            ),
            (
                "        let (z, state) = match sample_ood_f_simul(state, r27, hash) { Some(v) => v, None => return Err(Error::Semantic) };",
                "        bincu_mark(30);\n"
                "        let (z, state) = match sample_ood_f_simul(state, r27, hash) { Some(v) => v, None => return Err(Error::Semantic) };\n"
                "        bincu_mark(31);",
            ),
            (
                "        let mut t = TranscriptF5::new(hash, state, Variant::S2);\n"
                "        *g = t.sample_affine_g(30, ood_bytes);\n"
                "        let kappa = t.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false);\n"
                "        let alpha0 = t.scalar_g(32, round0, false);\n"
                "        let alpha1 = t.scalar_g(33, folded_and_r1, false);\n"
                "        let queries = t.queries(34, final_message)?;\n"
                "        let rho = t.scalar_f(35, &[], false);\n\n"
                "        let claim = batch_parts_and_horner_g_commuted(g, &values, ood_bytes, inactive, kappa);",
                "        let mut t = TranscriptF5::new(hash, state, Variant::S2);\n"
                "        *g = t.sample_affine_g(30, ood_bytes);\n"
                "        bincu_mark(32);\n"
                "        let kappa = t.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false);\n"
                "        let alpha0 = t.scalar_g(32, round0, false);\n"
                "        let alpha1 = t.scalar_g(33, folded_and_r1, false);\n"
                "        let queries = t.queries(34, final_message)?;\n"
                "        let rho = t.scalar_f(35, &[], false);\n"
                "        bincu_mark(33);\n\n"
                "        let claim = batch_parts_and_horner_g_commuted(g, &values, ood_bytes, inactive, kappa);\n"
                "        bincu_mark(34);",
            ),
        ],
        HELPER_PRIV,
    )

    # 4. Terminal AIR breakdown
    edit(
        root,
        "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs",
        [
            ("    let sel = Selectors24::boxed_at_point(alpha);", "    bincu_mark(25);\n    let sel = Selectors24::boxed_at_point(alpha);"),
            ("    let semantic = semantic_packed_24(stmt, &openings, &sel);", "    bincu_mark(26);\n    let semantic = semantic_packed_24(stmt, &openings, &sel);\n    bincu_mark(27);"),
            ("    let p_theta = Prepared::new(wide[12]);", "    bincu_mark(28);\n    let p_theta = Prepared::new(wide[12]);"),
        ],
        HELPER_PRIV,
    )

    # 5. One-tx verifier opening / sumcheck / Merkle breakdown
    edit(
        root,
        "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs",
        [
            (
                "    parse_shape_f5(proof)?;\n"
                "    canonical_scan_f5(proof)?;\n"
                "    let mut g = [G::ZERO; COLS];\n"
                "    let p = PreparedF5W24::from_proof_with_slices(public, slices, proof, hash, &mut g)?;\n"
                "    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;\n"
                "    let w = powers_f::<QUERIES>(p.rho);\n"
                "    let openings = &proof[OFF_OPENINGS..OFF_NODES];\n"
                "    let proj = projected_f5(&w, &geo)?;\n"
                "    let merged = joint_base_g(openings, &g, &proj.circle)?;\n"
                "    let (lhs1, rhs1, rhs2) =\n"
                "        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);\n"
                "    if lhs1 != rhs1 {\n"
                "        return Err(Error::Query);\n"
                "    }\n"
                "    let claim0 = finish_relation_round_g(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;\n"
                "    let claim1 = finish_relation_round_g(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;\n"
                "    final_sumcheck_checks_f5(",
                "    bincu_mark(15);\n"
                "    parse_shape_f5(proof)?;\n"
                "    canonical_scan_f5(proof)?;\n"
                "    bincu_mark(16);\n"
                "    let mut g = [G::ZERO; COLS];\n"
                "    let p = PreparedF5W24::from_proof_with_slices(public, slices, proof, hash, &mut g)?;\n"
                "    bincu_mark(40);\n"
                "    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;\n"
                "    bincu_mark(41);\n"
                "    let w = powers_f::<QUERIES>(p.rho);\n"
                "    let openings = &proof[OFF_OPENINGS..OFF_NODES];\n"
                "    let proj = projected_f5(&w, &geo)?;\n"
                "    bincu_mark(42);\n"
                "    let merged = joint_base_g(openings, &g, &proj.circle)?;\n"
                "    bincu_mark(43);\n"
                "    let (lhs1, rhs1, rhs2) =\n"
                "        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);\n"
                "    if lhs1 != rhs1 {\n"
                "        return Err(Error::Query);\n"
                "    }\n"
                "    bincu_mark(44);\n"
                "    let claim0 = finish_relation_round_g(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;\n"
                "    let claim1 = finish_relation_round_g(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;\n"
                "    bincu_mark(45);\n"
                "    final_sumcheck_checks_f5(",
            ),
            (
                "    let (current, r) = final_rounds_g(&mut t, certificate, claim.add(rhs2.mul_f(lambda)))?;\n"
                "    let (eq_buf, digits) = equality_tables_f5(&r)?;\n"
                "    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;\n"
                "    let f_at = final_message_at_g(final_message, eq);\n"
                "    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;\n"
                "    let w_at = weights.at_table_g(p.alpha, p.kappa, r, eq, &digits);\n"
                "    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);\n"
                "    let combined = w_at.add_f(q_at.mul(lambda));\n"
                "    if f_at.mul(combined) != current {\n"
                "        return Err(Error::Relation);\n"
                "    }\n"
                "    Ok(())",
                "    let (current, r) = final_rounds_g(&mut t, certificate, claim.add(rhs2.mul_f(lambda)))?;\n"
                "    bincu_mark(50);\n"
                "    let (eq_buf, digits) = equality_tables_f5(&r)?;\n"
                "    bincu_mark(51);\n"
                "    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;\n"
                "    let f_at = final_message_at_g(final_message, eq);\n"
                "    bincu_mark(52);\n"
                "    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;\n"
                "    let w_at = weights.at_table_g(p.alpha, p.kappa, r, eq, &digits);\n"
                "    bincu_mark(53);\n"
                "    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);\n"
                "    bincu_mark(54);\n"
                "    let combined = w_at.add_f(q_at.mul(lambda));\n"
                "    if f_at.mul(combined) != current {\n"
                "        return Err(Error::Relation);\n"
                "    }\n"
                "    bincu_mark(55);\n"
                "    Ok(())",
            ),
            (
                "    let mut keys = merged_keys_f5(&p.queries);\n"
                "    merged_tree_pair_f5(proof, &keys, &p.roots[0], &p.roots[1], hash)?;\n"
                "    for i in 0..QUERIES {\n"
                "        let k = &mut keys[i];\n"
                "        *k = ((*k >> 10u32) << 8u32) | (*k & 255);\n"
                "    }\n"
                "    merged_tree_f5(proof, &keys, folded_root, 2, hash)",
                "    bincu_mark(60);\n"
                "    let mut keys = merged_keys_f5(&p.queries);\n"
                "    merged_tree_pair_f5(proof, &keys, &p.roots[0], &p.roots[1], hash)?;\n"
                "    bincu_mark(62);\n"
                "    for i in 0..QUERIES {\n"
                "        let k = &mut keys[i];\n"
                "        *k = ((*k >> 10u32) << 8u32) | (*k & 255);\n"
                "    }\n"
                "    merged_tree_f5(proof, &keys, folded_root, 2, hash)?;\n"
                "    bincu_mark(63);\n"
                "    Ok(())",
            ),
        ],
        HELPER_PRIV,
    )

    # 6. Pool ASQ2 Stage 1..6 markers
    edit(
        root,
        "programs/aspis-pool/src/pair_forest_w24.rs",
        [
            (
                "    if instruction_data.len() != TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES {\n"
                "        return Err(ProgramError::InvalidInstructionData);\n"
                "    }",
                "    bincu_mark(100);\n"
                "    bincu_mark(101);\n"
                "    if instruction_data.len() != TERMINAL_REQUEST_24_BYTES + W24_BUMP_HINTS_BYTES {\n"
                "        return Err(ProgramError::InvalidInstructionData);\n"
                "    }",
            ),
            (
                "    let is_native = is_native_sol_identity_v1(&master.identity);\n\n"
                "    // Stage 2: page layout",
                "    let is_native = is_native_sol_identity_v1(&master.identity);\n"
                "    bincu_mark(102);\n\n"
                "    // Stage 2: page layout",
            ),
            (
                "    // Stage 3: authenticate verifier selection, loader & policy owner",
                "    bincu_mark(103);\n\n"
                "    // Stage 3: authenticate verifier selection, loader & policy owner",
            ),
            (
                "    let (ret_prog, ret_bytes) = invoke_for_return_data_v1(",
                "    bincu_mark(104);\n"
                "    let (ret_prog, ret_bytes) = invoke_for_return_data_v1(",
            ),
            (
                "    // Stage 4 (V2-PIN-2): authenticate verifier return data",
                "    bincu_mark(105);\n\n"
                "    // Stage 4 (V2-PIN-2): authenticate verifier return data",
            ),
            (
                "    // Stage 5: settle custody transfers",
                "    bincu_mark(106);\n\n"
                "    // Stage 5: settle custody transfers",
            ),
            (
                "    // Stage 6: commit updated lane",
                "    bincu_mark(107);\n\n"
                "    // Stage 6: commit updated lane",
            ),
            (
                "    set_return_data(&ret_bytes);\n"
                "    Ok(())",
                "    set_return_data(&ret_bytes);\n"
                "    bincu_mark(108);\n"
                "    Ok(())",
            ),
        ],
        HELPER_PUB,
    )
    print("Applied V2-PIN-2 ASQ2 verifier + Pool profile markers cleanly.")


if __name__ == "__main__":
    main()
