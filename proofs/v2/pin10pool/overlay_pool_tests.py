#!/usr/bin/env python3
"""Test-only fixes for `programs/aspis-pool` unit tests on V2-PIN-9 + full swap + POOLCAP.

Ported verbatim from `v2pin10/overlay_pin10.py` (`patch_pool_tests`) without any runtime
or Poseidon2 code edits:
- enables the host `aspis-statement` audit features in `programs/aspis-pool/Cargo.toml`
  `[dev-dependencies]` only (fixes `f5w24_copy` not found under `cargo test -p aspis-pool`),
- updates `#[cfg(test)]` fixtures in six Pool files to match the PIN-7 stored-bump master
  and V2 registry structures.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 match for {label}, found {n}")
    return text.replace(old, new, 1)


def apply(root: Path) -> list[Path]:
    changed: list[Path] = []

    # 1. programs/aspis-pool/Cargo.toml: enable host aspis-statement features in dev-dependencies only.
    ct = root / "programs/aspis-pool/Cargo.toml"
    s = ct.read_text()
    old_dev = "[dev-dependencies]\nsha2.workspace = true\n"
    new_dev = (
        "[dev-dependencies]\n"
        "sha2.workspace = true\n"
        "aspis-statement = { workspace = true, features = [\n"
        '    "pool-v1-kernel",\n'
        '    "r0",\n'
        '    "pool-v1-pair-forest-packed-digest-selector-tensor-audit",\n'
        '    "pool-v1-pair-forest-semantic-factor-audit",\n'
        '    "pool-v1-pair-forest-pattern-window-audit",\n'
        '    "pool-v1-pair-forest-copy-finish-dot-basis-audit",\n'
        '    "pool-v1-pair-forest-packed-range-audit",\n'
        '    "pool-v1-pair-forest-active-mask-basis-audit",\n'
        '    "pool-v1-pair-forest-endpoint-selector-cache-audit",\n'
        '    "pool-v1-pair-forest-copy-tag-dot-basis-audit",\n'
        "] }\n"
    )
    ct.write_text(once(s, old_dev, new_dev, "aspis-pool/Cargo.toml dev-dependencies"))
    changed.append(ct)

    # 2. programs/aspis-pool/src/pair_forest.rs (#[cfg(test)] sites only)
    pf = root / "programs/aspis-pool/src/pair_forest.rs"
    s = pf.read_text()
    s = once(
        s,
        "    fn master(program_id: Pubkey, mint: Pubkey) -> (Pubkey, PoolV1PairForestMasterV1) {\n"
        "        let (key, bump) = pool_v1_pair_forest_master_address(&program_id, &mint);\n"
        "        (\n"
        "            key,\n"
        "            PoolV1PairForestMasterV1 {\n"
        "                bump,\n",
        "    fn master(program_id: Pubkey, mint: Pubkey) -> (Pubkey, PoolV1PairForestMasterV1) {\n"
        "        let (key, bump) = pool_v1_pair_forest_master_address(&program_id, &mint);\n"
        "        let vault_authority_bump =\n"
        "            crate::vault::pool_v1_vault_authority_address(&program_id, &key).1;\n"
        "        (\n"
        "            key,\n"
        "            PoolV1PairForestMasterV1 {\n"
        "                bump,\n"
        "                vault_authority_bump,\n",
        "pair_forest.rs test master()",
    )
    s = once(
        s,
        "        let authority_key = crate::vault::pool_v1_vault_authority_address(&program_id, &master_key).0;\n",
        "        let (authority_key, authority_bump) = crate::vault::pool_v1_vault_authority_address(&program_id, &master_key);\n",
        "pair_forest.rs wrapped_sol_withdrawal authority_bump",
    )
    s = once(
        s,
        "            let err = plan_legacy_withdrawal_transfer_from_identity_v1(\n"
        "                &program_id,\n"
        "                &master_key,\n"
        "                &master_state.identity,\n"
        "                &infos,\n"
        "                &destination,\n"
        "                1,\n"
        "                None,\n"
        "            )\n",
        "            let err = plan_legacy_withdrawal_transfer_from_identity_v1(\n"
        "                &program_id,\n"
        "                &master_key,\n"
        "                &master_state.identity,\n"
        "                &infos,\n"
        "                &destination,\n"
        "                1,\n"
        "                None,\n"
        "                authority_bump,\n"
        "            )\n",
        "pair_forest.rs wrapped_sol_withdrawal call",
    )
    s = once(
        s,
        "            master: Box::new(PoolV1PairForestMasterV1 {\n"
        "                bump: 255,\n"
        "                identity: aspis_statement::pool_v1::PoolIdentityV1 {",
        "            master: Box::new(PoolV1PairForestMasterV1 {\n"
        "                bump: 255,\n"
        "                vault_authority_bump: 0,\n"
        "                identity: aspis_statement::pool_v1::PoolIdentityV1 {",
        "pair_forest.rs DepositInputsV1 test",
    )
    s = once(
        s,
        "    #[test]\n"
        "    fn deposit_rejects_a_lane_whose_stored_root_disagrees_with_its_frontier() {",
        '    #[cfg(not(feature = "pair-forest-deposit-invariant-audit"))]\n'
        "    #[test]\n"
        "    fn deposit_rejects_a_lane_whose_stored_root_disagrees_with_its_frontier() {",
        "pair_forest.rs deposit_rejects_a_lane cfg",
    )
    s = once(
        s,
        "    #[test]\n"
        "    fn every_lane_the_frozen_validation_rejects_is_rejected_by_the_decoder_first() {",
        '    #[cfg(not(feature = "pair-forest-deposit-invariant-audit"))]\n'
        "    #[test]\n"
        "    fn every_lane_the_frozen_validation_rejects_is_rejected_by_the_decoder_first() {",
        "pair_forest.rs x2g cfg",
    )
    pf.write_text(s)
    changed.append(pf)

    # 3. programs/aspis-pool/src/registry.rs (#[cfg(test)] V1/V2 stored-bump fixtures)
    reg = root / "programs/aspis-pool/src/registry.rs"
    s = reg.read_text()
    s = once(
        s,
        "    fn registry(pool: Pubkey, flags: u8) -> VerifierRegistryV1 {\n"
        "        VerifierRegistryV1 {\n"
        "            bump: 0,\n",
        "    fn registry(registry_program: Pubkey, pool: Pubkey, flags: u8) -> VerifierRegistryV1 {\n"
        "        VerifierRegistryV1 {\n"
        "            bump: pool_v1_verifier_registry_address(&registry_program, &pool).1,\n",
        "registry.rs test registry()",
    )
    s = once(
        s,
        "    fn entry(pool: Pubkey) -> VerifierRegistryEntryV1 {\n"
        "        let selection = selection();\n"
        "        VerifierRegistryEntryV1 {\n"
        "            bump: 0,\n",
        "    fn entry(registry_program: Pubkey, pool: Pubkey) -> VerifierRegistryEntryV1 {\n"
        "        let selection = selection();\n"
        "        VerifierRegistryEntryV1 {\n"
        "            bump: pool_v1_verifier_entry_address(\n"
        "                &registry_program,\n"
        "                &pool,\n"
        "                &selection.profile_binding,\n"
        "                &selection.release_binding,\n"
        "            ).1,\n",
        "registry.rs test entry()",
    )
    s = s.replace("registry(pool, ", "registry(registry_program, pool, ")
    s = s.replace("entry(pool)", "entry(registry_program, pool)")
    s = once(
        s,
        "                assert_eq!(\n"
        "                    run(&mutated, &entry_value, &registry_key, &entry_key),\n"
        "                    Err(PoolV1ProgramError::InvalidVerifierRegistry.into()),\n"
        '                    "registry bump {bump}"\n'
        "                );",
        "                assert_eq!(\n"
        "                    run(&mutated, &entry_value, &registry_key, &entry_key),\n"
        "                    Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into()),\n"
        '                    "registry bump {bump}"\n'
        "                );",
        "registry.rs v2 registry bump error",
    )
    s = once(
        s,
        "                assert_eq!(\n"
        "                    run(&registry_value, &mutated, &registry_key, &entry_key),\n"
        "                    Err(PoolV1ProgramError::InvalidVerifierEntry.into()),\n"
        '                    "entry bump {bump}"\n'
        "                );",
        "                assert_eq!(\n"
        "                    run(&registry_value, &mutated, &registry_key, &entry_key),\n"
        "                    Err(PoolV1ProgramError::InvalidVerifierEntryAddress.into()),\n"
        '                    "entry bump {bump}"\n'
        "                );",
        "registry.rs v2 entry bump error",
    )
    s = once(
        s,
        "        assert_eq!(\n"
        "            run(&forged, &entry_value, &registry_key, &entry_key),\n"
        "            Err(PoolV1ProgramError::InvalidVerifierRegistry.into())\n"
        "        );",
        "        assert_eq!(\n"
        "            run(&forged, &entry_value, &registry_key, &entry_key),\n"
        "            Err(PoolV1ProgramError::InvalidVerifierRegistryAddress.into())\n"
        "        );",
        "registry.rs v2 forged bump error",
    )
    reg.write_text(s)
    changed.append(reg)

    # 4. programs/aspis-pool/src/verifier_dispatch.rs (#[cfg(test)] stored-bump fixtures)
    vd = root / "programs/aspis-pool/src/verifier_dispatch.rs"
    s = vd.read_text()
    s = once(
        s,
        "    fn registry(keys: Keys) -> VerifierRegistryV1 {\n"
        "        VerifierRegistryV1 {\n"
        "            bump: 0,\n",
        "    fn registry(keys: Keys) -> VerifierRegistryV1 {\n"
        "        VerifierRegistryV1 {\n"
        "            bump: pool_v1_verifier_registry_address(&keys.registry_program, &keys.pool).1,\n",
        "verifier_dispatch.rs test registry()",
    )
    s = once(
        s,
        "    fn entry(keys: Keys) -> VerifierRegistryEntryV1 {\n"
        "        VerifierRegistryEntryV1 {\n"
        "            bump: 0,\n",
        "    fn entry(keys: Keys) -> VerifierRegistryEntryV1 {\n"
        "        VerifierRegistryEntryV1 {\n"
        "            bump: pool_v1_verifier_entry_address(\n"
        "                &keys.registry_program,\n"
        "                &keys.pool,\n"
        "                &[10u8; 32],\n"
        "                &[11u8; 32],\n"
        "            ).1,\n",
        "verifier_dispatch.rs test entry()",
    )
    vd.write_text(s)
    changed.append(vd)

    # 5. programs/aspis-pool/src/pair_dispatch.rs (#[cfg(test)] stored-bump fixtures)
    pd = root / "programs/aspis-pool/src/pair_dispatch.rs"
    s = pd.read_text()
    s = once(
        s,
        "        let registry_key = pool_v1_verifier_registry_address(&registry_program, &pool).0;\n"
        "        let entry_key =\n"
        "            pool_v1_verifier_entry_address(&registry_program, &pool, &profile, &release).0;\n"
        "        let mut registry_data = encode_verifier_registry_v1(&VerifierRegistryV1 {\n"
        "            bump: 0,\n",
        "        let (registry_key, registry_bump) =\n"
        "            pool_v1_verifier_registry_address(&registry_program, &pool);\n"
        "        let (entry_key, entry_bump) =\n"
        "            pool_v1_verifier_entry_address(&registry_program, &pool, &profile, &release);\n"
        "        let mut registry_data = encode_verifier_registry_v1(&VerifierRegistryV1 {\n"
        "            bump: registry_bump,\n",
        "pair_dispatch.rs test registry bump",
    )
    s = once(
        s,
        "        let mut entry_data = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {\n"
        "            bump: 0,\n",
        "        let mut entry_data = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {\n"
        "            bump: entry_bump,\n",
        "pair_dispatch.rs test entry bump",
    )
    pd.write_text(s)
    changed.append(pd)

    # 6. programs/aspis-pool/src/pair_forest_dispatch.rs (#[cfg(test)] stored-bump fixtures)
    pfd = root / "programs/aspis-pool/src/pair_forest_dispatch.rs"
    s = pfd.read_text()
    s = once(
        s,
        "        let registry_key = pool_v1_verifier_registry_address(&registry_program, &master_key).0;\n"
        "        let entry_key =\n"
        "            pool_v1_verifier_entry_address(&registry_program, &master_key, &profile, &release).0;\n"
        "        let mut registry_data = encode_verifier_registry_v1(&VerifierRegistryV1 {\n"
        "            bump: 0,\n",
        "        let (registry_key, registry_bump) =\n"
        "            pool_v1_verifier_registry_address(&registry_program, &master_key);\n"
        "        let (entry_key, entry_bump) =\n"
        "            pool_v1_verifier_entry_address(&registry_program, &master_key, &profile, &release);\n"
        "        let mut registry_data = encode_verifier_registry_v1(&VerifierRegistryV1 {\n"
        "            bump: registry_bump,\n",
        "pair_forest_dispatch.rs test registry bump",
    )
    s = once(
        s,
        "        let mut entry_data = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {\n"
        "            bump: 0,\n",
        "        let mut entry_data = encode_verifier_registry_entry_v1(&VerifierRegistryEntryV1 {\n"
        "            bump: entry_bump,\n",
        "pair_forest_dispatch.rs test entry bump",
    )
    pfd.write_text(s)
    changed.append(pfd)

    # 7. programs/aspis-pool/src/differential_pool_tests.rs (#[cfg(test)] file)
    dp = root / "programs/aspis-pool/src/differential_pool_tests.rs"
    s = dp.read_text()
    s = once(
        s,
        "    fn forest_master_image_box_v1(\n"
        "        expected_master: &Pubkey,\n"
        "        initialization: &PoolInitializationV1,\n"
        "        master_bump: u8,\n"
        "    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]>, ProgramError> {\n"
        "        let master_state = Box::new(PoolV1PairForestMasterV1 {\n"
        "            bump: master_bump,\n",
        "    fn forest_master_image_box_v1(\n"
        "        expected_master: &Pubkey,\n"
        "        initialization: &PoolInitializationV1,\n"
        "        master_bump: u8,\n"
        "        vault_authority_bump: u8,\n"
        "    ) -> Result<Box<[u8; POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES]>, ProgramError> {\n"
        "        let master_state = Box::new(PoolV1PairForestMasterV1 {\n"
        "            bump: master_bump,\n"
        "            vault_authority_bump,\n",
        "differential_pool_tests.rs forest_master_image_box_v1 def",
    )
    s = once(
        s,
        "        let master_image = forest_master_image_box_v1(&expected_master, &initialization, master_bump)?;\n",
        "        let vault_authority_bump =\n"
        "            crate::vault::pool_v1_vault_authority_address(program_id, &expected_master).1;\n"
        "        let master_image = forest_master_image_box_v1(\n"
        "            &expected_master,\n"
        "            &initialization,\n"
        "            master_bump,\n"
        "            vault_authority_bump,\n"
        "        )?;\n",
        "differential_pool_tests.rs forest_master_image_box_v1 call",
    )
    s = once(
        s,
        "            crate::vault::plan_legacy_withdrawal_transfer_from_identity_v1(\n"
        "                &c.program_id,\n"
        "                &c.pool,\n"
        "                &c.identity,\n"
        "                &infos,\n"
        "                &c.destination,\n"
        "                c.amount,\n"
        "                c.hints,\n"
        "            )\n",
        "            let authority_bump =\n"
        "                crate::vault::pool_v1_vault_authority_address(&c.program_id, &c.pool).1;\n"
        "            crate::vault::plan_legacy_withdrawal_transfer_from_identity_v1(\n"
        "                &c.program_id,\n"
        "                &c.pool,\n"
        "                &c.identity,\n"
        "                &infos,\n"
        "                &c.destination,\n"
        "                c.amount,\n"
        "                c.hints,\n"
        "                authority_bump,\n"
        "            )\n",
        "differential_pool_tests.rs run_head call",
    )
    s = once(
        s,
        "    pub(super) fn master_state(program_id: &Pubkey, mint: &Pubkey) -> (Pubkey, PoolV1PairForestMasterV1) {\n"
        "        let (key, bump) = pool_v1_pair_forest_master_address(program_id, mint);\n"
        "        (\n"
        "            key,\n"
        "            PoolV1PairForestMasterV1 {\n"
        "                bump,\n",
        "    pub(super) fn master_state(program_id: &Pubkey, mint: &Pubkey) -> (Pubkey, PoolV1PairForestMasterV1) {\n"
        "        let (key, bump) = pool_v1_pair_forest_master_address(program_id, mint);\n"
        "        let vault_authority_bump =\n"
        "            crate::vault::pool_v1_vault_authority_address(program_id, &key).1;\n"
        "        (\n"
        "            key,\n"
        "            PoolV1PairForestMasterV1 {\n"
        "                bump,\n"
        "                vault_authority_bump,\n",
        "differential_pool_tests.rs master_state()",
    )
    dp.write_text(s)
    changed.append(dp)
    return changed


def main() -> None:
    ap = argparse.ArgumentParser(description="Apply test-only Pool fixes from v2pin10.")
    ap.add_argument("tree", type=Path)
    args = ap.parse_args()
    for p in apply(args.tree):
        print(sha256(p.read_bytes()).hexdigest(), p.relative_to(args.tree).as_posix())


if __name__ == "__main__":
    main()
