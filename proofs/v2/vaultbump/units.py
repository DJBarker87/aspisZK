"""Adapt old Rust unit fixtures in a separate copy of the candidate tree."""
import re
from pathlib import Path
import sys
from candidate import checked, once, POOL

root = Path(sys.argv[1])
file = root / POOL / "pair_forest.rs"
s = checked(file, "d314243952b0f46fcae5590d91ab4bbfb80a150c8bb51bccc1c06b32d135f164")
s = once(s, "PoolV1PairForestMasterV1 {\n                bump,", """PoolV1PairForestMasterV1 {
                bump,
                vault_authority_bump: crate::pool_v1_vault_authority_address(&program_id, &key).1,""")
s = once(s, "PoolV1PairForestMasterV1 {\n                bump: 255,", """PoolV1PairForestMasterV1 {
                bump: 255,
                vault_authority_bump: 0,""")
s = once(s, "&destination,\n                1,\n                None,", """&destination,
                1,
                None,
                master_state.vault_authority_bump,""")
file.write_text(s)
file = root / POOL / "differential_pool_tests.rs"
s = checked(file, "46a328b030841fe67dc5c562b73403895eaad1730a72924a8979d178a264cc7a")
s = once(s, "PoolV1PairForestMasterV1 {\n                bump,", """PoolV1PairForestMasterV1 {
                bump,
                vault_authority_bump: crate::pool_v1_vault_authority_address(program_id, &key).1,""")
s = once(s, "fn forest_master_image_box_v1(", "fn forest_master_image_box_v1(\n        program_id: &Pubkey,")
s = once(s, "forest_master_image_box_v1(&expected_master,", "forest_master_image_box_v1(program_id, &expected_master,")
s = once(s, "PoolV1PairForestMasterV1 {\n            bump: master_bump,", """PoolV1PairForestMasterV1 {
            bump: master_bump,
            vault_authority_bump: crate::pool_v1_vault_authority_address(program_id, expected_master).1,""")
i = s.index("crate::vault::plan_legacy_withdrawal_transfer_from_identity_v1(")
j = s.index("c.hints,", i) + len("c.hints,")
s = s[:j] + "\n                crate::pool_v1_vault_authority_address(&c.program_id, &c.pool).1," + s[j:]
file.write_text(s)

# Fixtures which only exercise decoding or verifier inputs do not sign a payout.
files = {
    "crates/aspis-statement/src/pool_v1/pair_forest_terminal.rs": "b3ed9d69e1a5b9c5b0c39f288dcad2de70c6fa7e89f83409d852c5e4ae07a7e8",
    "programs/r1-cost-probe/src/adapter_rw_tests.rs": "107805b273851e3f5d21b5bcf4eff980c957e6d25859fe71d5b675b3fa424aab",
    "programs/r1-cost-probe/src/r1_checkpoint_tests.rs": "7eda791e05cc4247e5248bb0662e93c5200e5f5b353018c4582990c753dad8fd",
    "programs/r1-cost-probe/src/r1_pool_adapter_differential_tests.rs": "45cb40022b78c0325fdc71051165ff5ab6325a3701526b458b4a155a7767d66e",
    "programs/r1-cost-probe/src/r1_pool_adapter_owned.rs": "d06bb514e88fa0c6068b5f35a857c27aa2a8ce25535141bec380639023f36294",
}
for name, digest in files.items():
    path = root / name
    s = checked(path, digest)
    path.write_text(re.sub(r"(PoolV1PairForestMasterV1 \{\n)( +)bump:", r"\1\2vault_authority_bump: 0,\n\2bump:", s))

# The original V1 unit constructors hard-coded zero for both stored bumps.
# Use the same derivations as the registry program. V2 bad bumps now fail
# immediately with an address error, including a different off-curve bump.
file = root / POOL / "registry.rs"
s = checked(file, "990873788bacc37c43596ef9d3264f76d2ce10ee595a60b6149982e0f68e6be6")
s = once(s, "fn registry(pool: Pubkey,", "fn registry(program: Pubkey, pool: Pubkey,")
s = once(s, "fn entry(pool: Pubkey)", "fn entry(program: Pubkey, pool: Pubkey)")
s = s.replace("registry(pool, ", "registry(registry_program, pool, ").replace("entry(pool)", "entry(registry_program, pool)")
s = once(s, "VerifierRegistryV1 {\n            bump: 0,", """VerifierRegistryV1 {
            bump: pool_v1_verifier_registry_address(&program, &pool).1,""")
s = once(s, "VerifierRegistryEntryV1 {\n            bump: 0,", """VerifierRegistryEntryV1 {
            bump: pool_v1_verifier_entry_address(
                &program, &pool, &selection.profile_binding, &selection.release_binding,
            ).1,""")
for kind in ("Registry", "Entry"):
    old = f'InvalidVerifier{kind}.into()),\n                    "{kind.lower()} bump'
    s = once(s, old, old.replace(".into()", "Address.into()"))
old = "run(&forged, &entry_value, &registry_key, &entry_key),\n            Err(PoolV1ProgramError::InvalidVerifierRegistry.into())"
file.write_text(once(s, old, old.replace("Registry.into()", "RegistryAddress.into()")))
