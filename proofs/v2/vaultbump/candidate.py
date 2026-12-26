"""Apply to a fresh PIN-6 source tree (including the N and host copies)."""
from hashlib import sha256
from pathlib import Path
import re
import sys

CODEC = "crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs"
POOL = "programs/aspis-pool/src/"
PINS = {
    POOL + "pair_forest.rs": "14f7d32df5fe682d6f06087d3bd3262e15977acf48a20a3a52021941610053f2",
    POOL + "pair_processor.rs": "8ea2e09f9b37cf7f01f467306b8fb9d3123af2e3a58d3a667f406445a1411d14",
    CODEC: "c493e816436c4d01cf0dd56d2680a83f3931de8e6fef26c4acf3077949ba814c",
    POOL + "processor.rs": "7ac03a829081d4e5d0788a1bd7b7e6e97615d9abcda4cc4631f244a6d2d242fc",
    POOL + "vault.rs": "25199ff726fcbb464afc5ab5f31c6a434e8f85347378a8951216fcb481fbeedc",
    POOL + "pair_forest_w24.rs": "f6b7f5064a2972dd0bc4d1a9122e1d0ddf78f80aae8766d1f886ff2c4338e344",
    POOL + "registry.rs": "1aac3dc194ca79de079ce8df5de0e1ec8cba72c37bd9cc0b9ef2d1339bab605f",
}


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(path)
    return data.decode()


def once(s, old, new):
    if s.count(old) != 1:
        raise ValueError(old)
    return s.replace(old, new)


def span(s, first, stop, replacement):
    i = s.index(first)
    return s[:i] + replacement + s[s.index(stop, i):]


def codec(s):
    s = once(s, "MASTER_VERSION: u8 = 4;", "MASTER_VERSION: u8 = 5;")
    s = once(s, "    pub bump: u8,\n    pub identity:", """    pub bump: u8,
    /// AS2I stores the canonical SPL signing bump at offset 50 (zero for SOL).
    pub vault_authority_bump: u8,
    pub identity:""")
    s = once(s, "    output[7] = master.bump;", """    output[7] = master.bump;
    output[50] = master.vault_authority_bump;""")
    s = s.replace("[50..64]", "[51..64]").replace("master_image[50] = 1", "master_image[51] = 1")
    s = s.replace("master[50 + (rng.next() % 14)", "master[51 + (rng.next() % 13)")
    # Include the differential decoder and test constructors.
    def field(m):
        value = "bytes[50]" if "bytes[7]" in m[0] else "0"
        return m[0] + "\n" + m[1] + "vault_authority_bump: " + value + ","
    s, count = re.subn(r"PoolV1PairForestMasterV1 \{\n( +)bump: [^\n]+,", field, s)
    if count != 5:
        raise ValueError(count)
    s = once(s, "master.bump = bump;", "master.bump = bump;\n            master.vault_authority_bump = bump;")
    return once(s, "assert_eq!(master_image[7], bump);", """assert_eq!(master_image[7], bump);
            assert_eq!(master_image[50], bump);""")


def forest(s):
    s = once(s, "    vault_prep: VaultPreparationV1,", """    vault_prep: VaultPreparationV1,
    vault_authority: Pubkey,
    vault_authority_bump: u8,""")
    s = once(s, "    let vault_prep = if is_native {", """    let (vault_authority, vault_authority_bump) = if is_native {
        (Pubkey::new_from_array([0; 32]), 0)
    } else {
        crate::vault::pool_v1_vault_authority_address(program_id, &expected_master)
    };
    let vault_prep = if is_native {""")
    s = once(s, "asset_mint_key, &accounts[vault_idx])?", "asset_mint_key, &accounts[vault_idx], vault_authority)?")
    s = once(s, "        vault_prep,", """        vault_prep,
        vault_authority,
        vault_authority_bump,""")
    s = once(s, "            plan.vault_prep,\n        )", """            plan.vault_prep,
            plan.vault_authority,
        )""")
    s = once(s, "        bump: plan.master_bump,", """        bump: plan.master_bump,
        vault_authority_bump: plan.vault_authority_bump,""")
    s = once(s, "            token_accounts,\n            inputs.amount,", """            token_accounts,
            inputs.amount,
            inputs.master.vault_authority_bump,""")
    for amount, indent in [("w.amount", " " * 20), ("fee_amount", " " * 16)]:
        old = amount + ",\n" + indent + "Some(vault_hints),\n" + indent[:-4] + ")?;"
        s = once(s, old, old.replace("Some(vault_hints),", "Some(vault_hints),\n" + indent + "master.vault_authority_bump,"))
    return s


def processor(s):
    for name in ("require_initialized_empty_vault", "require_initialized_empty_vault_copy_v1",
                 "plan_vault_initialization", "initialize_vault_account"):
        i = s.index("fn " + name + ("<" if name == "initialize_vault_account" else "("))
        j = s.index(") ->", i)
        s = s[:j] + "    authority: Pubkey,\n" + s[j:]
    s = s.replace("parsed.authority != pool_v1_vault_authority_address(program_id, pool).0",
                  "parsed.authority != authority", 2)
    s = s.replace("    let authority = pool_v1_vault_authority_address(program_id, pool).0;\n", "", 1)
    s = once(s, "pool, mint, vault_account)?;", "pool, mint, vault_account, authority)?;")
    s = once(s, "pool, mint.key, vault_account, &vault_copy)", "pool, mint.key, vault_account, &vault_copy, authority)")
    # Preserve the reference implementation in the test module.
    arg = "pool_v1_vault_authority_address(&program_id, &pool).0"
    for end in ("&mint, &info", "&mint, &info, &copy"):
        s = once(s, "|| require_initialized_empty_vault" + ("_copy_v1" if "copy" in end else "") +
                 "(&program_id, &pool, " + end + ")",
                 "|| require_initialized_empty_vault" + ("_copy_v1" if "copy" in end else "") +
                 "(&program_id, &pool, " + end + ", " + arg + ")")
    return once(s, "&mut new_runtime, &program_id, &pool, &mint, &vault, &token, &payer, payer.owner, &system,\n                                preparation,",
                "&mut new_runtime, &program_id, &pool, &mint, &vault, &token, &payer, payer.owner, &system,\n                                preparation, " + arg + ",")


def vault(s):
    for name in ("plan_legacy_deposit_transfer_from_identity_v1",
                 "plan_legacy_withdrawal_transfer_from_identity_v1", "withdrawal_vault_authority_v1"):
        j = s.index(") ->", s.index("fn " + name + "("))
        s = s[:j] + "    authority_bump: u8,\n" + s[j:]
    s = once(s, "pub fn pool_v1_vault_token_account_address", """fn stored_vault_authority(
    program_id: &Pubkey,
    pool: &Pubkey,
    bump: u8,
) -> Result<Pubkey, ProgramError> {
    match Pubkey::create_program_address(
        &[POOL_V1_VAULT_AUTHORITY_SEED, pool.as_ref(), &[bump]],
        program_id,
    ) {
        Ok(key) => Ok(key),
        Err(_) => Err(PoolV1ProgramError::InvalidVaultAuthority.into()),
    }
}

pub fn pool_v1_vault_token_account_address""")
    s = once(s, "pool_v1_vault_authority_address(program_id, pool).0;", "stored_vault_authority(program_id, pool, authority_bump)?;")
    s = once(s, "vault_authority.data_is_empty(),\n        bump_hints,", """vault_authority.data_is_empty(),
        bump_hints,
        authority_bump,""")
    s = span(s, "    // The wire hint never", "    if let Some(hints)", """    // The master supplies the signing bump. The caller must agree.
    let expected_authority = stored_vault_authority(program_id, pool, authority_bump)?;
""")
    return once(s, "vault_authority: hint, vault_token_account: 0 }),", "vault_authority: hint, vault_token_account: 0 }), bump,")


def registry(s):
    # Both formats authenticate ownership before decoding and deriving the PDA.
    s = span(s, "    if *registry_account.key != pool_v1_verifier_registry_address", "    let registry = {", "")
    s = span(s, "    let expected_entry = pool_v1_verifier_entry_address", "    let entry = {", "")
    s = span(s, "    // Stored canonical bumps", "    let registry_image = {", "")
    s = once(s, "if !registry_address_matches\n        || registry_image.pool", "if registry_image.pool")
    for kind, image, after in [
        ("registry", "registry_image", "    let expected_registry_programdata"),
        ("entry", "entry", "    // Translatable form (emitter"),
    ]:
        reg = kind == "registry"
        error = "InvalidVerifier" + kind.title()
        for version in (1, 2):
            name = kind if version == 1 else image
            decode = "decode_verifier_registry" + ("" if reg else "_entry") + "_v" + str(version)
            if version == 2:
                s = span(s, "        match " + decode + "(&data)", after, f"""        {decode}(&data)
            .map_err(|_| PoolV1ProgramError::{error})?
    }};
""")
            seed = "POOL_V1_VERIFIER_" + kind.upper() + ("_V2" if version == 2 else "") + "_SEED"
            extra = "" if reg else "\n            &selection.profile_binding,\n            &selection.release_binding,"
            j = s.index("\n    };", s.index(decode + "(&data)")) + 7
            s = s[:j] + f"""
    if !stored_bump_address_matches(
        &[
            {seed},
            pool.as_ref(),{extra}
            &[{name}.bump],
        ],
        &registry_program,
        {kind}_account.key,
    ) {{
        return Err(PoolV1ProgramError::{error}Address.into());
    }}""" + s[j:]
    return s


# The compiler type-checks retired callers even with legacy-width8 off.
# Keep their canonical derivations and leave dispatch unchanged.
def inactive_pair(s):
    return once(s, "decoded.statement.amount,\n        None,", """decoded.statement.amount,
        None,
        crate::vault::pool_v1_vault_authority_address(program_id, pool.key).1,""")


def inactive_forest(s):
    lookup = "crate::vault::pool_v1_vault_authority_address(program_id, "
    s = once(s, "token_accounts,\n            inputs.amount,", """token_accounts,
            inputs.amount,
            inputs.master.vault_authority_bump,""")
    for indent in [" " * 12, " " * 20]:
        old = "\n" + indent + "Some(hints.vault()),\n" + indent[:-4] + ")?"
        s = once(s, old, old.replace("vault()),", "vault()),\n" + indent + "master.vault_authority_bump,"))
    s = once(s, "    master_bump: u8,\n) -> Result<Box<[u8;", """    master_bump: u8,
    vault_authority_bump: u8,
) -> Result<Box<[u8;""")
    s = once(s, "        bump: master_bump,\n        identity:", "        bump: master_bump,\n        vault_authority_bump,\n        identity:")
    s = once(s, "&initialization, plan.master_bump)", "&initialization, plan.master_bump, " + lookup + "&plan.expected_master).1)")
    s = once(s, ", initialization, plan.master_bump)", ", initialization, plan.master_bump, 0)")
    s = once(s, "mint.key, vault_account)?;", "mint.key, vault_account, " + lookup + "&expected_master).0)?;")
    return once(s, "        plan.vault_preparation,\n    ) {",
                "        plan.vault_preparation,\n        " + lookup + "&plan.expected_master).0,\n    ) {")


def apply(root):
    changes = {}
    for path, edit in zip(PINS, (inactive_forest, inactive_pair, codec, processor, vault, forest, registry)):
        changes[path] = edit(checked(root / path, PINS[path]))
    for path, data in changes.items():
        (root / path).write_text(data)
        print(sha256(data.encode()).hexdigest(), "", path)


if __name__ == "__main__":
    apply(Path(sys.argv[1]))
