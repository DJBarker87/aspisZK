#!/usr/bin/env python3
"""V2-PIN-7-EDGENET (not the proven pin): setup_v2 with the Registry V1 lifecycle and optional pre-selected SPL mint seed.

usage: edgenet_setup_overlay6.py TREE_ROOT      (patches v2-wallet-service/src/bin/setup_v2.rs in place)

The four programs of this deployment stay upgradeable, so the pools select the Registry V1
branch of the verifier policy (flag IMMUTABLE_REGISTRY only), as DEVNET5 did and as
devnet5/v2_devnet5_helper.rs does for immutable_deployment = false.  Registry V2 initialisation
requires an immutable verifier and registry (error VerifierNotImmutable, EDGENET3 section 3).
The overlay replaces the registry init, schedule, activate and freeze steps of `setup` by their V1
forms and clears the IMMUTABLE_DEPLOYMENT flag of the pool policy.  Each old text must occur
exactly once.
"""
import sys
from pathlib import Path

p = Path(sys.argv[1]) / "v2-wallet-service/src/bin/setup_v2.rs"
t = p.read_text()


def rep(old, new):
    global t
    assert t.count(old) == 1, f"expected one occurrence of {old[:70]!r}, found {t.count(old)}"
    t = t.replace(old, new)


rep("    let reg = aspis_pool::registry::pool_v1_verifier_registry_v2_address(&registry, &master).0;\n"
    "    let entry = aspis_pool::registry::pool_v1_verifier_entry_v2_address(&registry, &master, &PROFILE, &RELEASE).0;\n",
    "    let reg = aspis_pool::registry::pool_v1_verifier_registry_address(&registry, &master).0;\n"
    "    let entry = aspis_pool::registry::pool_v1_verifier_entry_address(&registry, &master, &PROFILE, &RELEASE).0;\n")
i = t.index("    // 1. Registry init + schedule + activate + freeze\n")
j = t.index("    // 2. AS2I Initialize width-24 Pool\n")
assert i < j
block = '''    // 1. Registry V1: init + schedule + activate + freeze (EDGENET variant: programs stay upgradeable)
    let _ = (&reg_hash, &ver_hash, &rd, &vd);
    if get_account_opt(&endpoint, reg, registry)?.is_none() {
        let ixs = vec![ix(
            registry,
            vec![rw(reg), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default())],
            aspis_registry::encode_initialize_registry_v1(master.to_bytes(), POLICY_BINDING, MIN_DELAY_SLOTS).to_vec(),
        )];
        send_and_finalize(&endpoint, "reg-init", &ixs, &[&payer, &governance])?;
    }
    let reg_state = decode_verifier_registry_v1(&get_account_opt(&endpoint, reg, registry)?.unwrap()).unwrap();
    let mut next_gen = reg_state.generation;
    let act_slot = if let Some(raw) = get_account_opt(&endpoint, entry, registry)? {
        decode_verifier_registry_entry_v1(&raw).unwrap().activation_slot
    } else {
        let cur = rpc_call(&endpoint, "getSlot", json!([{"commitment":"processed"}]))?.as_u64().unwrap();
        let slot = cur + delay;
        let ixs = vec![
            cu_limit(1_299_999),
            ix(
                registry,
                vec![rw(reg), rw(entry), signer(gov_pk, false), signer(payer_pk, true), ro(Pubkey::default())],
                aspis_registry::encode_schedule_profile_v1(next_gen, verifier.to_bytes(), PROFILE, RELEASE, POOL_V1_PAIR_FOREST_TERMINAL_VERSION, slot).to_vec(),
            ),
        ];
        send_and_finalize(&endpoint, "reg-schedule", &ixs, &[&payer, &governance])?;
        next_gen += 1;
        slot
    };
    let entry_state = decode_verifier_registry_entry_v1(&get_account_opt(&endpoint, entry, registry)?.unwrap()).unwrap();
    if entry_state.status == VerifierEntryStatusV1::Pending {
        while rpc_call(&endpoint, "getSlot", json!([{"commitment":"finalized"}]))?.as_u64().unwrap() < act_slot + 1 {
            thread::sleep(Duration::from_millis(250));
        }
        let ixs = vec![ix(
            registry,
            vec![rw(reg), rw(entry), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v1(aspis_registry::RegistryMutationOpcodeV1::Activate, next_gen).unwrap().to_vec(),
        )];
        send_and_finalize(&endpoint, "reg-activate", &ixs, &[&payer, &governance])?;
        next_gen += 1;
    }
    let reg_state2 = decode_verifier_registry_v1(&get_account_opt(&endpoint, reg, registry)?.unwrap()).unwrap();
    if !reg_state2.is_immutable() {
        let ixs = vec![ix(
            registry,
            vec![rw(reg), signer(gov_pk, false)],
            aspis_registry::encode_simple_mutation_v1(aspis_registry::RegistryMutationOpcodeV1::Freeze, next_gen).unwrap().to_vec(),
        )];
        send_and_finalize(&endpoint, "reg-freeze", &ixs, &[&payer, &governance])?;
    }

'''
t = t[:i] + block + t[j:]
rep("        let mut seed = [0u8; 32];\n        getrandom::fill(&mut seed).unwrap();\n        let mint_kp = SigningKey::from_bytes(&seed);\n",
    "        let mint_kp = if key_dir.join(\"spl_mint.key\").exists() {\n"
    "            load_key(&key_dir.join(\"spl_mint.key\"))\n"
    "        } else {\n"
    "            let mut seed = [0u8; 32];\n"
    "            getrandom::fill(&mut seed).unwrap();\n"
    "            SigningKey::from_bytes(&seed)\n"
    "        };\n")
rep("                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY\n                    | POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT,\n",
    "                flags: POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY,\n")
p.write_text(t)
print("patched", p.name)
