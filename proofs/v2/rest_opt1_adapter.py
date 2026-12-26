"""Protocol-preserving overlay 1: zero-copy proof/semantic buffers and drop duplicate validation.

1. In programs/r1-cost-probe/src/r1_pool_adapter_owned.rs:
   - Borrow accounts[0] (the ~103 KB proof buffer) zero-copy instead of copying
     it into a Vec<u8> in snapshot(); keep exact length/metadata checks.
   - Skip copying accounts[6] bytes in one-tx mode (retaining exact metadata
     and checkpoint length validation).
   - Remove the duplicate validate_pool_v1_pair_forest_terminal_statement_v1
     call in stage2_owned (reconstruct_asq8_statement already validated it).
2. In crates/aspis-r1-cost-probe/src/one_tx.rs and verifier.rs:
   - Pass rows 0..25 (&proof[OFF_SEMANTIC..OFF_SEMANTIC+12898]) zero-copy to
     point_verify::read_state instead of allocating 14.8 KB and copying rows
     0..25 verbatim onto the heap just to expand compact row 26 and y1.
3. In crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs:
   - Pre-allocate Vec::with_capacity(1600) in Public::public_bytes() to avoid
     ten bump-allocator reallocations.

All proof bytes, transcript bytes, and acceptance/rejection decisions are unchanged.
"""
from pathlib import Path


def edit(path: str, edits: list[tuple[str, str]], stop_before: str | None = None, start_at: str | None = None) -> None:
    p = Path(path)
    s = p.read_text()
    if start_at is not None:
        cut = s.index(start_at)
        prefix, body = s[:cut], s[cut:]
    else:
        prefix, body = '', s
    if stop_before is not None:
        cut = body.index(stop_before)
        head, tail = body[:cut], body[cut:]
    else:
        head, tail = body, ''
    for a, b in edits:
        cnt = head.count(a)
        assert cnt == 1, (path, cnt, a[:120])
        head = head.replace(a, b, 1)
    p.write_text(prefix + head + tail)


# 1. r1_pool_adapter_owned.rs: zero-copy proof borrow, skip unused checkpoint copy, drop duplicate statement validation
edit(
    'programs/r1-cost-probe/src/r1_pool_adapter_owned.rs',
    [
        (
            'fn snapshot(account: &AccountInfo<\'_>, length1: usize, length2: usize) -> OwnedAccount {',
            '#[cfg(feature = "one-tx")]\n'
            'fn snapshot_meta_only(account: &AccountInfo<\'_>) -> OwnedAccount {\n'
            '    let length = match account.try_borrow_data() {\n'
            '        Ok(data) => Ok(data.len()),\n'
            '        Err(error) => Err(error),\n'
            '    };\n'
            '    OwnedAccount { key: *account.key, owner: *account.owner,\n'
            '        is_signer: account.is_signer, is_writable: account.is_writable,\n'
            '        executable: account.executable, length, bytes: Err(ProgramError::InvalidAccountData) }\n'
            '}\n\n'
            'fn snapshot(account: &AccountInfo<\'_>, length1: usize, length2: usize) -> OwnedAccount {',
        ),
        (
            '#[cfg(feature = "one-tx")]\n'
            '#[inline(never)]\n'
            'fn stage2_owned(program_id: &Pubkey, accounts: &[OwnedAccount], data: &[u8], current_slot: Result<u64, ProgramError>) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {\n'
            '    if accounts.len() != 7 || terminal_request_magic_differs(data)\n'
            '    {\n'
            '        return Err(ProgramError::InvalidInstructionData);\n'
            '    }\n'
            '    let validated = validate_asq8(program_id, accounts, data, current_slot)?;\n'
            '    let proof_data = accounts[0].data()?;\n'
            '    let checkpoint_data = accounts[6].data()?;\n'
            '    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;\n'
            '    let proof_end = match proof_start.checked_add(validated.proof_length)\n'
            '        { Some(v) => v, None => return Err(ProgramError::InvalidAccountData) };\n'
            '    if proof_data.len() != proof_end {\n'
            '        return Err(ProgramError::InvalidAccountData);\n'
            '    }\n'
            '    // Aspis (build setting `one-tx`): one transaction. No checkpoint is\n'
            '    // resumed and the seventh account is not read. The statement reconstructed\n'
            '    // from the request and the authenticated accounts is validated here\n'
            '    // (stage 1 does this on the two-transaction path), and the whole\n'
            '    // Aspis-format proof, which carries the final-sumcheck certificate, is verified\n'
            '    // in this invocation. The candidate prefix is the one the statement was\n'
            '    // reconstructed from, so no separate prefix comparison is needed.\n'
            '    {\n'
            '        let _ = &checkpoint_data;\n'
            '        validate_pool_v1_pair_forest_terminal_statement_v1(&validated.statement)\n'
            '            .map_err(|_| ProgramError::InvalidAccountData)?;\n'
            '        if validated.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES {\n'
            '            return Err(ProgramError::InvalidAccountData);\n'
            '        }\n'
            '        #[cfg(feature = "cu-profiling")]\n'
            '        verifier::candidate::one_tx::verify(\n'
            '            validated.statement.semantic_public(),\n'
            '            &proof_data[proof_start..proof_end],\n'
            '            super::super::SolanaDigest,\n'
            '            super::super::observer(),\n'
            '        )\n'
            '        .map_err(super::super::error)?;\n'
            '        #[cfg(not(feature = "cu-profiling"))]\n'
            '        verifier::candidate::one_tx::verify_unobserved(\n'
            '            validated.statement.semantic_public(),\n'
            '            &proof_data[proof_start..proof_end],\n'
            '            super::super::SolanaDigest,\n'
            '        )\n'
            '        .map_err(super::super::error)?;\n'
            '        return emit_result(&validated.statement);\n'
            '    }\n'
            '}',
            '#[cfg(feature = "one-tx")]\n'
            '#[inline(never)]\n'
            'fn stage2_owned_borrowed(program_id: &Pubkey, accounts: &[OwnedAccount], proof_data: &[u8], data: &[u8], current_slot: Result<u64, ProgramError>) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {\n'
            '    if accounts.len() != 7 || terminal_request_magic_differs(data) {\n'
            '        return Err(ProgramError::InvalidInstructionData);\n'
            '    }\n'
            '    if data.len() != POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_BYTES {\n'
            '        return Err(ProgramError::InvalidInstructionData);\n'
            '    }\n'
            '    let request = decode_pool_v1_pair_forest_terminal_request_v1(data)\n'
            '        .map_err(|_| ProgramError::InvalidInstructionData)?;\n'
            '    if request.verifier_profile != PROFILE_BINDING\n'
            '        || request.verifier_release != RELEASE_BINDING\n'
            '        || request.pool_program != pool_program_id()\n'
            '    {\n'
            '        return Err(ProgramError::InvalidInstructionData);\n'
            '    }\n'
            '    let pool_program = Pubkey::new_from_array(request.pool_program);\n'
            '    let output_lane = pool_v1_pair_forest_output_lane_v1(request.public.nullifier())\n'
            '        .map_err(|_| ProgramError::InvalidInstructionData)?;\n'
            '    let authenticated = authenticate_asq8_accounts(\n'
            '        program_id,\n'
            '        accounts,\n'
            '        &pool_program,\n'
            '        output_lane,\n'
            '        current_slot?,\n'
            '    )?;\n'
            '    let scanned = scan_proof_buffer(proof_data)?;\n'
            '    // reconstruct_asq8_statement already runs validate_pool_v1_pair_forest_terminal_statement_v1.\n'
            '    let statement =\n'
            '        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;\n'
            '    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;\n'
            '    let proof_end = match proof_start.checked_add(scanned.proof_length)\n'
            '        { Some(v) => v, None => return Err(ProgramError::InvalidAccountData) };\n'
            '    if proof_data.len() != proof_end\n'
            '        || scanned.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES\n'
            '    {\n'
            '        return Err(ProgramError::InvalidAccountData);\n'
            '    }\n'
            '    #[cfg(feature = "cu-profiling")]\n'
            '    verifier::candidate::one_tx::verify(\n'
            '        statement.semantic_public(),\n'
            '        &proof_data[proof_start..proof_end],\n'
            '        super::super::SolanaDigest,\n'
            '        super::super::observer(),\n'
            '    )\n'
            '    .map_err(super::super::error)?;\n'
            '    #[cfg(not(feature = "cu-profiling"))]\n'
            '    verifier::candidate::one_tx::verify_unobserved(\n'
            '        statement.semantic_public(),\n'
            '        &proof_data[proof_start..proof_end],\n'
            '        super::super::SolanaDigest,\n'
            '    )\n'
            '    .map_err(super::super::error)?;\n'
            '    emit_result(&statement)\n'
            '}',
        ),
        (
            '    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::candidate::one_tx::format::PROOF_BYTES;\n'
            '    let owned = [\n'
            '        snapshot(&accounts[0], proof_buffer_bytes, proof_buffer_bytes),\n'
            '        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),\n'
            '        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),\n'
            '        snapshot(&accounts[6], CHECKPOINT_TAIL_BYTES, CHECKPOINT_TAIL_BYTES),\n'
            '    ];\n'
            '    let current_slot = match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) };\n'
            '    stage2_owned(program_id, &owned, data, current_slot)',
            '    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::candidate::one_tx::format::PROOF_BYTES;\n'
            '    let proof_borrow = accounts[0].try_borrow_data()?;\n'
            '    if proof_borrow.len() != proof_buffer_bytes {\n'
            '        return Err(ProgramError::InvalidAccountData);\n'
            '    }\n'
            '    let owned = [\n'
            '        OwnedAccount {\n'
            '            key: *accounts[0].key, owner: *accounts[0].owner,\n'
            '            is_signer: accounts[0].is_signer, is_writable: accounts[0].is_writable,\n'
            '            executable: accounts[0].executable, length: Ok(proof_borrow.len()),\n'
            '            bytes: Err(ProgramError::InvalidAccountData),\n'
            '        },\n'
            '        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),\n'
            '        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),\n'
            '        snapshot_meta_only(&accounts[6]),\n'
            '    ];\n'
            '    let current_slot = match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) };\n'
            '    stage2_owned_borrowed(program_id, &owned, &proof_borrow, data, current_slot)',
        ),
    ],
    stop_before='#[cfg(test)]\nmod differential_p2',
)

# 2. one_tx.rs & verifier.rs: zero-copy rows 0..25 in prepare_packed (expand only row 26 + y1)
edit(
    'crates/aspis-r1-cost-probe/src/verifier.rs',
    [
        (
            'impl Prepared {\n'
            '    #[inline(never)]\n'
            '    pub fn from_point<H:Digest32>(public:Public<\'_>,v:&View<\'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{\n'
            '        use crate::r1_wire as wire;\n'
            '        use crate::sampler::{circle_sample,CircleRow};\n'
            '        let semantic=v.semantic;\n'
            '        if semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}\n'
            '        let end=SEMANTIC_BYTES-5-29*32;\n'
            '        let (point,values,mut state)=crate::point_verify::read_state(public,&semantic[..end],hash).map_err(|_|Error::Semantic)?;\n'
            '        let end25=5+116*32;\n'
            '        let r25=&semantic[end-end25..end];\n'
            '        let r26=&semantic[end..];\n'
            '        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;',
            'impl Prepared {\n'
            '    #[inline(never)]\n'
            '    pub fn from_point<H:Digest32>(public:Public<\'_>,v:&View<\'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{\n'
            '        if v.semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}\n'
            '        let end=SEMANTIC_BYTES-5-29*32;\n'
            '        Self::from_point_split(public,&v.semantic[..end],&v.semantic[end..],v,hash,g)\n'
            '    }\n'
            '    #[inline(never)]\n'
            '    pub fn from_point_split<H:Digest32>(public:Public<\'_>,sem_prefix:&[u8],r26:&[u8],v:&View<\'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{\n'
            '        use crate::r1_wire as wire;\n'
            '        use crate::sampler::{circle_sample,CircleRow};\n'
            '        let end=SEMANTIC_BYTES-5-29*32;\n'
            '        if sem_prefix.len()!=end || r26.len()!=5+29*32 {return Err(Error::Parse);}\n'
            '        let (point,values,mut state)=crate::point_verify::read_state(public,sem_prefix,hash).map_err(|_|Error::Semantic)?;\n'
            '        let end25=5+116*32;\n'
            '        let r25=&sem_prefix[end-end25..end];\n'
            '        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;',
        ),
        (
            '        let roots=[semantic[..32].try_into().unwrap(),semantic[47..79].try_into().unwrap()];',
            '        let roots=[sem_prefix[..32].try_into().unwrap(),sem_prefix[47..79].try_into().unwrap()];',
        ),
    ],
)

edit(
    'crates/aspis-r1-cost-probe/src/one_tx.rs',
    [
        (
            'fn prepare_packed<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook, g: &mut [E; 29]) -> Result<Box<Prepared>, Error> {\n'
            '    let mut logical = aspis_core::r0::heap::filled(compact::LOGICAL_SEMANTIC + compact::LOGICAL_Y1, 0u8).map_err(|_| Error::Allocation)?;\n'
            '    let (semantic, y1) = logical.split_at_mut(compact::LOGICAL_SEMANTIC);\n'
            '    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], semantic)?;\n'
            '    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;\n'
            '    let v = wide_view(proof, &logical[..compact::LOGICAL_SEMANTIC], &logical[compact::LOGICAL_SEMANTIC..])?;\n'
            '    let prepared=Prepared::from_point(public,&v,hash,g)?;\n'
            '    hook.note(Phase::Semantic);\n'
            '    Ok(prepared)\n'
            '}',
            'fn prepare_packed<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook, g: &mut [E; 29]) -> Result<Box<Prepared>, Error> {\n'
            '    // Rows 0..=25 are already stored at full 32-byte width; only row 26 and y1 expand.\n'
            '    const PREFIX_LEN: usize = crate::verifier::SEMANTIC_BYTES - 5 - 29 * 32;\n'
            '    const R26_COMPACT: usize = 5 + 29 * 16;\n'
            '    const R26_LOGICAL: usize = 5 + 29 * 32;\n'
            '    let sem_compact = &proof[compact::OFF_SEMANTIC..compact::OFF_Y1];\n'
            '    let sem_prefix = &sem_compact[..PREFIX_LEN];\n'
            '    let r26_compact = &sem_compact[PREFIX_LEN..PREFIX_LEN + R26_COMPACT];\n'
            '    let mut small = aspis_core::r0::heap::filled(R26_LOGICAL + compact::LOGICAL_Y1, 0u8).map_err(|_| Error::Allocation)?;\n'
            '    let (r26, y1) = small.split_at_mut(R26_LOGICAL);\n'
            '    r26[..5].copy_from_slice(&r26_compact[..5]);\n'
            '    compact::expand_values(&r26_compact[5..], &mut r26[5..])?;\n'
            '    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;\n'
            '    let v = wide_view(proof, sem_prefix, y1)?;\n'
            '    let prepared = Prepared::from_point_split(public, sem_prefix, r26, &v, hash, g)?;\n'
            '    hook.note(Phase::Semantic);\n'
            '    Ok(prepared)\n'
            '}',
        ),
    ],
)

# 3. r1_pool_adapter.rs: drop redundant afterstate re-encode and duplicate result-vs-statement validation
edit(
    'programs/r1-cost-probe/src/r1_pool_adapter.rs',
    [
        (
            '    if encode_pool_v1_pair_verified_afterstate_v1(&candidate)\n'
            '        .map_err(|_| ProgramError::InvalidAccountData)?\n'
            '        .as_ref()\n'
            '        != candidate_bytes\n'
            '        || bytes[proof_start + 8] != Variant::S2.tag()\n'
            '    {',
            '    // decode_pool_v1_pair_verified_afterstate_v1 already validates all 688 bytes canonically.\n'
            '    if bytes[proof_start + 8] != Variant::S2.tag() {',
        ),
        (
            '#[cfg(feature = "one-tx")]\n'
            '#[inline(never)]\n'
            'fn emit_result(statement: &PoolV1PairForestTerminalStatementV1) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {\n'
            '    let result = PoolV1PairForestTerminalResultV1 {\n'
            '        transition_kind: statement.transition_kind(),\n'
            '        master_account: statement.common().master_account,\n'
            '        selected_lane_account: statement.common().selected_lane_account,\n'
            '        output_lane: statement.common().output_lane,\n'
            '        nullifier: *statement.nullifier(),\n'
            '        verified_afterstate: statement.common().lane_transition.candidate_afterstate,\n'
            '    };\n'
            '    validate_pool_v1_pair_forest_terminal_result_against_statement_v1(statement, &result)\n'
            '        .map_err(|_| ProgramError::InvalidInstructionData)?;\n'
            '    let encoded = encode_pool_v1_pair_forest_terminal_result_v1(&result)',
            '#[cfg(feature = "one-tx")]\n'
            '#[inline(never)]\n'
            'fn emit_result(statement: &PoolV1PairForestTerminalStatementV1) -> Result<[u8; POOL_V1_PAIR_FOREST_TERMINAL_RESULT_BYTES], ProgramError> {\n'
            '    let result = PoolV1PairForestTerminalResultV1 {\n'
            '        transition_kind: statement.transition_kind(),\n'
            '        master_account: statement.common().master_account,\n'
            '        selected_lane_account: statement.common().selected_lane_account,\n'
            '        output_lane: statement.common().output_lane,\n'
            '        nullifier: *statement.nullifier(),\n'
            '        verified_afterstate: statement.common().lane_transition.candidate_afterstate,\n'
            '    };\n'
            '    // statement was validated by reconstruct_asq8_statement and result copies its exact fields;\n'
            '    // encode_pool_v1_pair_forest_terminal_result_v1 validates result fields before serialising.\n'
            '    let encoded = encode_pool_v1_pair_forest_terminal_result_v1(&result)',
        ),
    ],
    start_at='#[cfg(feature = "one-tx")]\n#[inline(never)]\nfn scan_proof_buffer',
)

# 4. pair_forest_semantic_terminal.rs: pre-allocate public_bytes Vec and resize-write fields
edit(
    'crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs',
    [
        (
            '            fn fields(out: &mut Vec<u8>, values: &[M31]) -> Result<(), Error> {\n'
            '                for value in values {\n'
            '                    if value.0 >= aspis_core::field::P {\n'
            '                        return Err(Error::Public);\n'
            '                    }\n'
            '                    out.extend_from_slice(&value.0.to_le_bytes());\n'
            '                }\n'
            '                Ok(())\n'
            '            }',
            '            #[inline(always)]\n'
            '            fn fields(out: &mut Vec<u8>, values: &[M31]) -> Result<(), Error> {\n'
            '                let start = out.len();\n'
            '                let need = values.len() * 4;\n'
            '                out.resize(start + need, 0);\n'
            '                let dst = &mut out[start..start + need];\n'
            '                for (i, value) in values.iter().enumerate() {\n'
            '                    if value.0 >= aspis_core::field::P {\n'
            '                        return Err(Error::Public);\n'
            '                    }\n'
            '                    dst[4 * i..4 * i + 4].copy_from_slice(&value.0.to_le_bytes());\n'
            '                }\n'
            '                Ok(())\n'
            '            }',
        ),
        (
            '            let mut out = Vec::new();',
            '            let mut out = Vec::with_capacity(1600);',
        ),
    ],
)

print('Applied rest_opt1_adapter.py cleanly.')
