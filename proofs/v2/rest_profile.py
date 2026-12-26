"""Full-transaction diagnostic CU brackets on the OPENING2 E build.

Apply to a disposable copy of the OPENING2 source tree (not committed source).
Brackets every top-level step from program entry through verification, return
data and Pool settlement so the sum accounts for the entire transaction CU.
"""
from pathlib import Path

HELPER = '''
#[inline(never)]
pub(crate) fn rest_mark(id: u64) {
    #[cfg(target_os = "solana")]
    unsafe {
        // SBF v3 static syscall addresses: Murmur3(name, 0).
        let sol_log_64_: extern "C" fn(u64, u64, u64, u64, u64) = core::mem::transmute(1546269048usize);
        let sol_log_compute_units_: extern "C" fn() = core::mem::transmute(1387942038usize);
        sol_log_64_(0x50524f46, id, 0, 0, 0);
        sol_log_compute_units_();
    }
    #[cfg(not(target_os = "solana"))]
    let _ = id;
}
'''

HELPER_PRIV = HELPER.replace('pub(crate) fn rest_mark', 'fn rest_mark')


def edit(path: str, edits: list[tuple[str, str]], add_helper: str = '', stop_before: str | None = None) -> None:
    p = Path(path)
    s = p.read_text()
    if stop_before is not None:
        cut = s.index(stop_before)
        head, tail = s[:cut], s[cut:]
    else:
        head, tail = s, ''
    for a, b in edits:
        cnt = head.count(a)
        assert cnt == 1, (path, cnt, a)
        head = head.replace(a, b, 1)
    s = head + tail
    if add_helper:
        s = s + add_helper
    p.write_text(s)


# 1. Program entry & return data
edit(
    'programs/r1-cost-probe/src/lib.rs',
    [
        (
            '        if !pool_route::admitted(data) {\n'
            '            return Err(ProgramError::InvalidInstructionData);\n'
            '        }\n'
            '        #[cfg(feature = "one-tx")]\n'
            '        {\n'
            '            if let Some(output) = r1_pool_adapter::process(program_id,accounts,data)? {\n'
            '                set_return_data_v1(&output);\n'
            '            }\n'
            '            return Ok(());\n'
            '        }',
            '        rest_mark(1);\n'
            '        rest_mark(2);\n'
            '        if !pool_route::admitted(data) {\n'
            '            return Err(ProgramError::InvalidInstructionData);\n'
            '        }\n'
            '        #[cfg(feature = "one-tx")]\n'
            '        {\n'
            '            if let Some(output) = r1_pool_adapter::process(program_id,accounts,data)? {\n'
            '                rest_mark(3);\n'
            '                set_return_data_v1(&output);\n'
            '                rest_mark(4);\n'
            '            }\n'
            '            return Ok(());\n'
            '        }',
        ),
    ],
    HELPER,
)

# 2. Pool adapter (snapshots, ASQ8 account auth, proof scan, statement reconstruct, emit_result)
edit(
    'programs/r1-cost-probe/src/r1_pool_adapter_owned.rs',
    [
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
            '    crate::rest_mark(10);\n'
            '    let owned0 = snapshot(&accounts[0], proof_buffer_bytes, proof_buffer_bytes);\n'
            '    crate::rest_mark(11);\n'
            '    let owned = [\n'
            '        owned0,\n'
            '        snapshot(&accounts[1], POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[2], POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[3], POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES, POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES),\n'
            '        snapshot(&accounts[4], POOL_V1_VERIFIER_REGISTRY_BYTES, POOL_V1_VERIFIER_REGISTRY_V2_BYTES),\n'
            '        snapshot(&accounts[5], POOL_V1_VERIFIER_ENTRY_BYTES, POOL_V1_VERIFIER_ENTRY_V2_BYTES),\n'
            '        snapshot(&accounts[6], CHECKPOINT_TAIL_BYTES, CHECKPOINT_TAIL_BYTES),\n'
            '    ];\n'
            '    let current_slot = match Clock::get() { Ok(clock) => Ok(clock.slot), Err(error) => Err(error) };\n'
            '    crate::rest_mark(12);\n'
            '    stage2_owned(program_id, &owned, data, current_slot)',
        ),
        (
            '    let authenticated = authenticate_asq8_accounts(\n'
            '        verifier_program,\n'
            '        accounts,\n'
            '        &pool_program,\n'
            '        output_lane,\n'
            '        current_slot?,\n'
            '    )?; let proof_account = if accounts.len() == 0 {\n'
            '        return Err(ProgramError::NotEnoughAccountKeys);\n'
            '    } else {\n'
            '        &accounts[0]\n'
            '    };\n'
            '    let scanned = scan_proof_buffer(proof_account.data()?)?;\n'
            '    let statement =\n'
            '        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;',
            '    crate::rest_mark(14);\n'
            '    let authenticated = authenticate_asq8_accounts(\n'
            '        verifier_program,\n'
            '        accounts,\n'
            '        &pool_program,\n'
            '        output_lane,\n'
            '        current_slot?,\n'
            '    )?; let proof_account = if accounts.len() == 0 {\n'
            '        return Err(ProgramError::NotEnoughAccountKeys);\n'
            '    } else {\n'
            '        &accounts[0]\n'
            '    };\n'
            '    crate::rest_mark(15);\n'
            '    let scanned = scan_proof_buffer(proof_account.data()?)?;\n'
            '    crate::rest_mark(16);\n'
            '    let statement =\n'
            '        reconstruct_asq8_statement(&request, &authenticated, &scanned.candidate_afterstate)?;',
        ),
        (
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
            '    }',
            '    crate::rest_mark(13);\n'
            '    let validated = validate_asq8(program_id, accounts, data, current_slot)?;\n'
            '    crate::rest_mark(17);\n'
            '    let proof_data = accounts[0].data()?;\n'
            '    let checkpoint_data = accounts[6].data()?;\n'
            '    let proof_start = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES;\n'
            '    let proof_end = match proof_start.checked_add(validated.proof_length)\n'
            '        { Some(v) => v, None => return Err(ProgramError::InvalidAccountData) };\n'
            '    if proof_data.len() != proof_end {\n'
            '        return Err(ProgramError::InvalidAccountData);\n'
            '    }\n'
            '    {\n'
            '        let _ = &checkpoint_data;\n'
            '        validate_pool_v1_pair_forest_terminal_statement_v1(&validated.statement)\n'
            '            .map_err(|_| ProgramError::InvalidAccountData)?;\n'
            '        if validated.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES {\n'
            '            return Err(ProgramError::InvalidAccountData);\n'
            '        }\n'
            '        crate::rest_mark(18);\n'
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
            '        crate::rest_mark(19);\n'
            '        let res = emit_result(&validated.statement)?;\n'
            '        crate::rest_mark(20);\n'
            '        return Ok(res);\n'
            '    }',
        ),
    ],
    stop_before='#[cfg(test)]\nmod differential_p2',
)

# 3. point_verify.rs (statement bytes, initial hash, rows 0..14, rows 15..24, row 25 decode, terminal_point, mask/finish)
edit(
    'crates/aspis-r1-cost-probe/src/point_verify.rs',
    [
        (
            '    let public_bytes=public.public_bytes().map_err(|_|Error::Public)?;\n'
            '    let root=bytes.get(..32).ok_or(Error::Length{row:0})?;\n'
            '    let mut state=hash.digest(&[wire::DOMAIN,b"v2-point-five",&[0],&(public_bytes.len() as u32).to_le_bytes(),&public_bytes,root]);\n'
            '    let mut wide=[E::ZERO;15];\n'
            '    let mut alpha=[E::ZERO;10];\n'
            '    let mut running=E::ZERO;\n'
            '    let mut at=32;\n'
            '    for row in 0..25 {',
            '    rest_mark(40);\n'
            '    let public_bytes=public.public_bytes().map_err(|_|Error::Public)?;\n'
            '    let root=bytes.get(..32).ok_or(Error::Length{row:0})?;\n'
            '    rest_mark(41);\n'
            '    let mut state=hash.digest(&[wire::DOMAIN,b"v2-point-five",&[0],&(public_bytes.len() as u32).to_le_bytes(),&public_bytes,root]);\n'
            '    rest_mark(42);\n'
            '    let mut wide=[E::ZERO;15];\n'
            '    let mut alpha=[E::ZERO;10];\n'
            '    let mut running=E::ZERO;\n'
            '    let mut at=32;\n'
            '    for row in 0..25 {\n'
            '        if row==15 { rest_mark(43); }',
        ),
        (
            '                running=wide_round(row,payload,running,x)?;',
            '                rest_mark(44);\n'
            '                running=wide_round(row,payload,running,x)?;\n'
            '                rest_mark(45);',
        ),
        (
            '    let tail=&bytes[at..];',
            '    rest_mark(46);\n'
            '    let tail=&bytes[at..];',
        ),
        (
            '    let terminal=public.terminal_point(claims,&alpha,&wide).map_err(|_|Error::Public)?;\n'
            '    let mask=values[115].add(E::V.mul(values[114]));\n'
            '    if running!=mask.add(wide[11].mul(terminal)) {return Err(Error::Terminal);}\n'
            '    Ok((alpha,values,state))',
            '    rest_mark(47);\n'
            '    let terminal=public.terminal_point(claims,&alpha,&wide).map_err(|_|Error::Public)?;\n'
            '    rest_mark(48);\n'
            '    let mask=values[115].add(E::V.mul(values[114]));\n'
            '    if running!=mask.add(wide[11].mul(terminal)) {return Err(Error::Terminal);}\n'
            '    rest_mark(49);\n'
            '    Ok((alpha,values,state))',
        ),
    ],
    HELPER_PRIV,
)

# 4. point_terminal.rs (the five known terminal sections + terminal finish inside terminal_point)
edit(
    'crates/aspis-statement/src/pool_v1/point_terminal.rs',
    [
        (
            '    let selectors = Selectors::boxed_at_point(point);',
            '    rest_mark(100);\n'
            '    let selectors = Selectors::boxed_at_point(point);\n'
            '    rest_mark(101);',
        ),
        (
            '    let semantic = semantic_packed',
            '    rest_mark(102);\n'
            '    let semantic = semantic_packed',
        ),
        (
            '    let h1_z =',
            '    rest_mark(103);\n'
            '    let h1_z =',
        ),
        (
            '    let prepared_theta =',
            '    rest_mark(104);\n'
            '    let prepared_theta =',
        ),
        (
            '    Ok((\n        composition.add',
            '    rest_mark(105);\n'
            '    Ok((\n        composition.add',
        ),
    ],
    HELPER_PRIV,
)

# 5. verifier.rs (Prepared::from_point: OOD samples, opening transcript, gamma powers, parts[1..4], parts[5..6] + horner_claim)
edit(
    'crates/aspis-r1-cost-probe/src/verifier.rs',
    [
        (
            '        let end25=5+116*32;\n'
            '        let r25=&semantic[end-end25..end];\n'
            '        let r26=&semantic[end..];\n'
            '        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;\n'
            '        let mut sample=|row:u8,framed:&[u8],kind:CircleRow| {\n'
            '            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);\n'
            '            state=hash.digest(&[&absorbed,&[2]]);\n'
            '            circle_sample(&hash.digest(&[&absorbed,&[1]]),kind)\n'
            '        };\n'
            '        let z=[sample(25,r25,CircleRow::First),sample(26,r26,CircleRow::Second)];\n'
            '        if z[0]==z[1] {return Err(Error::Semantic);}\n'
            '        let roots=[semantic[..32].try_into().unwrap(),semantic[47..79].try_into().unwrap()];\n'
            '        let mut t=Transcript::new(hash,state,v.variant);\n'
            '        let gamma=t.scalar(27,v.y1,true);\n'
            '        let kappa=t.scalar(28,&v.inactive.to_le_bytes(),false);\n'
            '        let alpha0=t.scalar(29,v.round0,false);\n'
            '        let alpha=[alpha0,second_alpha(&mut t,v)];\n'
            '        let row:u8=if v.variant.folds()==2 {31} else {30};\n'
            '        let queries=t.queries(row,v.final_message)?;\n'
            '        let rho=t.scalar_k(row+1,&[]);\n'
            '        // Reuse this caller-owned scratch array in tx1; it is never serialized.\n'
            '        *g=powers::<29>(gamma);\n'
            '\n'
            '        let mut parts=[E::ZERO;7];\n'
            '        parts[0]=v.inactive;\n'
            '        for row in 0..4 {\n'
            '            for j in 0..29 {parts[1+row]=parts[1+row].add(g[j].mul(values[29*row+j]));}\n'
            '        }\n'
            '        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {\n'
            '            for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul_qm31(field(bytes,j).c0()));}\n'
            '        }\n'
            '        let claim=horner_claim(kappa,parts);\n'
            '        Ok(Box::new(Self{variant:v.variant,roots,gamma,kappa,alpha,rho,queries,point_alpha:Some(Box::new(point)),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state}))',
            '        rest_mark(50);\n'
            '        let end25=5+116*32;\n'
            '        let r25=&semantic[end-end25..end];\n'
            '        let r26=&semantic[end..];\n'
            '        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;\n'
            '        let mut sample=|row:u8,framed:&[u8],kind:CircleRow| {\n'
            '            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);\n'
            '            state=hash.digest(&[&absorbed,&[2]]);\n'
            '            circle_sample(&hash.digest(&[&absorbed,&[1]]),kind)\n'
            '        };\n'
            '        let z=[sample(25,r25,CircleRow::First),sample(26,r26,CircleRow::Second)];\n'
            '        if z[0]==z[1] {return Err(Error::Semantic);}\n'
            '        rest_mark(51);\n'
            '        let roots=[semantic[..32].try_into().unwrap(),semantic[47..79].try_into().unwrap()];\n'
            '        let mut t=Transcript::new(hash,state,v.variant);\n'
            '        let gamma=t.scalar(27,v.y1,true);\n'
            '        let kappa=t.scalar(28,&v.inactive.to_le_bytes(),false);\n'
            '        let alpha0=t.scalar(29,v.round0,false);\n'
            '        let alpha=[alpha0,second_alpha(&mut t,v)];\n'
            '        let row:u8=if v.variant.folds()==2 {31} else {30};\n'
            '        let queries=t.queries(row,v.final_message)?;\n'
            '        let rho=t.scalar_k(row+1,&[]);\n'
            '        rest_mark(52);\n'
            '        *g=powers::<29>(gamma);\n'
            '        rest_mark(53);\n'
            '        let mut parts=[E::ZERO;7];\n'
            '        parts[0]=v.inactive;\n'
            '        for row in 0..4 {\n'
            '            for j in 0..29 {parts[1+row]=parts[1+row].add(g[j].mul(values[29*row+j]));}\n'
            '        }\n'
            '        rest_mark(54);\n'
            '        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {\n'
            '            for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul_qm31(field(bytes,j).c0()));}\n'
            '        }\n'
            '        let claim=horner_claim(kappa,parts);\n'
            '        rest_mark(55);\n'
            '        Ok(Box::new(Self{variant:v.variant,roots,gamma,kappa,alpha,rho,queries,point_alpha:Some(Box::new(point)),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state}))',
        ),
    ],
    HELPER_PRIV,
)

# 6. one_tx.rs (verify_hooked, prepare_packed, wide_folds, final_sumcheck_checks, merged_merkle)
edit(
    'crates/aspis-r1-cost-probe/src/one_tx.rs',
    [
        (
            'fn verify_hooked<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook) -> Result<(), Error> {\n'
            '    parse_packed_shape(proof)?;\n'
            '    canonical_scan_words(proof)?;\n'
            '    hook.note(Phase::Parsed);\n'
            '    let mut g = [E::ZERO; 29];\n'
            '    let mut p = prepare_packed(public, proof, hash, hook, &mut g)?;\n'
            '    hook.note(Phase::Prepare);\n'
            '    let geometry = checked_geometry(&p.queries, &proof[format::OFF_CERTIFICATE+CERTIFICATE_BYTES..])?;\n'
            '    let openings = &proof[compact::OFF_OPENINGS..compact::OFF_NODES];\n'
            '    let w=wide_batch(&mut p,hash)?;\n'
            '    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;\n'
            '    if sums.lhs1 != sums.rhs1 {\n'
            '        return Err(Error::Query);\n'
            '    }\n'
            '    let v = relation_view(proof)?;\n'
            '    let mut claim = finish_relation_round(v.round0, p.alpha[0], p.claim, 0)?;\n'
            '    claim = finish_relation_round(v.round1, p.alpha[1], claim, 1)?;\n'
            '    hook.note(Phase::QueryPart(5, 0));\n'
            '    final_sumcheck_checks(&p, v.final_message, claim, sums.rhs2, &geometry, &proof[format::OFF_CERTIFICATE..format::OFF_CERTIFICATE+CERTIFICATE_BYTES], hash, hook, Some(&w))?;\n'
            '    hook.note(Phase::Final);\n'
            '    // Merkle authentication LAST: every transcript row (0 to 39) is derived before any Merkle\n'
            '    // digest is computed, which is the order the formal model has (all rows, then the terminal\n'
            '    // decision). The same checks are made and all must pass, so acceptance is unchanged; only\n'
            '    // the order of rejections differs. The opened values the earlier steps used are the ones\n'
            '    // authenticated here.\n'
            '    let folded_root: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();\n'
            '    merged_merkle(proof, &p, &folded_root, hash)?;\n'
            '    hook.note(Phase::Merkle(0));\n'
            '    Ok(())\n'
            '}',
            'fn verify_hooked<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook) -> Result<(), Error> {\n'
            '    rest_mark(30);\n'
            '    parse_packed_shape(proof)?;\n'
            '    rest_mark(31);\n'
            '    canonical_scan_words(proof)?;\n'
            '    hook.note(Phase::Parsed);\n'
            '    rest_mark(32);\n'
            '    let mut g = [E::ZERO; 29];\n'
            '    let mut p = prepare_packed(public, proof, hash, hook, &mut g)?;\n'
            '    hook.note(Phase::Prepare);\n'
            '    rest_mark(60);\n'
            '    let geometry = checked_geometry(&p.queries, &proof[format::OFF_CERTIFICATE+CERTIFICATE_BYTES..])?;\n'
            '    let openings = &proof[compact::OFF_OPENINGS..compact::OFF_NODES];\n'
            '    rest_mark(61);\n'
            '    let w=wide_batch(&mut p,hash)?;\n'
            '    rest_mark(62);\n'
            '    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;\n'
            '    if sums.lhs1 != sums.rhs1 {\n'
            '        return Err(Error::Query);\n'
            '    }\n'
            '    rest_mark(65);\n'
            '    let v = relation_view(proof)?;\n'
            '    let mut claim = finish_relation_round(v.round0, p.alpha[0], p.claim, 0)?;\n'
            '    claim = finish_relation_round(v.round1, p.alpha[1], claim, 1)?;\n'
            '    hook.note(Phase::QueryPart(5, 0));\n'
            '    rest_mark(66);\n'
            '    final_sumcheck_checks(&p, v.final_message, claim, sums.rhs2, &geometry, &proof[format::OFF_CERTIFICATE..format::OFF_CERTIFICATE+CERTIFICATE_BYTES], hash, hook, Some(&w))?;\n'
            '    hook.note(Phase::Final);\n'
            '    rest_mark(80);\n'
            '    let folded_root: [u8; 32] = proof[compact::OFF_FOLDED_ROOT..compact::OFF_ROUND1].try_into().unwrap();\n'
            '    merged_merkle(proof, &p, &folded_root, hash)?;\n'
            '    hook.note(Phase::Merkle(0));\n'
            '    rest_mark(85);\n'
            '    Ok(())\n'
            '}',
        ),
        (
            'fn prepare_packed<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook, g: &mut [E; 29]) -> Result<Box<Prepared>, Error> {\n'
            '    let mut logical = aspis_core::r0::heap::filled(compact::LOGICAL_SEMANTIC + compact::LOGICAL_Y1, 0u8).map_err(|_| Error::Allocation)?;\n'
            '    let (semantic, y1) = logical.split_at_mut(compact::LOGICAL_SEMANTIC);\n'
            '    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], semantic)?;\n'
            '    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;\n'
            '    let v = wide_view(proof, &logical[..compact::LOGICAL_SEMANTIC], &logical[compact::LOGICAL_SEMANTIC..])?;\n'
            '    let prepared=Prepared::from_point(public,&v,hash,g)?;',
            'fn prepare_packed<H: Digest32>(public: Public<\'_>, proof: &[u8], hash: H, hook: Hook, g: &mut [E; 29]) -> Result<Box<Prepared>, Error> {\n'
            '    rest_mark(33);\n'
            '    let mut logical = aspis_core::r0::heap::filled(compact::LOGICAL_SEMANTIC + compact::LOGICAL_Y1, 0u8).map_err(|_| Error::Allocation)?;\n'
            '    let (semantic, y1) = logical.split_at_mut(compact::LOGICAL_SEMANTIC);\n'
            '    compact::expand_semantic(&proof[compact::OFF_SEMANTIC..compact::OFF_Y1], semantic)?;\n'
            '    compact::expand_values(&proof[compact::OFF_Y1..compact::OFF_INACTIVE], y1)?;\n'
            '    let v = wide_view(proof, &logical[..compact::LOGICAL_SEMANTIC], &logical[compact::LOGICAL_SEMANTIC..])?;\n'
            '    rest_mark(34);\n'
            '    let prepared=Prepared::from_point(public,&v,hash,g)?;',
        ),
        (
            'fn wide_folds(p:&Prepared,w:&[E],openings:&[u8],g:&[E;29],geo:&QueryGeometry,hook:Hook)->Result<FoldSums,Error>{\n'
            '    if openings.len()!=QUERIES*OPENING {return Err(Error::Parse);}\n'
            '    let c=projected(w,false,geo)?;\n'
            '    let merged=joint_base(openings,g,geo,w,&c.circle)?;\n'
            '    let lhs1=cubic(p.alpha[0],merged);\n'
            '    let (rhs1,rhs2)=line_sums(openings,p,&c,w,geo)?;\n'
            '    Ok(FoldSums{lhs1,rhs1,rhs2})\n'
            '}',
            'fn wide_folds(p:&Prepared,w:&[E],openings:&[u8],g:&[E;29],geo:&QueryGeometry,hook:Hook)->Result<FoldSums,Error>{\n'
            '    if openings.len()!=QUERIES*OPENING {return Err(Error::Parse);}\n'
            '    let c=projected(w,false,geo)?;\n'
            '    rest_mark(63);\n'
            '    let merged=joint_base(openings,g,geo,w,&c.circle)?;\n'
            '    rest_mark(64);\n'
            '    let lhs1=cubic(p.alpha[0],merged);\n'
            '    let (rhs1,rhs2)=line_sums(openings,p,&c,w,geo)?;\n'
            '    Ok(FoldSums{lhs1,rhs1,rhs2})\n'
            '}',
        ),
        (
            '    // The final sumcheck continues the opening transcript after rho; it does not start a new one.\n'
            '    let mut t = Transcript::resume(hash, p.state);\n'
            '    let lambda = t.scalar(ROW_CLAIMS, &claims_bytes(claim, rhs2), false);\n'
            '    let (current, r) = final_rounds(&mut t, certificate, claim.add(rhs2.mul(lambda)))?;\n'
            '    hook.note(Phase::QueryPart(5, 1));\n'
            '    let (eq_buf, digits) = equality_tables(&r)?;\n'
            '    let eq: &[E; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;\n'
            '    hook.note(Phase::QueryPart(5, 2));\n'
            '    let f_at = final_message_at(final_message, &eq)?;\n'
            '    hook.note(Phase::QueryPart(5, 3));\n'
            '    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;\n'
            '    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;\n'
            '    hook.note(Phase::QueryPart(5, 4));\n'
            '    #[cfg(feature = "final-pair-expansion")]\n'
            '    let q_at = query_weight_mle_pairs(p, geometry, &r, &digits, powers)?;\n'
            '    #[cfg(not(feature = "final-pair-expansion"))]\n'
            '    let q_at = query_weight_mle(p, geometry, &r, powers)?;\n'
            '    hook.note(Phase::QueryPart(5, 5));\n'
            '    let combined = w_at.add(q_at.mul(lambda));\n'
            '    if f_at.mul(combined) != current {\n'
            '        return Err(Error::Relation);\n'
            '    }\n'
            '    Ok(())',
            '    rest_mark(70);\n'
            '    let mut t = Transcript::resume(hash, p.state);\n'
            '    let lambda = t.scalar(ROW_CLAIMS, &claims_bytes(claim, rhs2), false);\n'
            '    rest_mark(71);\n'
            '    let (current, r) = final_rounds(&mut t, certificate, claim.add(rhs2.mul(lambda)))?;\n'
            '    hook.note(Phase::QueryPart(5, 1));\n'
            '    rest_mark(72);\n'
            '    let (eq_buf, digits) = equality_tables(&r)?;\n'
            '    let eq: &[E; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;\n'
            '    hook.note(Phase::QueryPart(5, 2));\n'
            '    rest_mark(73);\n'
            '    let f_at = final_message_at(final_message, &eq)?;\n'
            '    hook.note(Phase::QueryPart(5, 3));\n'
            '    rest_mark(74);\n'
            '    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;\n'
            '    let w_at=weights.at_table(p.alpha,p.kappa,r,eq,&digits)?;\n'
            '    hook.note(Phase::QueryPart(5, 4));\n'
            '    rest_mark(75);\n'
            '    #[cfg(feature = "final-pair-expansion")]\n'
            '    let q_at = query_weight_mle_pairs(p, geometry, &r, &digits, powers)?;\n'
            '    #[cfg(not(feature = "final-pair-expansion"))]\n'
            '    let q_at = query_weight_mle(p, geometry, &r, powers)?;\n'
            '    hook.note(Phase::QueryPart(5, 5));\n'
            '    rest_mark(76);\n'
            '    let combined = w_at.add(q_at.mul(lambda));\n'
            '    if f_at.mul(combined) != current {\n'
            '        return Err(Error::Relation);\n'
            '    }\n'
            '    rest_mark(77);\n'
            '    Ok(())',
        ),
        (
            'fn merged_merkle<H: Digest32>(proof: &[u8], p: &Prepared, folded_root: &[u8; 32], hash: H) -> Result<(), Error> {\n'
            '    let mut keys = merged_keys(&p.queries, false);\n'
            '    merged_tree(proof, &keys, &p.roots[0], 0, hash)?;\n'
            '    merged_tree(proof, &keys, &p.roots[1], 1, hash)?;\n'
            '    // Floor division preserves order. Low bytes still select the same openings.\n'
            '    for k in &mut keys {\n'
            '        *k = ((*k >> 10) << 8) | (*k & 255);\n'
            '    }\n'
            '    merged_tree(proof, &keys, folded_root, 2, hash)\n'
            '}',
            'fn merged_merkle<H: Digest32>(proof: &[u8], p: &Prepared, folded_root: &[u8; 32], hash: H) -> Result<(), Error> {\n'
            '    let mut keys = merged_keys(&p.queries, false);\n'
            '    rest_mark(81);\n'
            '    merged_tree(proof, &keys, &p.roots[0], 0, hash)?;\n'
            '    rest_mark(82);\n'
            '    merged_tree(proof, &keys, &p.roots[1], 1, hash)?;\n'
            '    rest_mark(83);\n'
            '    for k in &mut keys {\n'
            '        *k = ((*k >> 10) << 8) | (*k & 255);\n'
            '    }\n'
            '    merged_tree(proof, &keys, folded_root, 2, hash)?;\n'
            '    rest_mark(84);\n'
            '    Ok(())\n'
            '}',
        ),
    ],
    HELPER_PRIV,
)

print('Applied rest_profile.py brackets cleanly.')
