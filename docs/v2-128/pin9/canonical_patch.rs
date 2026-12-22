// Canonical field-word validation and trace-builder wrappers for V2-PIN-5R4.
// Rejects any non-canonical M31 word (word >= P = 2^31 - 1), non-Boolean occupancy,
// out-of-range value/amount/fee (>= VALUE_LIMIT = 2^30), or mismatched output lane
// before invoking the pinned V2-PIN-5 trace builders, and checks the returned trace.

pub fn parse_u32_field(v: &Value, label: &str) -> Result<u32, String> {
    let raw = v.as_u64().ok_or_else(|| format!("expected integer {label}"))?;
    let word = u32::try_from(raw).map_err(|_| format!("{label} exceeds u32 range"))?;
    if word >= P {
        return Err(format!("non-canonical field word for {label}: {word}"));
    }
    Ok(word)
}

pub fn parse_u32_value(v: &Value, label: &str) -> Result<u32, String> {
    let raw = v.as_u64().ok_or_else(|| format!("expected integer {label}"))?;
    let val = u32::try_from(raw).map_err(|_| format!("{label} exceeds u32 range"))?;
    if val >= aspis_statement::VALUE_LIMIT {
        return Err(format!("{label} out of range: {val}"));
    }
    Ok(val)
}

pub fn validate_deposit_amount_u64(raw: u64) -> Result<u32, String> {
    let amount = u32::try_from(raw).map_err(|_| "deposit amount exceeds u32 range".to_string())?;
    if amount == 0 || amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("invalid deposit amount: {amount}"));
    }
    Ok(amount)
}

pub fn validate_browser_note_args(
    value: u32,
    pay: u32,
    fee: u32,
    asset_id: u32,
) -> Result<(), String> {
    if asset_id >= P {
        return Err(format!("non-canonical asset_id: {asset_id}"));
    }
    if value >= aspis_statement::VALUE_LIMIT
        || pay >= aspis_statement::VALUE_LIMIT
        || fee >= aspis_statement::VALUE_LIMIT
    {
        return Err("note value, pay, or fee out of range".into());
    }
    if u64::from(pay) + u64::from(fee) > u64::from(value) {
        return Err("payment and fee exceed note value".into());
    }
    Ok(())
}

pub fn check_m31_canonical(word: M31, label: &str) -> Result<(), String> {
    if word.0 >= P {
        return Err(format!("non-canonical M31 word for {label}: {}", word.0));
    }
    Ok(())
}

pub fn check_digest24_canonical(d: &Digest24, label: &str) -> Result<(), String> {
    for (i, limb) in d.iter().enumerate() {
        if limb.0 >= P {
            return Err(format!("non-canonical M31 word for {label}[{i}]: {}", limb.0));
        }
    }
    Ok(())
}

pub fn check_pair_leaf_canonical(leaf: &PairLeafWitness24, label: &str) -> Result<(), String> {
    check_digest24_canonical(&leaf.first_commitment, &format!("{label}.first_commitment"))?;
    check_digest24_canonical(&leaf.second_commitment, &format!("{label}.second_commitment"))?;
    if leaf.second_occupied.0 > 1 {
        return Err(format!(
            "non-boolean occupancy for {label}.second_occupied: {}",
            leaf.second_occupied.0
        ));
    }
    check_m31_canonical(
        leaf.second_occupancy_inverse,
        &format!("{label}.second_occupancy_inverse"),
    )?;
    Ok(())
}

pub fn check_input_witness_canonical(input: &PairInputNoteWitness24) -> Result<(), String> {
    check_digest24_canonical(&input.nullifier_key, "input.nullifier_key")?;
    if input.value >= aspis_statement::VALUE_LIMIT {
        return Err(format!("input.value out of range: {}", input.value));
    }
    check_digest24_canonical(&input.salt, "input.salt")?;
    check_pair_leaf_canonical(&input.pair_leaf, "input.pair_leaf")?;
    for (i, sib) in input.membership_siblings.iter().enumerate() {
        check_digest24_canonical(sib, &format!("input.membership_siblings[{i}]"))?;
    }
    for (i, sib) in input.super_root_siblings.iter().enumerate() {
        check_digest24_canonical(sib, &format!("input.super_root_siblings[{i}]"))?;
    }
    Ok(())
}

pub fn check_output_witness_canonical(out: &OutputNoteWitness24, label: &str) -> Result<(), String> {
    check_digest24_canonical(&out.owner_key, &format!("{label}.owner_key"))?;
    if out.value >= aspis_statement::VALUE_LIMIT {
        return Err(format!("{label}.value out of range: {}", out.value));
    }
    Ok(())
}

pub fn check_snapshot_canonical(snapshot: &PairLiveSnapshot24) -> Result<(), String> {
    check_digest24_canonical(&snapshot.current_root, "snapshot.current_root")?;
    for (i, node) in snapshot.frontier.iter().enumerate() {
        check_digest24_canonical(node, &format!("snapshot.frontier[{i}]"))?;
    }
    Ok(())
}

pub fn check_transfer_public_canonical(public: &PrivateTransferPublic24) -> Result<(), String> {
    check_digest24_canonical(&public.anchor_root, "public.anchor_root")?;
    check_digest24_canonical(&public.nullifier, "public.nullifier")?;
    check_m31_canonical(public.asset_id, "public.asset_id")?;
    check_digest24_canonical(&public.recipient_commitment, "public.recipient_commitment")?;
    check_digest24_canonical(&public.change_commitment, "public.change_commitment")?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.fee_amount out of range: {}", public.fee_amount));
    }
    Ok(())
}

pub fn check_withdrawal_public_canonical(public: &WithdrawalPublic24) -> Result<(), String> {
    check_digest24_canonical(&public.anchor_root, "public.anchor_root")?;
    check_digest24_canonical(&public.nullifier, "public.nullifier")?;
    check_m31_canonical(public.asset_id, "public.asset_id")?;
    if public.amount == 0 || public.amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.amount out of range: {}", public.amount));
    }
    check_digest24_canonical(&public.change_commitment, "public.change_commitment")?;
    if public.fee_amount >= aspis_statement::VALUE_LIMIT {
        return Err(format!("public.fee_amount out of range: {}", public.fee_amount));
    }
    Ok(())
}

pub fn check_trace_canonical(trace: &Trace24) -> Result<(), String> {
    for (c, col) in trace.state.iter().enumerate() {
        if col.len() != aspis_statement::pool_v1::f5w24_trace::TRACE_ROWS_24 {
            return Err(format!("trace.state[{c}] unexpected length {}", col.len()));
        }
        for (r, cell) in col.iter().enumerate() {
            if cell.0 >= P {
                return Err(format!(
                    "non-canonical trace cell at state[{c}][{r}]: {}",
                    cell.0
                ));
            }
        }
    }
    for (c, col) in trace.aux.iter().enumerate() {
        if col.len() != aspis_statement::pool_v1::f5w24_trace::TRACE_ROWS_24 {
            return Err(format!("trace.aux[{c}] unexpected length {}", col.len()));
        }
        for (r, cell) in col.iter().enumerate() {
            if cell.0 >= P {
                return Err(format!(
                    "non-canonical trace cell at aux[{c}][{r}]: {}",
                    cell.0
                ));
            }
        }
    }
    Ok(())
}

pub fn build_transfer_trace_24_canonical(
    public: &PrivateTransferPublic24,
    input: &PairInputNoteWitness24,
    recipient: &OutputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), String> {
    check_transfer_public_canonical(public)?;
    check_input_witness_canonical(input)?;
    check_output_witness_canonical(recipient, "recipient")?;
    check_output_witness_canonical(change, "change")?;
    check_snapshot_canonical(&snapshot)?;
    let expected_lane = pair_forest_output_lane_24(&public.nullifier)
        .map_err(|_| "invalid nullifier for output lane".to_string())?;
    if output_lane != expected_lane {
        return Err(format!(
            "output_lane mismatch: supplied={output_lane} derived={expected_lane}"
        ));
    }
    let (trace, stmt) = build_transfer_trace_24(
        public,
        input,
        recipient,
        change,
        snapshot,
        output_lane,
        checkpoint_sequence,
    )
    .map_err(|e| format!("build_transfer_trace_24: {e:?}"))?;
    stmt.validate()
        .map_err(|_| "transfer statement validation failed".to_string())?;
    check_trace_canonical(&trace)?;
    Ok((trace, stmt))
}

pub fn build_withdrawal_trace_24_canonical(
    public: &WithdrawalPublic24,
    input: &PairInputNoteWitness24,
    change: &OutputNoteWitness24,
    snapshot: PairLiveSnapshot24,
    output_lane: u8,
    checkpoint_sequence: u64,
) -> Result<(Trace24, PairForestTerminalStatement24), String> {
    check_withdrawal_public_canonical(public)?;
    check_input_witness_canonical(input)?;
    check_output_witness_canonical(change, "change")?;
    check_snapshot_canonical(&snapshot)?;
    let expected_lane = pair_forest_output_lane_24(&public.nullifier)
        .map_err(|_| "invalid nullifier for output lane".to_string())?;
    if output_lane != expected_lane {
        return Err(format!(
            "output_lane mismatch: supplied={output_lane} derived={expected_lane}"
        ));
    }
    let (trace, stmt) = build_withdrawal_trace_24(
        public,
        input,
        change,
        snapshot,
        output_lane,
        checkpoint_sequence,
    )
    .map_err(|e| format!("build_withdrawal_trace_24: {e:?}"))?;
    stmt.validate()
        .map_err(|_| "withdrawal statement validation failed".to_string())?;
    check_trace_canonical(&trace)?;
    Ok((trace, stmt))
}
