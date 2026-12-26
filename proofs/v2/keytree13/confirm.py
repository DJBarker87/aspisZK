"""Require confirmation of each exact request before the next split payment."""
from pathlib import Path
import hashlib
import sys

def apply(main):
    source = main.read_text()
    def edit(old, new, count=1):
        nonlocal source
        if source.count(old) != count:
            raise ValueError("R13 anchor: " + old[:55])
        source = source.replace(old, new)

    edit('/// `resume-split`: after a stop or a crash, scan, mark the parts whose input note is spent on\n'
         '/// chain as settled, show the remaining parts for approval and send them.', '''
// The caller has checked the finalised transaction, program, pool, master and domain.
fn record_split_confirmation(plan: &mut Value, request: &[u8]) {
    if let Some(parts) = plan.get_mut("parts").and_then(Value::as_array_mut) {
        let bytes = hex(request);
        for part in parts {
            if part["submitted_request"].as_str() == Some(bytes.as_str()) {
                part["confirmed_request"] = json!(bytes);
            }
        }
    }
}

fn confirmed_part(p: &Value) -> bool {
    p["submitted_request"].as_str().is_some_and(|r|
        r.len() == 2 * TERMINAL_REQUEST_24_BYTES && p["confirmed_request"].as_str() == Some(r))
}

fn require_prefix(plan: &Value, idx: usize) -> Result<(), String> {
    let parts = plan["parts"].as_array().ok_or("missing split plan")?;
    if idx >= parts.len() || !parts[..idx].iter().all(|p| p["state"] == "settled" && confirmed_part(p)) {
        return Err("previous split payment lacks finalised confirmation".into());
    }
    Ok(())
}

/// Reconcile each saved request against the finalised scan before asking for approval.''')
    edit('                let mut chg_env: Option<Vec<u8>> = None;', '''                record_split_confirmation(&mut store["split_plan"], &data[..TERMINAL_REQUEST_24_BYTES]);
                let mut chg_env: Option<Vec<u8>> = None;''')
    edit('            if st != "settled" {\n                match nf_of.get(&cm) {', '''            if st == "settled" && !confirmed_part(&doc["split_plan"]["parts"][i]) {
                return Err("earlier split lacks exact confirmation; review history before abandoning".into());
            }
            if st != "settled" {
                match nf_of.get(&cm) {''')
    edit('                    Some(nf) if spent.contains(nf) => {', '''                    Some(nf) if spent.contains(nf) => {
                        require_prefix(&doc["split_plan"], i)?;
                        if !confirmed_part(&doc["split_plan"]["parts"][i]) {
                            return Err(format!("part {} input spent without matching request", i + 1));
                        }''')
    edit('        return cmd_spend_one(args, is_withdrawal);',
         '        return cmd_spend_one(args, is_withdrawal, None);', 2)
    edit('fn cmd_spend_one(args: &[String], is_withdrawal: bool)',
         'fn cmd_spend_one(args: &[String], is_withdrawal: bool, split: Option<usize>)')
    edit('        match cmd_spend_one(&a2, is_withdrawal) {',
         '        match cmd_spend_one(&a2, is_withdrawal, Some(idx)) {')
    edit('''                split_store_update(args, |d, _| {
                    d["split_plan"]["parts"][idx]["state"] = json!("settled");
                    Ok(())
                })?;
''','')
    edit('            d["split_plan"]["parts"][idx]["state"] = json!("submitted");', '''            require_prefix(&d["split_plan"], idx)?;
            if d["split_plan"]["parts"][idx]["state"] != "planned" {
                return Err("split part already started".into());
            }
            d["split_plan"]["parts"][idx]["state"] = json!("submitted");''')
    edit('    record_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex, &input_cm_hex)?;', '''    // Hold the wallet lock across the last plan check, submission and confirmation.
    if let Some(i) = split {
        let plan = &mut store_doc["split_plan"];
        require_prefix(plan, i)?;
        let part = &plan["parts"][i];
        if part["state"] != "submitted" || part["note_commitment"] != input_cm_hex
            || part["amount"] != amount || plan["to"] != to_str || plan["fee"] != fee_amount
            || plan["kind"] != if is_withdrawal { "withdrawal" } else { "transfer" } {
            return Err("split plan changed before submission".into());
        }
        plan["parts"][i]["submitted_request"] = json!(hex(&body[8..8 + TERMINAL_REQUEST_24_BYTES]));
        plan["parts"][i]["confirmed_request"] = Value::Null;
    } else if store_doc["split_plan"].is_object() {
        return Err("finish or abandon the split payment first".into());
    }
    record_pending_spend(&store_dir, &id, &mut store_doc, &input_nf_hex, &input_cm_hex)?;''')
    edit('    let nonce_count = nonce_store', '''    if let Some(i) = split {
        let part = &mut store_doc["split_plan"]["parts"][i];
        if !confirmed_part(part) {
            return Err("awaiting finalised split payment; resume after confirmation".into());
        }
        part["state"] = json!("settled");
        save_store(&store_dir, &id, &store_doc)?;
    }
    let nonce_count = nonce_store''')
    edit('mod split_tests {', '''mod split_tests {
    #[test]
    fn require_exact_confirmation() {
        let request = [3u8; TERMINAL_REQUEST_24_BYTES];
        let mut plan = json!({"parts":[{"submitted_request":hex(&request),"state":"submitted"},{}]});
        assert!(require_prefix(&plan, 0).is_ok());
        assert!(require_prefix(&plan, 1).is_err());
        plan["parts"][0]["state"] = json!("settled");
        assert!(require_prefix(&plan, 1).is_err());
        let mut changed = request;
        changed[TERMINAL_REQUEST_24_BYTES - 1] ^= 1;
        record_split_confirmation(&mut plan, &changed);
        assert!(require_prefix(&plan, 1).is_err());
        record_split_confirmation(&mut plan, &request);
        assert!(require_prefix(&plan, 1).is_ok());
        plan["parts"][0]["submitted_request"] = json!(hex(&changed));
        assert!(require_prefix(&plan, 1).is_err());
    }
''')
    main.write_text(source)

if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve() / "docs/v2-128/cli-wallet/src/main.rs"
    if hashlib.sha256(path.read_bytes()).hexdigest() != "bef40797dbf6f579d3eb253caf8ee8d882204c57f36d835de149b78aff7aa89b":
        raise SystemExit("expected pin20 R13 CLI")
    apply(path)
