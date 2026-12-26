use super::*;
use v2_browser_wallet::notice;

// Ignore user curl configuration (cookies, redirects, logging). No per-wallet headers.
pub(super) fn mailbox(base: &str, packet: Option<&[u8]>) -> Result<Vec<u8>, String> {
    let url = format!("{}/notices/v1", base.trim_end_matches('/'));
    let mut cmd = Command::new("curl");
    cmd.args([
        "-q",
        "--silent",
        "--fail",
        "--globoff",
        "--max-time",
        "10",
        "--max-filesize",
        &notice::PAGE.to_string(),
        "--proto",
        "=http,https",
        "--write-out",
        "%{http_code}",
    ]);
    if packet.is_some() {
        cmd.args([
            "-H",
            "Content-Type: application/octet-stream",
            "--data-binary",
            "@-",
        ]);
    }
    let mut child = cmd
        .arg("--")
        .arg(url)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|_| "mailbox transport")?;
    if let Some(p) = packet {
        let _ = child.stdin.take().unwrap().write_all(p);
    }
    let out = child.wait_with_output().map_err(|_| "mailbox transport")?;
    if !out.status.success() || !out.stdout.ends_with(b"200") {
        return Err("mailbox unavailable".into());
    }
    Ok(out.stdout[..out.stdout.len() - 3].to_vec())
}

pub(super) fn command(args: &[String], invoice: bool) -> Result<(), String> {
    let dir = PathBuf::from(req_arg(args, "--store")?);
    let secret = load_unlock_secret(
        args,
        "--passphrase-file",
        "--passphrase-env",
        "--store-key-file",
    )?;
    let _lock = file_lock::LockGuard::acquire(&dir.join(".lock"))?;
    let id = WalletIdentity::load_encrypted(&dir.join(IDENTITY_FILE), &secret)?;
    let mut doc = load_store(&dir, &id)?;
    let Keys::Tree(tree) = &id.keys else {
        return Err("tree wallet required".into());
    };
    let d = v2_browser_wallet::local_payment_v2::deployment24(&deployment_from_store(&doc)?)?;
    if invoice {
        let result = notice::issue(tree, &d, &mut doc["mailbox"])?;
        save_store(&dir, &id, &doc)?;
        println!("{result}");
        return Ok(());
    }
    let mut rpc = CliRpc::new(resolve_rpc_arg(req_arg(args, "--rpc")?)?);
    let page = mailbox(req_arg(args, "--relayer")?, None).unwrap_or_default();
    let hints = notice::poll(tree, &d, &mut doc["mailbox"], &page);
    // Persist even early hints. Revisit every finalised occurrence from the beginning
    // without moving the incremental cursor or writing provisional notes into the store.
    save_store(&dir, &id, &doc)?;
    for field in [
        "last_signature",
        "lane_sequences",
        "seen_signatures",
        "events",
        "recovered_notes",
        "unresolved",
        "skipped_payloads",
        "spend_events",
        "carriers",
        "transactions",
        "spent_nullifiers",
    ] {
        doc[field] = Value::Null;
    }
    let mut result = scan_history(&dir, &id, &mut doc, &mut rpc, Some(&hints))?;
    result["provisional"] = json!(hints.is_some());
    result["targets"] = json!(hints.as_ref().map(BTreeSet::len));
    println!("{result}");
    Ok(())
}
