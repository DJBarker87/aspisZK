//! `cli_wallet_v2`: command-line front end of the `aspis-pay` library.
//!
//! Every command parses its flags, reads the files it names (key files, passphrase files,
//! relayer lists, payee lists, disclosure packages), calls the library, and prints the
//! library's JSON documents on stdout and its notes on stderr. Wallet logic (identity, store,
//! scanning, deposits, proving, relayer and Kora submission, split payments, history) lives in
//! `crates/aspis-pay`.

use std::fs;
use std::io::{BufRead, IsTerminal, Write};
use std::path::Path;
use std::str::FromStr;
use std::sync::Arc;

use aspis_pay::store::check_private_file_mode;
use aspis_pay::*;
use serde_json::{json, Value};
use zeroize::Zeroizing;

type CliResult<T> = std::result::Result<T, Error>;

const USAGE: &str = "usage: cli_wallet_v2 <init|restore|address|new-address|issue-address|export-ivk|export-fvk|history|disclose|verify-disclosure|balance|scan|deposit|deposit-limits|set-deposit-limits|transfer|withdraw|split-status|resume-split|abandon-split|migrate|nonce-status|rekey|relayers> ...";

// ---------------------------------------------------------------------------------------------
// Argument helpers
// ---------------------------------------------------------------------------------------------

fn arg_val<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    args.windows(2).find(|w| w[0] == flag).map(|w| w[1].as_str())
}

fn req_arg<'a>(args: &'a [String], flag: &str) -> CliResult<&'a str> {
    arg_val(args, flag).ok_or_else(|| Error::InvalidInput(format!("missing {flag}")))
}

fn has(args: &[String], flag: &str) -> bool {
    args.iter().any(|a| a == flag)
}

fn parse_num<T: FromStr>(args: &[String], flag: &str, what: &str) -> CliResult<Option<T>> {
    arg_val(args, flag)
        .map(|s| s.parse().map_err(|_| Error::InvalidInput(what.to_string())))
        .transpose()
}

fn pubkey(s: &str) -> CliResult<Pubkey> {
    Pubkey::from_str(s).map_err(|e| Error::InvalidInput(e.to_string()))
}

fn read_secret_file_trimmed(path: &str) -> CliResult<Zeroizing<String>> {
    let p = Path::new(path);
    check_private_file_mode(p, "secret file")?;
    let raw = Zeroizing::new(fs::read(p).map_err(|e| Error::InvalidInput(format!("read {path}: {e}")))?);
    let s = String::from_utf8(raw.to_vec()).map_err(|_| Error::InvalidInput("secret file is not UTF-8".into()))?;
    Ok(Zeroizing::new(s.trim().to_string()))
}

fn load_key(path: &str) -> CliResult<Keypair> {
    let raw = Zeroizing::new(
        fs::read(path).map_err(|e| Error::InvalidInput(format!("read key {path}: {e}")))?,
    );
    Keypair::from_bytes(&raw)
}

fn load_signer(args: &[String], flag: &str) -> CliResult<Option<Arc<dyn Signer>>> {
    arg_val(args, flag).map(|p| load_key(p).map(|k| Arc::new(k) as Arc<dyn Signer>)).transpose()
}

fn load_unlock(args: &[String], file_flag: &str, env_flag: &str, key_flag: &str) -> CliResult<Unlock> {
    let pf = arg_val(args, file_flag);
    let pe = arg_val(args, env_flag);
    let kf = arg_val(args, key_flag);
    if usize::from(pf.is_some()) + usize::from(pe.is_some()) + usize::from(kf.is_some()) != 1 {
        return Err(Error::InvalidInput(format!("supply exactly one of {file_flag}, {env_flag}, or {key_flag}")));
    }
    if let Some(p) = pf {
        Unlock::passphrase_file(Path::new(p))
    } else if let Some(var) = pe {
        let v = std::env::var(var).map_err(|_| Error::InvalidInput(format!("passphrase env var {var} is not set")))?;
        Unlock::passphrase(v.into_bytes())
    } else {
        Unlock::store_key_file(Path::new(kf.unwrap_or_default()))
    }
}

fn rpc_url(args: &[String]) -> CliResult<String> {
    let a = req_arg(args, "--rpc")?;
    Ok(match a.strip_prefix('@') {
        Some(p) => fs::read_to_string(p)
            .map_err(|_| Error::InvalidInput("failed to read rpc url file".into()))?
            .trim()
            .to_string(),
        None => a.trim().to_string(),
    })
}

/// `--relayer`, `--relayers` and `--relayers-file` entries in command-line order.
fn relayer_entries(args: &[String]) -> CliResult<Option<Vec<String>>> {
    let mut out = Vec::new();
    let mut seen = false;
    let mut i = 0;
    while i < args.len() {
        if (args[i] == "--relayer" || args[i] == "--relayers") && i + 1 < args.len() {
            seen = true;
            out.push(args[i + 1].clone());
            i += 2;
            continue;
        }
        if args[i] == "--relayers-file" && i + 1 < args.len() {
            seen = true;
            let txt = fs::read_to_string(&args[i + 1])
                .map_err(|e| Error::InvalidInput(format!("read --relayers-file: {e}")))?;
            match serde_json::from_str::<Value>(&txt) {
                Ok(Value::Array(arr)) => out.extend(arr.iter().filter_map(|v| v.as_str().map(String::from))),
                _ => out.push(txt),
            }
            i += 2;
            continue;
        }
        i += 1;
    }
    Ok(if seen { Some(out) } else { None })
}

fn create_new_0600(path: &str, bytes: &[u8], what: &str) -> CliResult<()> {
    let mut o = fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        o.mode(0o600);
    }
    let mut f = o.open(path).map_err(|e| Error::InvalidInput(format!("{what}: {e}")))?;
    f.write_all(bytes).map_err(|e| Error::InvalidInput(e.to_string()))?;
    f.sync_all().map_err(|e| Error::InvalidInput(e.to_string()))
}

fn print(v: &Value) {
    println!("{}", serde_json::to_string(v).unwrap_or_default());
}

// ---------------------------------------------------------------------------------------------
// Wallet construction
// ---------------------------------------------------------------------------------------------

/// The CLI's event handler: notes to stderr; split plans, split parts and migrated notes to
/// stdout as the JSON documents the CLI has always printed.
fn on_event(e: &Event) {
    match e {
        Event::Note(t) => eprintln!("{t}"),
        Event::SplitPlan(view) => print(&json!({"split_plan": view})),
        Event::SplitPartSettled { part, of, receipt } => {
            print(receipt);
            print(&json!({"split_part": part, "of": of, "state": "settled"}));
        }
        Event::MigratedNote { receipt } => print(receipt),
        _ => {}
    }
}

fn builder(args: &[String], with_rpc: bool) -> CliResult<WalletBuilder> {
    let mut b = Wallet::builder().file_store(req_arg(args, "--store")?)?.on_event(on_event);
    if with_rpc {
        b = b.rpc_url(rpc_url(args)?);
    }
    if let Some(r) = parse_num::<u32>(args, "--kdf-rounds", "bad --kdf-rounds")? {
        b = b.kdf_rounds(r);
    }
    #[cfg(feature = "test-crash-hooks")]
    {
        b = test_hooks::install(b);
    }
    Ok(b)
}

fn open(args: &[String], with_rpc: bool) -> CliResult<blocking::Wallet> {
    let unlock = load_unlock(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    Ok(blocking::Wallet(builder(args, with_rpc)?.unlock(unlock).open_deferred()?))
}

// ---------------------------------------------------------------------------------------------
// Commands
// ---------------------------------------------------------------------------------------------

/// Show the 24-word backup phrase once (stderr, or a `0600` file with `--phrase-out-file`) and
/// require three randomly chosen words typed back on stdin before anything is stored.
fn confirm_phrase(out_file: Option<String>) -> impl Fn(&str) -> aspis_pay::Result<()> + Send + Sync {
    move |phrase: &str| {
        if let Some(out) = &out_file {
            create_new_0600(out, phrase.as_bytes(), "phrase file")?;
            eprintln!("Backup phrase written to the file you named. Store it offline; it is the only way to restore this wallet.");
        } else {
            eprintln!("BACKUP PHRASE (24 words). Write it down now; it is shown once and is the only way to restore this wallet:\n\n{phrase}\n");
        }
        let words: Vec<&str> = phrase.split(' ').collect();
        let mut picks: Vec<usize> = Vec::new();
        while picks.len() < 3 {
            let mut b = [0u8; 1];
            getrandom::fill(&mut b).map_err(|_| Error::Protocol("entropy failed".into()))?;
            let i = usize::from(b[0]) % words.len();
            if !picks.contains(&i) {
                picks.push(i);
            }
        }
        picks.sort_unstable();
        let stdin = std::io::stdin();
        let mut lines = stdin.lock().lines();
        for i in picks {
            eprintln!("Confirm backup: type word #{}:", i + 1);
            let line = lines
                .next()
                .ok_or_else(|| Error::InvalidInput("backup phrase not confirmed (no input)".into()))?
                .map_err(|e| Error::InvalidInput(e.to_string()))?;
            if line.trim().to_lowercase() != words[i] {
                return Err(Error::InvalidInput("backup phrase confirmation failed; nothing was stored".into()));
            }
        }
        Ok(())
    }
}

fn cmd_init(args: &[String]) -> CliResult<()> {
    let deployment = Deployment {
        pool: pubkey(req_arg(args, "--pool")?)?,
        mint: pubkey(req_arg(args, "--mint")?)?,
        registry: pubkey(req_arg(args, "--registry")?)?,
        verifier: pubkey(req_arg(args, "--verifier")?)?,
        upload: pubkey(req_arg(args, "--upload")?)?,
        token_program: arg_val(args, "--token-program").map(pubkey).transpose()?,
        asset_id: parse_num(args, "--asset-id", "bad asset-id")?,
        unit: parse_num(args, "--unit", "bad unit")?,
        domain_hex: arg_val(args, "--domain-hex").map(String::from),
        expected_genesis: arg_val(args, "--expected-genesis").map(String::from),
    };
    let unlock = load_unlock(args, "--passphrase-file", "--passphrase-env", "--store-key-file")?;
    let seed = if let Some(f) = arg_val(args, "--fvk-file").or_else(|| arg_val(args, "--ivk-file")) {
        SeedMode::ViewingKey(read_secret_file_trimmed(f)?)
    } else {
        let key_file = arg_val(args, "--key-file");
        let phrase_file = arg_val(args, "--phrase-file");
        let mode = arg_val(args, "--mode").unwrap_or(if phrase_file.is_some() {
            "random"
        } else if key_file.is_some() {
            "signature-only"
        } else {
            "random"
        });
        match mode {
            "random" => match phrase_file {
                Some(pf) => SeedMode::Phrase(read_secret_file_trimmed(pf)?),
                None => SeedMode::RandomConfirmed(Arc::new(confirm_phrase(arg_val(args, "--phrase-out-file").map(String::from)))),
            },
            "solflare-password" => {
                let kf = key_file.ok_or_else(|| Error::InvalidInput("solflare-password mode needs --key-file (the Solana key)".into()))?;
                let pwf = req_arg(args, "--wallet-password-file")?;
                let signer: Arc<dyn Signer> = Arc::new(load_key(kf)?);
                SeedMode::WalletPassword { signer, password: read_secret_file_trimmed(pwf)? }
            }
            "signature-only" => {
                let kf = key_file.ok_or_else(|| Error::InvalidInput("signature-only mode needs --key-file".into()))?;
                SeedMode::SignatureOnly(load_key(kf)?)
            }
            other => return Err(Error::InvalidInput(format!("unknown --mode {other}"))),
        }
    };
    let (_, created) = blocking::Wallet::create(builder(args, false)?.deployment(deployment).unlock(unlock), seed)?;
    print(created.info.document());
    Ok(())
}

fn cmd_address(args: &[String]) -> CliResult<()> {
    let w = open(args, false)?;
    match parse_num::<u32>(args, "--index", "bad --index")? {
        Some(i) => print(w.address(i)?.document()),
        None => print(w.info()?.document()),
    }
    Ok(())
}

fn cmd_export_ivk(args: &[String]) -> CliResult<()> {
    let w = open(args, false)?;
    let k = w.export_incoming_viewing_key(parse_num(args, "--owners", "bad --owners")?)?;
    if let Some(out) = arg_val(args, "--out-file") {
        create_new_0600(out, k.expose().as_bytes(), "ivk file")?;
        print(&json!({"written": true, "owners": k.owners()}));
    } else {
        print(&json!({"ivk": k.expose(), "owners": k.owners()}));
    }
    Ok(())
}

fn cmd_export_fvk(args: &[String]) -> CliResult<()> {
    let w = open(args, false)?;
    let out = arg_val(args, "--out-file")
        .ok_or_else(|| Error::InvalidInput("--out-file is required (a full viewing key is not printed)".into()))?;
    let k = w.export_full_viewing_key(parse_num(args, "--owners", "bad --owners")?)?;
    create_new_0600(out, k.expose().as_bytes(), "fvk file")?;
    let mut doc = k.public_document();
    doc["written"] = json!(true);
    print(&doc);
    Ok(())
}

fn payee_list(args: &[String]) -> CliResult<Option<String>> {
    arg_val(args, "--payee-file")
        .map(|f| fs::read_to_string(f).map_err(|e| Error::InvalidInput(format!("payee file: {e}"))))
        .transpose()
}

fn cmd_history(args: &[String]) -> CliResult<()> {
    let w = open(args, false)?;
    print(w.history(HistoryOptions { payees: payee_list(args)? })?.document());
    Ok(())
}

fn cmd_disclose(args: &[String]) -> CliResult<()> {
    let out_path = req_arg(args, "--out-file")?;
    let w = open(args, false)?;
    let pkg = if let Some(sig) = arg_val(args, "--signature") {
        w.disclose_payment(sig, arg_val(args, "--payee-address"), payee_list(args)?)?
    } else if let Some(cm) = arg_val(args, "--note-commitment") {
        let sig = arg_val(args, "--note-signature").ok_or_else(|| {
            Error::InvalidInput("--note-signature (the transaction that created the note) is required".into())
        })?;
        w.disclose_note(cm, sig)?
    } else {
        return Err(Error::InvalidInput(
            "give --signature SIG (a payment sent) or --note-commitment CM --note-signature SIG".into(),
        ));
    };
    let doc = pkg.document();
    create_new_0600(out_path, serde_json::to_string_pretty(doc).unwrap_or_default().as_bytes(), "package file")?;
    print(&json!({"written": true, "role": doc["role"], "signature": doc["signature"]}));
    Ok(())
}

fn cmd_verify_disclosure(args: &[String]) -> CliResult<()> {
    let pkg = fs::read_to_string(req_arg(args, "--package")?).map_err(|e| Error::InvalidInput(format!("package: {e}")))?;
    let tx = match arg_val(args, "--tx-file") {
        Some(f) => Some(
            serde_json::from_str(&fs::read_to_string(f).map_err(|e| Error::InvalidInput(e.to_string()))?)
                .map_err(|e| Error::InvalidInput(e.to_string()))?,
        ),
        None => None,
    };
    let rpc = if tx.is_none() { Some(rpc_url(args)?) } else { None };
    let v = block_on(verify_disclosure(&pkg, tx, rpc.as_deref(), arg_val(args, "--pool"), None))?;
    print(v.document());
    Ok(())
}

fn cmd_deposit(args: &[String]) -> CliResult<()> {
    let payer: Arc<dyn Signer> = Arc::new(load_key(req_arg(args, "--payer")?)?);
    let units: u32 = req_arg(args, "--amount")?.parse().map_err(|_| Error::InvalidInput("bad amount".into()))?;
    let w = open(args, true)?;
    let mut o = DepositOptions::units(units);
    o.lane = parse_num(args, "--lane", "bad lane")?;
    o.address_index = parse_num(args, "--address", "bad --address")?;
    o.source_token_account = arg_val(args, "--source-ata").map(String::from);
    o.cosigner = arg_val(args, "--cosigner").map(String::from);
    if let Some(mode_s) = arg_val(args, "--deposit-limits") {
        o.deposit_limits = DepositLimitsMode::parse(mode_s).map_err(Error::InvalidInput)?;
    }
    // The CLI checkpoints only when asked (the pool's keeper normally does it).
    o.checkpoint = has(args, "--checkpoint");
    print(w.deposit_with(payer, o)?.document());
    Ok(())
}

fn parse_bool_flag(args: &[String], flag: &str) -> CliResult<bool> {
    match arg_val(args, flag) {
        Some(s) => match s.trim().to_ascii_lowercase().as_str() {
            "true" | "1" | "yes" | "on" => Ok(true),
            "false" | "0" | "no" | "off" => Ok(false),
            other => Err(Error::InvalidInput(format!("bad {flag} value {other:?}: expected true or false"))),
        },
        None => Ok(has(args, flag)),
    }
}

fn resolve_pool_and_mint(args: &[String]) -> CliResult<(Pubkey, Pubkey)> {
    let pool = match arg_val(args, "--pool") {
        Some(s) => pubkey(s)?,
        None => return Err(Error::InvalidInput("missing --pool".into())),
    };
    let mint = match arg_val(args, "--mint") {
        Some(s) => pubkey(s)?,
        None => aspis_pay::cluster::NATIVE_SOL_MINT,
    };
    Ok((pool, mint))
}

fn cmd_deposit_limits(args: &[String]) -> CliResult<()> {
    let rpc = rpc_url(args)?;
    let (pool, mint) = resolve_pool_and_mint(args)?;
    let mode = match arg_val(args, "--deposit-limits") {
        Some(s) => DepositLimitsMode::parse(s).map_err(Error::InvalidInput)?,
        None => DepositLimitsMode::Auto,
    };
    let doc = block_on(read_deposit_limits(&rpc, pool, mint, mode, None))?;
    print(doc.document());
    Ok(())
}

fn cmd_set_deposit_limits(args: &[String]) -> CliResult<()> {
    let rpc = rpc_url(args)?;
    let (pool, mint) = resolve_pool_and_mint(args)?;
    let auth_path = arg_val(args, "--authority")
        .or_else(|| arg_val(args, "--payer"))
        .ok_or_else(|| Error::InvalidInput("missing --authority".into()))?;
    let authority: Arc<dyn Signer> = Arc::new(load_key(auth_path)?);
    let paused = parse_bool_flag(args, "--paused")?;
    let max_deposit: u64 = parse_num(args, "--max-deposit", "bad --max-deposit")?.unwrap_or(0);
    let max_total: u64 = parse_num(args, "--max-total", "bad --max-total")?.unwrap_or(0);
    let doc = block_on(set_deposit_limits(&rpc, pool, mint, authority, paused, max_deposit, max_total, None))?;
    print(doc.document());
    Ok(())
}

/// External keeper for `--keeper <keeper_binary>:<config_json>`: runs `keeper once <config>`.
fn keeper_runner(spec: &str) -> CliResult<Arc<dyn Fn() -> aspis_pay::Result<Value> + Send + Sync>> {
    let parts: Vec<String> = spec.splitn(2, ':').map(String::from).collect();
    if parts.len() != 2 {
        return Err(Error::InvalidInput("--keeper expects <keeper_binary>:<config_json>".into()));
    }
    Ok(Arc::new(move || {
        let out = std::process::Command::new(&parts[0])
            .args(["once", &parts[1]])
            .output()
            .map_err(|e| Error::Protocol(format!("keeper exec: {e}")))?;
        if !out.status.success() {
            return Err(Error::Protocol("keeper_v2 once failed".into()));
        }
        let line = String::from_utf8_lossy(&out.stdout);
        serde_json::from_str(line.trim().lines().last().unwrap_or("{}"))
            .map_err(|_| Error::Protocol("bad keeper_v2 JSON".into()))
    }))
}

/// Interactive approval of a split payment (`--approve-split` skips it).
fn ask_split(_view: &Value) -> aspis_pay::Result<()> {
    if !std::io::stdin().is_terminal() {
        return Err(Error::InvalidInput("split payment needs approval: re-run with --approve-split; nothing was sent".into()));
    }
    eprint!("Type yes to send these payments: ");
    let _ = std::io::stderr().flush();
    let mut line = String::new();
    std::io::stdin().read_line(&mut line).map_err(|e| Error::InvalidInput(e.to_string()))?;
    if line.trim() != "yes" {
        return Err(Error::InvalidInput("not approved; nothing was sent".into()));
    }
    Ok(())
}

fn settings(args: &[String]) -> CliResult<SpendSettings> {
    let split = if has(args, "--no-split") {
        SplitPolicy::Never
    } else if has(args, "--approve-split") {
        SplitPolicy::Approve
    } else {
        SplitPolicy::Ask(Arc::new(ask_split))
    };
    Ok(SpendSettings {
        max_fee: parse_num(args, "--max-fee", "bad --max-fee")?,
        expect_fee: parse_num(args, "--expect-fee", "bad expect-fee")?,
        expiry_window: parse_num(args, "--expiry-window", "bad --expiry-window")?,
        note_commitment: arg_val(args, "--note-commitment").map(String::from),
        split,
        checkpoint: CheckpointPolicy {
            payer: load_signer(args, "--checkpoint-payer")?,
            wait_secs: parse_num(args, "--checkpoint-wait", "bad --checkpoint-wait")?.unwrap_or(0),
            keeper: arg_val(args, "--keeper").map(keeper_runner).transpose()?,
        },
        allow_rpc_destination_facts: has(args, "--allow-rpc-destination-reads"),
        profile: std::env::var("ASPIS_CLI_PROFILE").ok().as_deref() == Some("1"),
    })
}

fn pay_options(args: &[String]) -> CliResult<PayOptions> {
    let payer = load_signer(args, "--payer")?;
    let submission = if has(args, "--self-submit") {
        Submission::SelfSubmit(payer.clone().ok_or_else(|| {
            Error::InvalidInput("--self-submit requires --payer <KEYPAIR_FILE>".into())
        })?)
    } else if let Some(k) = arg_val(args, "--kora") {
        Submission::Kora(k.to_string())
    } else if let Some(r) = relayer_entries(args)? {
        Submission::Relayers(r)
    } else {
        Submission::Automatic
    };
    if has(args, "--self-submit") && arg_val(args, "--kora").is_some() {
        return Err(Error::InvalidInput("cannot combine --self-submit / --destination-pays with --kora".into()));
    }
    if has(args, "--destination-pays") {
        return Err(Error::InvalidInput("--destination-pays is only valid for withdrawals".into()));
    }
    Ok(PayOptions { submission, fallback_payer: payer, settings: settings(args)? })
}

fn withdraw_options(args: &[String]) -> CliResult<WithdrawOptions> {
    let payer = load_signer(args, "--payer")?;
    if (has(args, "--self-submit") || has(args, "--destination-pays")) && arg_val(args, "--kora").is_some() {
        return Err(Error::InvalidInput("cannot combine --self-submit / --destination-pays with --kora".into()));
    }
    let mode = if has(args, "--destination-pays") {
        WithdrawMode::DestinationPays(payer.ok_or_else(|| {
            Error::InvalidInput("--destination-pays requires --payer <DEST_KEYPAIR_FILE>".into())
        })?)
    } else if has(args, "--self-submit") {
        WithdrawMode::PayFromWallet {
            payer: payer.ok_or_else(|| Error::InvalidInput("--self-submit requires --payer <KEYPAIR_FILE>".into()))?,
            acknowledge_linkage: has(args, "--allow-withdrawal-self-submit") || has(args, "--confirm-withdrawal-link"),
        }
    } else if let Some(k) = arg_val(args, "--kora") {
        WithdrawMode::Kora(k.to_string())
    } else if let Some(r) = relayer_entries(args)? {
        WithdrawMode::Relayers(r)
    } else {
        WithdrawMode::Automatic
    };
    Ok(WithdrawOptions { mode, settings: settings(args)? })
}

fn print_outcome(o: &PaymentOutcome) {
    match o {
        PaymentOutcome::Single(r) => print(r.document()),
        // Parts were printed as they settled (see `on_event`).
        PaymentOutcome::Split { summary, .. } => print(summary),
    }
}

fn cmd_spend(args: &[String], is_withdrawal: bool) -> CliResult<()> {
    let to = req_arg(args, "--to")?.to_string();
    let units: u32 = req_arg(args, "--amount")?.parse().map_err(|_| Error::InvalidInput("bad amount".into()))?;
    let w = open(args, true)?;
    let outcome = if is_withdrawal {
        w.withdraw(&to, units, withdraw_options(args)?)?
    } else {
        w.pay(&to, units, pay_options(args)?)?
    };
    print_outcome(&outcome);
    Ok(())
}

fn cmd_resume_split(args: &[String]) -> CliResult<()> {
    let w = open(args, true)?;
    let p = pay_options(args)?;
    let o = w.resume_split(p.settings, p.submission)?;
    print_outcome(&o);
    Ok(())
}

fn cmd_migrate(args: &[String]) -> CliResult<()> {
    let to = req_arg(args, "--to")?.to_string();
    let w = open(args, true)?;
    print(w.migrate(&to, pay_options(args)?)?.document());
    Ok(())
}

fn cmd_rekey(args: &[String]) -> CliResult<()> {
    let new = load_unlock(args, "--new-passphrase-file", "--new-passphrase-env", "--new-store-key-file")?;
    let w = open(args, false)?;
    print(w.rekey(new)?.document());
    Ok(())
}

fn cmd_relayers(args: &[String]) -> CliResult<()> {
    let w = open(args, false)?;
    let r = if has(args, "--reset-default") {
        w.set_relayers(None)?
    } else if has(args, "--clear") {
        w.set_relayers(Some(Vec::new()))?
    } else if let Some(s) = arg_val(args, "--set") {
        w.set_relayers(Some(vec![s.to_string()]))?
    } else {
        w.relayers()?
    };
    print(r.document());
    Ok(())
}

fn run(cmd: &str, rest: &[String]) -> CliResult<()> {
    match cmd {
        "init" | "restore" => cmd_init(rest),
        "address" => cmd_address(rest),
        "new-address" => open(rest, false)?.new_address().map(|a| print(a.document())),
        "issue-address" => open(rest, false)?.issue_address().map(|a| print(a.document())),
        "export-ivk" => cmd_export_ivk(rest),
        "export-fvk" => cmd_export_fvk(rest),
        "history" => cmd_history(rest),
        "disclose" => cmd_disclose(rest),
        "verify-disclosure" => cmd_verify_disclosure(rest),
        "migrate" => cmd_migrate(rest),
        "balance" => open(rest, false)?.balance().map(|b| print(b.document())),
        "scan" => open(rest, true)?.sync().map(|s| print(s.document())),
        "deposit" => cmd_deposit(rest),
        "deposit-limits" => cmd_deposit_limits(rest),
        "set-deposit-limits" => cmd_set_deposit_limits(rest),
        "transfer" => cmd_spend(rest, false),
        "withdraw" => cmd_spend(rest, true),
        "split-status" => open(rest, false)?.split_status().map(|d| print(d.document())),
        "resume-split" => cmd_resume_split(rest),
        "abandon-split" => open(rest, false)?.abandon_split().map(|had| print(&json!({"abandoned": had}))),
        "nonce-status" => builder(rest, false)?.nonce_status_blocking().map(|d| print(d.document())),
        "rekey" => cmd_rekey(rest),
        "relayers" => cmd_relayers(rest),
        #[cfg(feature = "test-crash-hooks")]
        "test-try-reserve" => test_hooks::try_reserve(rest),
        #[cfg(feature = "test-crash-hooks")]
        "test-crash-intent" => test_hooks::crash_intent(rest),
        other => Err(Error::InvalidInput(format!("unknown command: {other}"))),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 2 {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    if let Err(e) = run(&args[1], &args[2..]) {
        if let Error::SplitStopped(r) = &e {
            print(&r.record);
        }
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

/// Crash hooks for the recovery suites (`--features test-crash-hooks`).
#[cfg(feature = "test-crash-hooks")]
mod test_hooks {
    use super::*;

    fn kill_self() {
        extern "C" {
            fn kill(pid: i32, sig: i32) -> i32;
            fn getpid() -> i32;
        }
        // SAFETY: sends SIGKILL to this process; used only by the crash-recovery tests.
        unsafe {
            let _ = kill(getpid(), 9);
        }
    }

    pub(super) fn install(b: WalletBuilder) -> WalletBuilder {
        let point = std::env::var("ASPIS_CLI_TEST_CRASH_POINT").ok();
        let crash: Option<Arc<dyn Fn(&str) + Send + Sync>> =
            point.map(|p| Arc::new(move |at: &str| if at == p { kill_self() }) as Arc<dyn Fn(&str) + Send + Sync>);
        let fail = std::env::var("ASPIS_CLI_TEST_SPLIT_FAIL_PART").ok().and_then(|s| s.parse().ok());
        b.test_hooks(crash, fail)
    }

    pub(super) fn try_reserve(args: &[String]) -> CliResult<()> {
        let raw = fs::read(req_arg(args, "--pair-file")?).map_err(|_| Error::InvalidInput("failed to read pair file".into()))?;
        print(&builder(args, false)?.__test_try_reserve(raw)?);
        Ok(())
    }

    pub(super) fn crash_intent(args: &[String]) -> CliResult<()> {
        builder(args, false)?.__test_crash_intent().map(|_| ())
    }
}
