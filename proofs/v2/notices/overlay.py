"""Apply notices to a separate copy of the PIN-6 R13 tree."""
import base64
import hashlib
import os
from pathlib import Path
from browser import apply
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
ROOT = Path(sys.argv[1]).resolve()
if ROOT == V2.parents[1] or not (ROOT / "Cargo.toml").is_file():
    raise SystemExit("supply a separate PIN-6 build tree")
wallet = ROOT / "v2-browser-wallet"
src = wallet / "src"
web = wallet / "web"
cli = ROOT / "docs/v2-128/cli-wallet/src"
service = ROOT / "v2-wallet-service/src"


def edit(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        raise SystemExit(f"unexpected anchor in {path.name}: {old[:50]}")
    path.write_text(text.replace(old, new))


def verify(manifest, skip=()):
    for row in (V2 / manifest).read_text().splitlines():
        digest, name = row.split()
        if name in skip:
            continue
        file = ROOT / name
        if file.resolve() != file or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise SystemExit("wrong PIN-6 input " + name)


verify("xclient6/closure-sources6.sha256")
if sys.argv[2:] == ["--integrity"]:
    digest = hashlib.sha256((web / "pkg/v2_browser_wallet_bg.wasm").read_bytes()).digest()
    edit(web / "flow-worker.js", "sha256-txfvMEmew0faQuxxs4T7m4ppXLzwyHhIb8C2rVtpUS8=",
         "sha256-" + base64.b64encode(digest).decode())
    print("WASM", digest.hex())
    raise SystemExit

r13 = "pin20/pin20-client-r13.sha256"
verify(r13)
verify("pin18/pin18-client-r12.sha256", {row.split()[1] for row in (V2 / r13).read_text().splitlines()})
# R13 inserts three commands into the help line of the recovery patch.
patch = (V2 / "harden7/wallet.patch").read_text().replace(
    "withdraw|migrate", "withdraw|split-status|resume-split|abandon-split|migrate")
subprocess.run(["git", "apply", "--directory=docs/v2-128/cli-wallet", "-"],
               input=patch, text=True, cwd=ROOT,
               env=dict(os.environ, GIT_CEILING_DIRECTORIES=str(ROOT.parent)), check=True)
for name, dest in [("notice.rs", src / "notice.rs"), ("cli.rs", cli / "notices.rs"),
                   ("mailbox.rs", service / "mailbox.rs")]:
    if dest.exists() or dest.is_symlink():
        raise SystemExit("unexpected module " + dest.name)
    shutil.copyfile(HERE / name, dest)

edit(src / "lib.rs", "pub mod keys_v2;", "pub mod keys_v2;\npub mod notice;")
edit(src / "keys_v2.rs", "    /// Viewing keys (X-Wing seed and change-envelope key).", '''
    /// One X-Wing child per invoice under the incoming viewing root.
    pub fn notice_key(&self, handle: &[u8; 32]) -> XWingDecapsulationKey {
        let seed = hk_expand(&self.prk_view(), &[b"aspis:v2:notice:1:key", handle]);
        XWingDecapsulationKey::from_seed(*seed)
    }

    /// Viewing keys (X-Wing seed and change-envelope key).''')
edit(service / "bin/relayer_v2.rs", 'fn main() {',
     '#[path = "../mailbox.rs"]\nmod mailbox;\n\nfn main() {')
edit(service / "bin/relayer_v2.rs", '    if method == "GET" && path == "/fees" {', '''
    if path == "/notices/v1" {
        let (code, page) = mailbox::serve(&method, &body);
        respond(&mut stream, code, "application/octet-stream", &page);
        return;
    }

    if method == "GET" && path == "/fees" {''')
edit(wallet / "demo_server_v2.py", "'/account-facts': 'facts'",
     "'/account-facts': 'facts', '/notices/v1': 'facts'")

main = cli / "main.rs"
sys.path.insert(0, str(V2 / "keytree13"))
import confirm
confirm.apply(main)
edit(main, "mod store;", "mod store;\nmod notices;")
edit(main, '        "recover" => cmd_init(rest, true),', '''        "invoice" => notices::command(rest, true),
        "poll" => notices::command(rest, false),
        "recover" => cmd_init(rest, true),''')
edit(main, "init|restore|recover|address", "init|restore|recover|invoice|poll|address")
edit(main, "    verify_genesis(rpc, store)?;", '''    scan_history(store_dir, id, store, rpc, None)
}

fn scan_history(
    store_dir: &Path,
    id: &WalletIdentity,
    store: &mut Value,
    rpc: &mut CliRpc,
    poll: Option<&Option<BTreeSet<[u8; 40]>>>,
) -> Result<Value, String> {
    verify_genesis(rpc, store)?;''')
edit(main, '    save_store(store_dir, id, store)?;\n\n    let mut out = summary',
     '    if poll.is_none() { save_store(store_dir, id, store)?; }\n\n    let mut out = summary')
edit(main, '    let ns_cb = Arc::clone(&nonce_store);', '''    let packet = if args.iter().any(|s| s == "--notice") {
        Some(v2_browser_wallet::notice::prepare(req_arg(args, "--notice")?, to_str, &prepared.request)?)
    } else { None };
    let ns_cb = Arc::clone(&nonce_store);''')
edit(main, '    // Local sent record', '''    let posted = packet.as_deref().map(|p| notices::mailbox(relayer_url, Some(p)).is_ok());
    // Local sent record''')
edit(main, '            "nonce_records": nonce_count,', '''            "notice_posted": posted,
            "nonce_records": nonce_count,''')

balance = src / "balance_v2.rs"
edit(balance, '    let mut out = if let Some(ivk)', '''    let mut mailbox = k["mailbox"].clone();
    let mut hints = None;
    let mut out = if let Some(ivk)''')
edit(balance, '        let (xw, ck) = tree.viewing_keys();', '''        if let Some(page) = k["page"].as_str() {
            let raw = STANDARD.decode(page).unwrap_or_default();
            hints = crate::notice::poll(&tree, &deployment24(&v).map_err(err)?, &mut mailbox, &raw);
        }
        let (xw, ck) = tree.viewing_keys();''')
edit(balance, '            high_water, &carried, &cands, &sent, txs, snapshot_rows,',
     '            high_water, &carried, &cands, &sent, txs, snapshot_rows, None,')
edit(balance, 'Resolver::Tree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows,',
     'Resolver::Tree(&tree), high_water, &carried, &cands, &sent, txs, snapshot_rows, hints.as_ref(),')
edit(balance, '    out.summary["scan"] = json!({', '''    if k["page"].is_string() {
        out.summary["display"]["provisional"] = json!(hints.is_some());
        out.summary["display"]["targets"] = json!(hints.as_ref().map(BTreeSet::len));
    }
    out.summary["scan"] = json!({
        "mailbox": mailbox,''')
edit(balance, '&BTreeMap::new(), txs, snapshot_rows)', '&BTreeMap::new(), txs, snapshot_rows, None)')
edit(balance, '    snapshot_rows: Vec<Value>,\n) -> Result<BalanceOut, JsValue> {\n    let d',
     '    snapshot_rows: Vec<Value>,\n    hints: Option<&BTreeSet<[u8;40]>>,\n) -> Result<BalanceOut, JsValue> {\n    let d')
# Filter only the recipient envelope. Every commitment still enters the forest.
for path, cm, predicate in [(main, "rcm_d", "poll.and_then(Option::as_ref)"), (balance, "rcm", "hints")]:
    old = f"""                                    payloads.push((
                                        encode_digest24_canonical(&{cm}),
                                        counts[lane] * 2,
                                        rct.to_vec(),
                                    ));"""
    edit(path, old, f"""                                    let candidate = encode_digest24_canonical(&{cm});
                                    if {predicate}.is_none_or(|s| s.contains(&candidate)) {{
                                        payloads.push((candidate, counts[lane] * 2, rct.to_vec()));
                                    }}""")

apply(HERE, web, edit)
verify("xclient6/closure-sources6.sha256")
print("419 PIN-6 client inputs unchanged")
