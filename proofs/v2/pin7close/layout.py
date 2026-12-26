"""Retain the published corrections to unchanged records during relocation."""

PUBLIC = "6fc1cbab6d1a4a4ec0c0eb795a39c351a2f2dac8"
PREVIOUS = "a4bc4e101ee38bacf28d98daaff42f6966d6b215"


def install(out, rev, export_tree, git):
    v = out / "proofs/v2"
    changed = set(git("diff", "--name-only", "--no-renames", PREVIOUS, rev,
                      "--", "docs/v2-128").splitlines())
    # Restore the public versions of unchanged files, including the audited
    # release tables, frozen Unlink sources and the edits to old citations.
    files = git("ls-tree", "-r", "--name-only", PUBLIC, "proofs/v2").splitlines()
    public = set(files)
    restore = []
    for path in files:
        rel = path.removeprefix("proofs/v2/")
        if ("docs/v2-128/" + rel not in changed or rel in ("README.md", "MAINCAND.md")):
            restore.append(path)
    for f in v.rglob("*"):
        if not f.is_file():
            continue
        rel = f.relative_to(v).as_posix()
        if "docs/v2-128/" + rel not in changed and "proofs/v2/" + rel not in public:
            f.unlink()
    for i in range(0, len(restore), 800):
        export_tree(PUBLIC, out, restore[i:i+800])
    export_tree(PUBLIC, out, ["demo-solflare-browser/vendor/solana-system-interface-1.0.0/Cargo.toml",
                              "history/v5-mainnet-release/v5-mainnet-demo.md",
                              "README.md", "REVIEWERS.md", "TRUST.md", "docs/COVERAGE.md",
                              "docs/V1.md", "CITATION.cff"])
    update_guides(out)


def update_guides(out):
    """Keep the previous deployment and its measurements under their own pin."""
    v = out / "proofs/v2"

    def replace(path, edits):
        lines = path.read_text().splitlines(keepends=True)
        for prefix, text in edits.items():
            i, = [i for i, line in enumerate(lines) if line.startswith(prefix)]
            lines[i] = text + "\n"
        path.write_text("".join(lines))

    record = "[PIN-7 replay](proofs/v2/PIN7CLOSE.md)"
    check = ("The first command compares the Rust files with the [main manifest]"
             "(proofs/v2/relocate/main-files.sha256) and checks the master codec, Pool and wallet changes "
             "against the PIN-7 hashes. The second checks client R13 and the default expiry of 900 slots.")
    replace(out / "README.md", {
        "Aspis is a shielded": "Aspis is a shielded pool for SOL and SPL tokens. A Solana program verifies a 65,372-byte Circle STARK over M31 and settles the payment in the same transaction. The [Lean proofs](proofs/v2/CLOSEOUT7.md) cover custody, soundness and wallet privacy under the stated execution and randomness assumptions.",
        "| **One transaction**": "| **One transaction** | After staging the proof and afterstate, the largest of 32 signed payments in the [PIN-7 matrices](proofs/v2/V2-PIN-7.md#signed-litesvm-measurements) cost 1,267,599 CU including settlement. A [wider search](proofs/v2/VAULTBUMP.md#search-over-proofs) reached 1,278,289 CU. |",
        "| **Soundness**": "| **Soundness** | For one submission without prior queries, the probability of an unauthorised spend without an extracted witness is below 2⁻¹³³ under the [oracle log condition](proofs/v2/CLOSEOUT7.md#counting-the-verifier-calls), without grinding. |",
        "| **Lean**": f"| **Lean** | {record} and [axiom baseline](proofs/v2/auditfix/axioms-pin6.tsv) |",
        "The first command": check,
        "## Devnet": "## Devnet measurements on PIN-6",
    })
    root = out / "README.md"
    root.write_text(root.read_text().replace("The four programs of the release pin", "The four PIN-6 programs"))
    replace(v / "README.md", {
        "The program set": "The [program record](V2-PIN-7.md) covers master version 5 and the [R13 wallets](WALLET13.md). The [formal replay](PIN7CLOSE.md) includes the [Pool theorems](CLOSEOUT7.md).",
        "| Programs, sizes": "| Programs, sizes, compute units and signed tests | [V2-PIN-7.md](V2-PIN-7.md) |",
        "| Proof redo": "| Lean replay and axiom comparison | [PIN7CLOSE.md](PIN7CLOSE.md) |",
        "| Devnet and Edgenet": "| PIN-6 devnet and Edgenet | [DEVNET6.md](DEVNET6.md), [EDGENET6.md](EDGENET6.md) |",
        "From the repository root": "Run `bash proofs/v2/pin20/pin_check20.sh .` from the repository root. For the Lean checks see [PIN7CLOSE.md](PIN7CLOSE.md).",
    })
    r = out / "REVIEWERS.md"
    replace(r, {
        "Every proof, test": "The [PIN-7 Pool](proofs/v2/V2-PIN-7.md) stores the SPL authority bump in byte 50 of the version 5 master. The [R13 overlay](proofs/v2/pin21/client-delta.sha256) updates the wallet readers and keeper. The [earlier deployment](proofs/v2/DEVNET6.md) used PIN-6.",
        "Charon `0.1.315`": "I used Charon 0.1.315 and Aeneas `0d21a9ec` for the [Lean translations](proofs/v2/pin21/pin21-lean.sha256). The [client input comparison](proofs/v2/V2-PIN-7.md#reproduction) identifies the shared codec change.",
        "The devnet verifier": "Run both commands at the repository root.",
        "and add `--elf-dir": check + " Pass `--elf-dir DIR` or `--lean-dir DIR` to compare independently rebuilt files.",
        "The signed LiteSVM suites": "The [PIN-7 signed tests](proofs/v2/V2-PIN-7.md#signed-litesvm-measurements) cover both registry formats and two SPL authority bumps. All 32 payments settled. All 128 altered transactions left protected state unchanged.",
    })
    s = r.read_text()
    s = s[:s.index("The replay compiles")] + f"See the {record} for the source selection, commands, measurements and axiom comparison.\n\n" + s[s.index("## The headline"):]
    s = s.replace("On devnet the pinned programs", "On devnet the PIN-6 programs")
    s = s.replace("Across all 181 audited declarations", "Across the original 181 audited declarations")
    import re
    for line in (v / "pin21/pin21-elf.tsv").read_text().splitlines()[1:]:
        name, size, sha, *_ = line.split("\t")
        label = {"aspis_pool.so": "Pool", "aspis_r1_cost_probe_program.so": "Verifier"}.get(name)
        if label:
            s, count = re.subn(r"(?m)^\| " + label + r" \| [\d,]+ \| .*", f"| {label} | {int(size):,} | `{sha}` |", s)
            assert count == 1
    for line in (v / "pin21/pin21-lean.sha256").read_text().splitlines():
        sha, name = line.split()
        if name.endswith("/Funs.lean"):
            prefix = "(`" + name.split("/")[0] + "`) | "
            s, count = re.subn(re.escape(prefix) + r"`[a-f0-9]{64}`", prefix + "`" + sha + "`", s)
            assert count == 1
    r.write_text(s)
    replace(out / "TRUST.md", {
        "The Rust compiler": "I rely on the Rust compiler, the sBPF tools, the loader and the Agave runtime to preserve the behaviour of the translated code. The [program record](proofs/v2/V2-PIN-7.md) gives the source and binary hashes. The [devnet deployments](proofs/v2/DEVNET6.md) used the previous pin.",
    })
    replace(out / "docs/COVERAGE.md", {
        "All of the theorems": "The [PIN-7 replay](../proofs/v2/PIN7CLOSE.md) covers the Pool and wallet results. The tables retain the earlier PIN-6 measurements with their original references.",
        "## Tested": "## Tests on PIN-6",
        "## Measured": "## Measurements on PIN-6",
    })
