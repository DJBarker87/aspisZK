"""Record only the fee-37 withdrawal in a private LiteSVM host build."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
host = Path("harness/stage/proofs/emission/r1-cost-probe")
binary = host / "src/bin/compose5.rs"
subprocess.run([sys.executable, here.parent / "funds9/witness.py", binary], check=True)
src = binary.read_text()
start = "    let (tx2_cu, tx2_bytes, ret_2) ="
end = "    ensure!(tx2_cu <= STRICT_LIMIT as u64);"
assert src.count(start) == src.count(end) == 1 and ".with_sigverify(true)" in src
src = src.replace(start, '    std::fs::create_dir("observing")?;\n' + start)
src = src.replace(end, '    std::fs::rename("observing", "observed")?;\n' + end)
binary.write_text(src)

# Only the host's solana-program-runtime changes. The two SBF files stay pinned.
manifest = host / "Cargo.toml"
with manifest.open("a") as out:
    out.write('\n[patch.crates-io]\nsolana-program-runtime = { path = "../../../../../runtime" }\n')
lock = host / "Cargo.lock"
lines = lock.read_text().splitlines(keepends=True)
i = lines.index('name = "solana-program-runtime"\n')
assert lines[i+1].strip() == 'version = "4.2.1"'
assert lines[i+2].startswith("source =") and lines[i+3].startswith("checksum =")
lock.write_text("".join(lines[:i+2] + lines[i+4:]))

runtime = Path("runtime/src/invoke_context.rs")
text = runtime.read_text()
anchor = "        self.process_executable_chain(compute_units_consumed, timings)"
assert text.count(anchor) == 1
runtime.write_text(text.replace(anchor, r'''        let observe = |phase: &str, ctx: &Self| {
            use std::{path::Path, fs::write};
            let root = Path::new("observing");
            if !root.is_dir() { return; }
            let tx = &ctx.transaction_context;
            let ix = tx.get_current_instruction_context().unwrap();
            let folder = root.join(format!("{}-{phase}", ix.get_index_in_trace()));
            std::fs::create_dir(&folder).unwrap();
            write(folder.join("program"), ix.get_program_key().unwrap().to_bytes()).unwrap();
            write(folder.join("instruction"), ix.get_instruction_data()).unwrap();
            let (pid, bytes) = tx.get_return_data();
            write(folder.join("return-id"), pid.to_bytes()).unwrap();
            write(folder.join("return"), bytes).unwrap();
            for i in 0..ix.get_number_of_instruction_accounts() {
                let acc = ix.try_borrow_instruction_account(i).unwrap();
                let mut header = acc.get_key().to_bytes().to_vec();
                header.extend(acc.get_owner().to_bytes());
                header.extend(acc.get_lamports().to_le_bytes());
                header.extend(acc.get_rent_epoch().to_le_bytes());
                header.extend([acc.is_signer() as u8, acc.is_writable() as u8, acc.is_executable() as u8]);
                write(folder.join(format!("{i}.meta")), header).unwrap();
                write(folder.join(format!("{i}.data")), acc.get_data()).unwrap();
            }
        };
        observe("pre", self);
        let outcome = self.process_executable_chain(compute_units_consumed, timings);
        if outcome.is_ok() { observe("post", self); }
        outcome'''))
