"""Status: target not yet established. Private runtime observation; no program edits."""
from pathlib import Path
import glob,sys,shutil,hashlib
r=Path(sys.argv[1]); src=Path(glob.glob('/home/dombarker/.cargo/registry/src/*/solana-syscalls-4.2.1')[0]); dst=r/'solana-syscalls'
shutil.copytree(src,dst)
f=dst/'src/lib.rs';s=f.read_text();print('runtime before',hashlib.sha256(s.encode()).hexdigest()); old='        transaction_context.set_return_data(program_id, return_data)?;'; assert s.count(old)==1
s=s.replace(old,'''        eprintln!("F1SVMRETURN\\t{}", return_data.iter().map(|x| format!("{x:02x}")).collect::<String>());
'''+old);f.with_suffix('.rs.new').write_text(s);f.with_suffix('.rs.new').replace(f); print('runtime after',hashlib.sha256(s.encode()).hexdigest())
f=r/'tree/tools/r1-cost-probe/Cargo.toml';s=f.read_text()+f'\n[patch.crates-io]\nsolana-syscalls = {{ path = "{dst}" }}\n';f.with_suffix('.toml.new').write_text(s);f.with_suffix('.toml.new').replace(f)
shutil.copy(r/'rust/f1_svm.rs',r/'tree/tools/r1-cost-probe/src/bin/f1_svm.rs')
