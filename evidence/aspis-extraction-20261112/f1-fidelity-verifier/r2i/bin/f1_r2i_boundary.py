"""Status: target not yet established. Add byte-identical Rust boundary item to test harness."""
from pathlib import Path
import re,sys,hashlib
root=Path(sys.argv[1]); src=root/'tree/programs/r1-cost-probe/src/lib.rs'
item=re.search(r'fn set_return_data_v1\(data: &\[u8\]\) \{\n.*?\n\}',src.read_text()).group()
print('copied Rust item sha256',hashlib.sha256(item.encode()).hexdigest(),item,sep='\n')
f=root/'rust/f1_host.rs'; s=f.read_text(); s=s.replace('fn selftest(out: &str) {',item+'\n\nfn selftest(out: &str) {'); s=s.replace('    let mut r = Rng(0x46314649444c5459);','''    set_syscall_stubs(Box::new(Stubs { clock: None }));
    for n in [0usize, 1, 792, 1024] {
        let b: Vec<u8> = (0..n).map(|i| (i % 256) as u8).collect();
        set_return_data_v1(&b);
        o.push(format!("return-v1\\t{}\\t()", n));
    }
    for b in RETURN_DATA.lock().unwrap().iter() { eprintln!("F1REC\\treturn\\t{}", hex(b)); }
    RETURN_DATA.lock().unwrap().clear();
    let mut r = Rng(0x46314649444c5459);''');
# Full sequence, preserving existing count field.
s=s.replace('\\"return_data_sets\\":{},','\\"return_data_sets\\":{},\\"return_sequence\\":[{}],').replace('ret, rets.len(), writes.join', 'ret, rets.len(), rets.iter().map(|b| format!("\\\"{}\\\"", hex(b))).collect::<Vec<_>>().join(","), writes.join')
f.with_suffix('.rs.new').write_text(s); f.with_suffix('.rs.new').replace(f)
