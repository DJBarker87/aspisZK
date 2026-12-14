"""The folded index is monotone, so reuse the sorting permutation."""
from pathlib import Path
import subprocess,sys
subprocess.run([sys.executable,'finalscan.py','word6'],check=True)
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s=p.read_text()
i=s.index('fn merged_merkle<')
j=s.index('\n}',i)
body=s[i:j].replace('let keys = merged_keys(&p.queries, false);','let mut keys = merged_keys(&p.queries, false);')
key='let keys = merged_keys(&p.queries, true);'
assert body.count(key)==1
body=body.replace(key,'''// Floor division preserves order. Low bytes still select the same openings.
    for k in &mut keys {
        *k = ((*k >> 10) << 8) | (*k & 255);
    }''')
p.write_text(s[:i]+body+s[j:])
