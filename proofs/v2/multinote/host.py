"""Generate only an example, without changing library sources."""
from pathlib import Path
import re
from overlay import HERE, sched

root = Path('src')
crate = root/'crates/aspis-statement'
source = crate/'src'
example = crate/'examples'
raw = (source/'pool_v1/f5w24_trace.rs').read_text()
raw = raw[raw.index('use alloc'):raw.index('pub fn build_transfer_trace_24')]
raw = raw.replace('crate::', 'aspis_statement::').replace('super::','aspis_statement::pool_v1::')
constants = re.findall(r'pub\(crate\) (const DOMAIN_(?:OWNER_KEY|NOTE|NULLIFIER): .*?;)',(source/'spend.rs').read_text())
assert len(constants) == 3
raw = raw.replace('use aspis_statement::spend::{DOMAIN_NOTE, DOMAIN_NULLIFIER, DOMAIN_OWNER_KEY};', '\n'.join(constants))
for name in ('near.links','pay.links'):
    (example/name).write_text((root/name).read_text())
for name, mapping in zip(('A','B'),sched.block_maps()):
    raw += f'const MAP_{name}: &[(usize,usize)] = &{sorted(mapping.items())};\n'
(example/'near.rs').write_text('#![allow(unused_imports, dead_code)]\nextern crate alloc;\n' + raw + (HERE/'witness.rs').read_text())
