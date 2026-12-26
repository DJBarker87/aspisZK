"""Specialize each of the eight possible child placements at compile time."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
source=Path('domain/one_tx.rs')
if not source.exists(): source.write_bytes(p.read_bytes())
s=source.read_text()
i=s.index('                let cut=',s.index('fn oct_parents<'))
j=s.index('                hash.digest_into',i)
lines=['                let sib:&[u8;224]=siblings.try_into().map_err(|_|Error::Parse)?;',
       '                match ix[i]&7 {']
for k in range(8):
    at=32*k
    lines.append(f'                    {k if k<7 else "_"} => {{')
    if at: lines.append(f'                        buf[2..{2+at}].copy_from_slice(&sib[..{at}]);')
    lines.append(f'                        buf[{2+at}..{34+at}].copy_from_slice(&val[i]);')
    if at<224: lines.append(f'                        buf[{34+at}..258].copy_from_slice(&sib[{at}..]);')
    lines.append('                    }')
lines.append('                }')
p.write_text(s[:i]+'\n'.join(lines)+'\n'+s[j:])
