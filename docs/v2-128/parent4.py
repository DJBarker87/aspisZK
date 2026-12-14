"""Specialize a one-known-child four-way parent for every child offset."""
from pathlib import Path
import sys
s=Path('mixed.orig').read_text()
i=s.index('                let cut=',s.index('if bits==2 &&'))
j=s.index('                at+=96;',i)
body='                let a: &[u8;96]=siblings.try_into().unwrap();\n'
body+='                match ix[i]&3 {\n'
for t in range(4):
    cut=t*32
    body+=f'                    {t if t<3 else "_"} => {{\n'
    if sys.argv[1]=='gather':
        parts=['&[0x52,4]']
        if cut:parts.append(f'&a[..{cut}]')
        parts.append('&val[i]')
        if cut<96:parts.append(f'&a[{cut}..]')
        body+='                        val[w]=hash.digest(&['+','.join(parts)+']);\n'
    else:
        if cut:body+=f'                        buf[2..{2+cut}].copy_from_slice(&a[..{cut}]);\n'
        body+=f'                        buf[{2+cut}..{34+cut}].copy_from_slice(&val[i]);\n'
        if cut<96:body+=f'                        buf[{34+cut}..130].copy_from_slice(&a[{cut}..]);\n'
    body+='                    }\n'
body+='                }\n'
if sys.argv[1]!='gather':
    body+='                hash.digest_into(&[&buf[..130]], &mut val[w]);\n'
Path('crates/aspis-r1-cost-probe/src/one_tx.rs').write_text(s[:i]+body+s[j:])
