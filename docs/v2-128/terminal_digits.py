"""Convert a SHA block to radix p by expanding 2^32 = 2(p+1)."""
from math import comb
from pathlib import Path
from hashlib import sha256
import terminal_lazy

s = Path('clean/sampler.rs').read_text()
assert sha256(s.encode()).hexdigest() == 'e4093d3ddba045a522fcbc9566e69041f4cbf8e9fa695edf660313605c50e948'
def emit(n):
    lines = ['    const M: u64 = 2147483647;', '    let carry = 0u64;']
    for j in range(8):
        lines.append(f'    let x{j} = u32::from_le_bytes(block[{4*j}..{4*j+4}].try_into().unwrap()) as u64;')
    bound = 0
    for i in range(n):
        coeff = [comb(j,i)*(1<<j) for j in range(i,8)]
        bound += (2**32-1)*sum(coeff)
        assert bound < 2**48
        bound //= 2**31-1
        terms = ' + '.join(f'{c}*x{j}' for j,c in enumerate(coeff,i))
        lines += [f'    let a = carry + {terms};',
                  '    let h = a >> 31;',
                  '    let t = (a & M) + h;',
                  '    let extra = (t + 1) >> 31;',
                  f'    let d{i} = (t - extra*M) as u32;']
        if i+1<n or n==8:
            lines.append('    let carry = h + extra;')
    digits = '['+', '.join(f'd{i}' for i in range(n))+']'
    lines.append('    '+(digits if n==4 else f'({digits}, carry as u32)'))
    return '\n'.join(lines)

for name,n in [('qm31_digits',4),('low_base_p_digits',8)]:
    i = s.index('fn '+name+'(')
    j = s.index('\n}',i)
    head = s[i:s.index('{',i)+1]
    s = s[:i]+head+'\n'+emit(n)+s[j:]
Path('crates/aspis-r1-cost-probe/src/sampler.rs').write_text(s)

if __import__('os').environ.get('COMPARE') == '1':
    import terminal_mul as m
    m.p.write_text(m.ref[:m.i]+'\n'.join(terminal_lazy.lines)+m.original+m.ref[m.j:])
    p = Path('crates/aspis-r1-cost-probe/src/sampler.rs')
    s = p.read_text()
    original = Path('clean/sampler.rs').read_text()
    for name in ['qm31_digits','low_base_p_digits']:
        i = original.index('fn '+name+'(')
        j = original.index('\n}', i)+2
        s += '\npub '+original[i:j].replace('fn '+name,'fn baseline_'+name)+'\n'
        s = s.replace('fn '+name+'(', 'pub fn '+name+'(',1)
    p.write_text(s)
