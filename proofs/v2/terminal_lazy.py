"""Sum the wrapped terms before multiplying by 2+i."""
from pathlib import Path
import sys
sys.argv[1:] = []
import terminal_mul as base
lines = ["""    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        const P: u64 = 2147483647;
        const PP: u64 = P * P;
        let fold = |x: u64| (x & P) + (x >> 31);
        let red = |x: u64| {let y = fold(fold(x)); M31((if y >= P {y-P} else {y}) as u32)};"""]
lines.extend(l for l in base.body[1:] if 'let x' in l or 'let y' in l)

# Split into blocks of at most two CM31 products. Each component before
# folding lies in [0,4P^2]. One fold gives at most 5P, two blocks at most 10P.
def component(start,stop,k,imag):
    pieces = []
    for i in range(start,stop,2):
        j = min(i+2,stop)
        terms = []
        for a in range(i,j):
            b = (k-a)%4
            terms.append(f'x{2*a}*y{2*b+imag}')
            terms.append(('+' if imag else '-')+f'x{2*a+1}*y{2*b+1-imag}')
        block = ('' if imag else f'{j-i}*PP+') + '+'.join(terms[::2]) + ''.join(terms[1::2])
        pieces.append('fold('+block+')')
    return ' + '.join(pieces) or '0'

for k in range(4):
    for start,stop,prefix in ((0,k+1,'l'),(k+1,4,'h')):
        for imag in range(2):
            lines.append(f'        let {prefix}{imag} = {component(start,stop,k,imag)};')
    lines += [f'        let z{2*k} = red(l0 + 2*h0 + 10*P - h1);',
              f'        let z{2*k+1} = red(l1 + h0 + 2*h1);']
lines.append(base.body[-1])
base.p.write_text(base.ref[:base.i]+'\n'.join(lines)+base.ref[base.j:])
