"""Horner over CM31[t]/(t^n - (2+i)). Pairs in ascending t order."""
def kernel(n, lazy=False):
    d = 2*n
    # Each wrapped coefficient of x is multiplied by 2+i once per round.
    body = [f"""#[inline(never)]
fn horner{d}(x: [u64;{d}], p: &[[u64;{d}];28]) -> [u64;{d}] {{
    const P: u64 = 2147483647;
    let fold = |v:u64| (v & P) + (v >> 31);
    let red = |v:u64| {{ let v=fold(fold(v)); if v>=P {{v-P}} else {{v}} }};"""]
    for i in range(1,n):
        body += [f"    let r{i} = red(2*x[{2*i}] + P - x[{2*i+1}]);",
                 f"    let s{i} = red(x[{2*i}] + 2*x[{2*i+1}]);"]
    body += ["    let mut a = p[27];", "    for j in (0..27).rev() {", "        a = ["]
    for k in range(d):
        terms = []
        for l in range(n):
            t = k//2-l
            b = t%n
            r,s = (f'x[{2*b}]',f'x[{2*b+1}]') if t>=0 else (f'r{b}',f's{b}')
            left,right = (s,r) if k%2 else (r,f'(P-{s})')
            terms += [f'a[{2*l}]*{left}', f'a[{2*l+1}]*{right}']
        # 4*(P-1)*P + (P-1) < 2^64. Fold each half before summing.
        h = '+'.join(terms[:n])
        t = '+'.join(terms[n:])
        body += [f'            red(fold({h}) + fold({t}) + p[j][{k}]),']
    body += ['        ];', '    }', '    a', '}']
    if lazy:
        # Each half <= 4P^2. Folded halves plus a digit <= 19P.
        # After two folds P is a redundant zero until final output.
        for i, line in enumerate(body):
            if 'red(fold(' in line:
                body[i] = line.replace('red(fold(', 'fold(fold(fold(')[:-2] + ')),'
        body[-2] = '    a.map(red)'
    return '\n'.join(body)+'\n'

def insert(s, mode):
    i = s.index('{', s.index('fn semantic_value(', s.index('#[cfg(feature = "lazy-horner")]')))
    j = s.index('\n}', i)
    if mode in ('fast8','lazy8'):
        body = """
    let convert = |q: QM31| {
        let [a,b,c,d] = [q.c0.a.0,q.c0.b.0,q.c1.a.0,q.c1.b.0];
        let z = core::hint::black_box(0u64);
        [a as u64,b as u64,z,z,c as u64,d as u64,z,z]
    };
    let out = horner8(convert(alpha[round]), &polynomial.map(convert));
    assert!(out[2] | out[3] | out[6] | out[7] == 0);
    use aspis_core::field::{CM31,M31};
    let pair = |i:usize| CM31::new(M31(out[i] as u32),M31(out[i+1] as u32));
    QM31 { c0:pair(0), c1:pair(4) }"""
        return s[:i+1]+body+s[j:]+'\n'+kernel(4, mode == 'lazy8')
    n = int(mode[-1])//2
    body = """
    let convert = |q: QM31| {
        let [a,b,c,d] = [q.c0.a.0,q.c0.b.0,q.c1.a.0,q.c1.b.0];
        [a as u64,b as u64,c as u64,d as u64EXTRA]
    };
    let out = hornerD(convert(alpha[round]), &polynomial.map(convert));
    core::hint::black_box(out);
""".replace('EXTRA', ',a as u64,d as u64' if n==3 else '').replace('hornerD',f'horner{2*n}')
    return s[:i+1]+body+s[i+1:]+'\n'+kernel(n)
