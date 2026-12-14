#!/usr/bin/env python3
"""Independent power-basis comparison of the actual benchmarked core types."""
from pathlib import Path
import sys
root=Path(sys.argv[1]);base=(root/'evidence/differential.rs').read_text();s='use aspis_core::field::{M31,CM31,QM31,WideExact as E};\n'+base[:base.index('fn main()')]
s+='''fn main(){assert!(!cfg!(debug_assertions));let mut seed=53u64;
let mut next=||{seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;(seed%P) as u32};
'''
for d in (1,2,4,8):
    cv=lambda a:f'M31({a}[0])' if d==1 else f'CM31::new(M31({a}[0]),M31({a}[1]))' if d==2 else f'QM31{{c0:CM31::new(M31({a}[0]),M31({a}[1])),c1:CM31::new(M31({a}[2]),M31({a}[3]))}}' if d==4 else f'E::from_limbs({a}).unwrap()'
    un=lambda z:f'[{z}.0]' if d==1 else f'[{z}.a.0,{z}.b.0]' if d==2 else f'[{z}.c0.a.0,{z}.c0.b.0,{z}.c1.a.0,{z}.c1.b.0]' if d==4 else f'{z}.to_limbs()'
    if d==4:conv='|a:[u32;4]|vec![red(a[0] as u64+2*P-2*a[1] as u64),red(a[2] as u64+2*P-2*a[3] as u64),a[1],a[3]]';f=[5,0,-4,0,1]
    elif d==8:conv='|a:[u32;8]|{let a=[a[0],a[1],a[4],a[5],a[2],a[3],a[6],a[7]];(0..8).map(|j|if j<4{red(a[2*j] as u64+2*P-2*a[2*j+1] as u64)}else{a[2*(j-4)+1]}).collect::<Vec<_>>() }';f=[5,0,0,0,-4,0,0,0,1]
    else:conv=f'|a:[u32;{d}]|a.to_vec()';f=[0,1] if d==1 else [1,0,1]
    sq='x.mul(x)' if d==1 else 'x.square()'
    s+=f'''{{let convert={conv};for case in 0..10000{{let a:[u32;{d}]=core::array::from_fn(|_|if case==0{{0}}else if case==1{{P as u32-1}}else{{next()}});let b:[u32;{d}]=core::array::from_fn(|_|if case==0{{0}}else if case==1{{P as u32-1}}else{{next()}});let x={cv('a')};let y={cv('b')};let z=x.mul(y);assert_eq!(convert({un('z')}),generic(&convert(a),&convert(b),&{f}));let z={sq};assert_eq!(convert({un('z')}),generic(&convert(a),&convert(a),&{f}));let z=x.add(y);assert_eq!({un('z')}.to_vec(),(0..{d}).map(|j|((a[j] as u64+b[j] as u64)%P) as u32).collect::<Vec<_>>());}}
println!("core degree {d}: 10000 products, squares and additions passed");}}
'''
s+='}\n';(root/'crates/aspis-r1-cost-probe/examples/tower_core.rs').write_text(s)
