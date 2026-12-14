"""Accumulate all 38 scalar lanes before reconstructing the three K products."""
import terminal_domain_line as line
p=line.p
s=p.read_text()
i=s.index('    let (h,base)=joint_base')
j=s.index('    let (rhs1,rhs2)',i)
s=s[:i]+'''    let merged=joint_base(openings,g,geo,w,&c.circle)?;
    let lhs1=cubic(p.alpha[0],merged);
'''+s[j:]
i=s.index('fn scalar_folds(')
s=s[:i]+s[s.index('fn joint_base(',i):]
s=s.replace('Result<(Vec<[K;4]>,[E;4]),Error>','Result<[E;4],Error>').replace('filled(520,0u64)','filled(760,0u64)').replace('[u64;520]','[u64;760]')
i=s.index('fn joint_base(')
j=s.index('    let mut h=aspis_core',i)
part=s[i:j].replace('[u8;480]','[u8;608]').replace('i*OPENING+480','i*OPENING+608')
part=part.replace('for lane in 0..26 {\n        let at = 4 * lane;', '''for lane in 0..38 {
        let (at,stride)=if lane<30 {(4*lane,120)} else {(480+4*(lane-30),32)};''')
assert 'stride' in part
part=part.replace('read(120 + at)','read(stride + at)').replace('read(240 + at)','read(2*stride + at)').replace('read(360 + at)','read(3*stride + at)')
s=s[:i]+part+'''    let mut first:[EbyKDot;4]=core::array::from_fn(|_|EbyKDot::new());
    let mut high=[E::ZERO;4];
    for j in 0..26 { for k in 0..4 {
        let a=20*j+5*k;
        first[k].push_lean(g[j],k_of([acc[a],acc[a+1],acc[a+2],acc[a+3]]));
        high[k]=high[k].add(g[j].mul_m31(M31::reduce_u64(acc[a+4])));
    }}
    for (j,offset) in [(26,30),(27,34),(28,26)] {
        for k in 0..4 {
            let a=offset*20+5*k;
            let mut low=K::ZERO;
            for t in 0..4 {
                let component=k_of(core::array::from_fn(|u|acc[a+20*t+u]));
                let basis=k_of(core::array::from_fn(|u|u64::from(t==u)));
                low=low.add(basis.mul(component));
            }
            first[k].push_lean(g[j],low);
            let h=k_of(core::array::from_fn(|t|acc[a+20*t+4]));
            high[k]=high[k].add(g[j].mul_qm31(h));
        }
    }
    Ok(core::array::from_fn(|k|join_parts(first[k].value(),high[k])))
}
'''+s[s.index('#[inline(always)]\nfn join_parts',j):]
p.write_text(s)
