"""Collect the four K coordinates and one scalar coordinate in one base-lane pass."""
import terminal_split as split
p=split.p
s=p.read_text()
i=s.index('    let low=with_coeffs(')
j=s.index('    let combine=',i)
s=s[:i]+'''    let c=projected(w,false,geo)?;
    let (h,base)=joint_base(openings,g,geo,w,&c.circle)?;
    let low=joint_low(openings,&p.queries,&p.alpha,g,geo,hook,&c,&h)?;
    let high=scalar_folds(p,w,openings,g,geo,base)?;
'''+s[j:]
i=s.index('fn scalar_folds(')
part=s[i:].replace('geo:&QueryGeometry)', 'geo:&QueryGeometry,mut first:[E;4])')
part=part.replace('for j in 0..38','for j in 26..38').replace('for row in &mut acc {','for row in &mut acc[26..] {')
a=part.index('    let mut first=')
b=part.index('        for (j,at)',a)
part=part[:a]+'''    for k in 0..4 {
'''+part[b:]
s=s[:i]+part
i=s.index('fn with_coeffs(')
j=s.index('    #[cfg(feature = "tight-base")]',i)
k=s.index('    hook.note(Phase::QueryPart(0, 1));',j)
l=s.index('\n}',k)+2
s+='\n#[inline(never)]\n'+s[i:j].replace('fn with_coeffs','fn joint_low').replace('c: &Coefficients)','c: &Coefficients,h:&[[K;4]])')+'    first_fold_base(&mut first,g,h)?;\n'+s[k:l]
s+="""
#[inline(never)]
fn joint_base(openings:&[u8],g:&[E;29],geo:&QueryGeometry,w:&[E],circle:&[[K;4]])->Result<(Vec<[K;4]>,[E;4]),Error> {
    let mut raw=aspis_core::r0::heap::filled(520,0u64).map_err(|_|Error::Allocation)?;
    let acc:&mut [u64;520]=raw.as_mut_slice().try_into().map_err(|_|Error::Allocation)?;
    for i in 0..QUERIES {
        let q:&[u8;480]=openings[i*OPENING..i*OPENING+480].try_into().map_err(|_|Error::Parse)?;
        let [ix,iy,_,_,_]=*geo.for_query(i);
        let r=w[i].c1().c0.a.mul(QUARTER);
        let high=[r,r.mul(iy),r.mul(ix),r.mul(ix).mul(iy)];
        let mut l=[0u64;20];
        for k in 0..4 {
            let v=circle[i][k];
            l[5*k]=v.c0.a.0 as u64;
            l[5*k+1]=v.c0.b.0 as u64;
            l[5*k+2]=v.c1.a.0 as u64;
            l[5*k+3]=v.c1.b.0 as u64;
            l[5*k+4]=high[k].0 as u64;
        }
"""
a=s.index('    for lane in 0..26 {',s.index('fn base_query('))
b=s.index('\n}',a)
s+=s[a:b].replace('16 * lane','20 * lane').replace('4 * k + j','5 * k + j').replace('for j in 0..4','for j in 0..5')
s+="""
        if i%3==2 {
            for block in acc.chunks_exact_mut(20) {
"""
for n in range(20):
    s+=f'                block[{n}]=(block[{n}]&P64)+(block[{n}]>>31);\n'
s+="""
            }
        }
    }
    let mut h=aspis_core::r0::heap::filled(26,[K::ZERO;4]).map_err(|_|Error::Allocation)?;
    let mut first=[E::ZERO;4];
    for j in 0..26 { for k in 0..4 {
        let a=20*j+5*k;
        h[j][k]=k_of([acc[a],acc[a+1],acc[a+2],acc[a+3]]);
        first[k]=first[k].add(g[j].mul_m31(M31::reduce_u64(acc[a+4])));
    }}
    Ok((h,first))
}
"""
p.write_text(s)
