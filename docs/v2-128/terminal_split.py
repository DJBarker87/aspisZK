"""Use w_i = a^i + V b^i in E, with a in K and b in M31."""
import terminal_rho as wide
p=wide.p
s=p.read_text()
i=s.index('    let rho=t.scalar(64')
j=s.index('    Ok(w)',i)
s=s[:i]+'''    let r=t.scalar(65,&[],false);
    p.state=t.state;
    let a=r.c0();
    let b=r.c1().c0.a;
    let mut x=K::ONE;
    let mut y=M31::ONE;
    let mut w=aspis_core::r0::heap::filled(QUERIES,E::ZERO).map_err(|_|Error::Allocation)?;
    for item in &mut w {
        *item=E::new(x,K::from_cm31(aspis_core::field::CM31::from_m31(y)));
        x=x.mul(a);
        y=y.mul(b);
    }
'''+s[j:]
s=s.replace('let high=with_coeffs(openings,&p.queries,&p.alpha,g,geo,hook,&projected(w,true,geo)?)?;', 'let high=scalar_folds(p,w,openings,g,geo)?;')
s+="""
#[inline(never)]
fn scalar_folds(p:&Prepared,w:&[E],openings:&[u8],g:&[E;29],geo:&QueryGeometry)->Result<FoldSums,Error>{
    let mut acc=[[0u64;4];38];
    let mut line=[E::ZERO;4];
    let mut right=E::ZERO;
    for i in 0..QUERIES {
        let [ix,iy,lx,ly,lz]=*geo.for_query(i);
        let h=w[i].c1().c0.a;
        let r=h.mul(QUARTER);
        let coeff=[r,r.mul(iy),r.mul(ix),r.mul(ix).mul(iy)];
        let q=&openings[i*OPENING..(i+1)*OPENING];
        let read=|o:usize|u64::from(u32::from_le_bytes(q[o..o+4].try_into().unwrap()));
        for j in 0..38 {
            let (at,step)=if j<30 {(4*j,120)} else {(480+4*(j-30),32)};
            let (a,b,c,d)=(read(at),read(at+step),read(at+2*step),read(at+3*step));
            let (u,v,x,y)=(a+b,c+d,a+P64-b,d+P64-c);
            let signs=[u+v,x+y,u+2*P64-v,x+2*P64-y];
            for k in 0..4 {
                let z=signs[k];
                acc[j][k]+=((z&P64)+(z>>31))*u64::from(coeff[k].0);
            }
        }
        if i%3==2 {
            for row in &mut acc { for x in row { *x=(*x&P64)+(*x>>31); } }
        }
        let v:[E;4]=core::array::from_fn(|s|field(&q[672..800],s));
        let u=v[0].add(v[1]);
        let t=v[2].add(v[3]);
        let a=v[0].sub(v[1]).mul_m31(lx);
        let b=v[3].sub(v[2]).mul_m31(ly);
        let rz=r.mul(lz);
        line[0]=line[0].add(u.add(t).mul_m31(r));
        line[1]=line[1].add(a.add(b).mul_m31(r));
        line[2]=line[2].add(u.sub(t).mul_m31(rz));
        line[3]=line[3].add(a.sub(b).mul_m31(rz));
        right=right.add(v[p.queries[i] as usize%4].mul_m31(h));
    }
    let mut first=[E::ZERO;4];
    for k in 0..4 {
        for j in 0..26 {
            first[k]=first[k].add(g[j].mul_m31(M31::reduce_u64(acc[j][k])));
        }
        for (j,at) in [(26,30),(27,34),(28,26)] {
            first[k]=first[k].add(g[j].mul_qm31(k_of(core::array::from_fn(|l|acc[at+l][k]))));
        }
    }
    Ok(FoldSums{lhs1:cubic(p.alpha[0],first),rhs1:right,rhs2:cubic(p.alpha[1],line)})
}
"""
s=s.replace('#[cfg(any(feature = "tight-base", feature = "final-pair-expansion", test))] #[inline(always)]\nfn k_of','#[inline(always)]\nfn k_of')
p.write_text(s)
