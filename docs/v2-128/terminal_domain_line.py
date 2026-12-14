"""Combine the two line passes and apply each cubic only once."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/one_tx.rs')
s=Path('domain/one_tx.rs').read_text()
i=s.index('    let low=joint_low(')
j=s.index('\n}',i)
s=s[:i]+'''    let lo=joint_low(openings,&p.queries,&p.alpha,g,geo,hook,&c,&h)?;
    let hi=scalar_folds(p,w,openings,g,geo,base)?;
    let lhs1=cubic(p.alpha[0],core::array::from_fn(|k|join_parts(lo[k],hi[k])));
    let (rhs1,rhs2)=line_sums(openings,p,&c,w,geo)?;
    Ok(FoldSums{lhs1,rhs1,rhs2})'''+s[j:]
i=s.index('fn scalar_folds(')
j=s.index('fn joint_base(',i)
part=s[i:j].replace('Result<FoldSums,','Result<[E;4],')
part=part.replace('    let mut line=[E::ZERO;4];','').replace('    let mut right=E::ZERO;','')
part=part[:part.index('        let v:[E;4]')]+part[part.index('    }\n    for k in 0..4 {\n        for (j,at)'):]
part=part[:part.index('    Ok(FoldSums')]+'''    Ok(first)
}

#[inline(never)]
'''+part[part.index('fn joint_low('):]
part=part[:part.index('    let lhs1 =')]+'''    Ok(finish_e4(&first))
}
#[inline(never)]
'''
s=s[:i]+part+s[j:]
s+="""
#[inline(always)]
fn join_parts(x:E,y:E)->E {x.add(E::new(y.c1().mul(E::U),y.c0()))}
#[inline(never)]
fn line_sums(openings:&[u8],p:&Prepared,c:&Coefficients,weights:&[E],geo:&QueryGeometry)->Result<(E,E),Error> {
    let mut lo:[EbyKDot;5]=core::array::from_fn(|_|EbyKDot::new());
    let mut hi=[[0u64;8];5];
    for i in 0..QUERIES {
        let q=&openings[i*OPENING..(i+1)*OPENING];
        let v:[E;4]=core::array::from_fn(|s|field(&q[672..800],s));
        let [_,_,lx,ly,lz]=*geo.for_query(i);
        let u=v[0].add(v[1]);
        let t=v[2].add(v[3]);
        let a=v[0].sub(v[1]).mul_m31(lx);
        let b=v[3].sub(v[2]).mul_m31(ly);
        let high=weights[i].c1().c0.a;
        let h=high.mul(QUARTER);
        let hz=h.mul(lz);
        let l=c.line[i][0];
        let lz=c.line[i][3];
        let vals=[u.add(t),a.add(b),u.sub(t),a.sub(b),v[p.queries[i] as usize%4]];
        let low=[l,l,lz,lz,c.rho[i]];
        let scale=[h,h,hz,hz,high];
        for k in 0..5 {
            lo[k].push_lean(vals[k],low[k]);
            let limbs=vals[k].to_limbs();
            for j in 0..8 {hi[k][j]+=limbs[j] as u64 * scale[k].0 as u64;}
        }
        if i%3==2 {for row in &mut hi {for x in row {*x=(*x&P64)+(*x>>31);}}}
    }
    let mut out=[E::ZERO;5];
    for k in 0..5 {
        let upper=E::from_limbs(hi[k].map(|x|M31::reduce_u64(x).0)).ok_or(Error::Parse)?;
        out[k]=join_parts(lo[k].value(),upper);
    }
    Ok((out[4],cubic(p.alpha[1],[out[0],out[1],out[2],out[3]])))
}
"""
p.write_text(s)
