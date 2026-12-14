"""Eight-coordinate residual batching on the packed one-transaction path."""
import terminal_inverse as inv
p=inv.p
s=p.read_text()
# Separate the packed transcript from the legacy checkpoint path.
a=s.index('fn coefficients(')
b=s.index('\n}',a)+2
s+='\n#[inline(never)]\n'+s[a:b].replace('fn coefficients(rho: K,','fn projected(weights: &[E], high: bool,').replace('    let mut power = K::ONE;','').replace('        let [ix,','        let power = if high { weights[i].c1() } else { weights[i].c0() };\n        let [ix,').replace('        power = power.mul(rho);','')
s+='''
#[inline(never)]
fn wide_batch<H:Digest32>(p:&mut Prepared,hash:H)->Result<Vec<E>,Error>{
    let mut t=Transcript::resume(hash,p.state);
    let rho=t.scalar(64,&[],false);
    p.state=t.state;
    let mut w=aspis_core::r0::heap::filled(QUERIES,E::ONE).map_err(|_|Error::Allocation)?;
    for i in 1..QUERIES { w[i]=w[i-1].mul(rho); }
    Ok(w)
}
#[inline(never)]
fn wide_folds(p:&Prepared,w:&[E],openings:&[u8],g:&[E;29],geo:&QueryGeometry,hook:Hook)->Result<FoldSums,Error>{
    if openings.len()!=QUERIES*OPENING {return Err(Error::Parse);}
    let low=with_coeffs(openings,&p.queries,&p.alpha,g,geo,hook,&projected(w,false,geo)?)?;
    let high=with_coeffs(openings,&p.queries,&p.alpha,g,geo,hook,&projected(w,true,geo)?)?;
    let combine=|x:E,y:E|x.add(E::new(y.c1().mul(E::U),y.c0()));
    Ok(FoldSums{lhs1:combine(low.lhs1,high.lhs1),rhs1:combine(low.rhs1,high.rhs1),rhs2:combine(low.rhs2,high.rhs2)})
}
'''
i=s.index('fn verify_hooked<')
j=s.index('    if sums.lhs1',i)
part=s[i:s.index('    let c = coefficients(',i)].replace('let p = prepare_packed','let mut p = prepare_packed')
s=s[:i]+part+'''    let w=wide_batch(&mut p,hash)?;
    let sums=wide_folds(&p,&w,openings,&g,&geometry,hook)?;
'''+s[j:]
s=s.replace('Some(&c.rho)','Some(&w)').replace('powers: Option<&[K]>','powers: Option<&[E]>')
i=s.index('fn query_weight_mle(')
j=s.index('// Prover-only',i)
part=s[i:j].replace('r: &[E; 6]) -> Result<E, Error>', 'r: &[E; 6], powers: Option<&[E]>) -> Result<E, Error>').replace('let mut dot = EbyKDot::new();','let mut dot = crate::fast_pairing::EbyEDot::new();').replace('dot.push(product, power)', 'dot.push(product, if let Some(v)=powers { v[i] } else { E::from_qm31(power) })').replace('{ v[i] } else { power }','{ v[i] } else { E::from_qm31(power) }')
s=s[:i]+part+s[j:]
s=s.replace('query_weight_mle(p, geometry, &r)?','query_weight_mle(p, geometry, &r, powers)?')
i=s.rindex('fn final_sumcheck_vectors<')
j=s.index('    let mut a = Accumulator',i)
k=s.index('\n}',j)
part=s[i:j].replace('Vec<K>','Vec<E>').replace('let p = prepare_packed','let mut p = prepare_packed').replace('let sums = fold_sums(openings, &p.queries, p.rho, &p.alpha, &g, &geometry, Hook::NONE)?;', '''let w=wide_batch(&mut p,hash)?;
    let sums=wide_folds(&p,&w,openings,&g,&geometry,Hook::NONE)?;''')
s=s[:i]+part+'''    let mut query=alloc::vec![E::ZERO;64];
    for i in 0..QUERIES {
        let z=geometry.line_z[i];
        let mut node=z.mul(z).double().sub(M31::ONE);
        let mut basis=[M31::ONE;64];
        for b in 0..6 {
            let n=1usize<<b;
            for j in 0..n {basis[n+j]=basis[j].mul(node);}
            node=node.mul(node).double().sub(M31::ONE);
        }
        for j in 0..64 {query[j]=query[j].add(w[i].mul_m31(basis[j]));}
    }
    Ok((p,claim,sums.rhs2,f,relation,query))'''+s[k:]
i=s.rindex('fn final_sumcheck_rounds<')
s=s[:i]+s[i:].replace('query: &[K]','query: &[E]',1).replace('lambda.mul_qm31(query[j])','lambda.mul(query[j])',1)
assert s.count('wide_batch(&mut p,hash)')==2
p.write_text(s)
