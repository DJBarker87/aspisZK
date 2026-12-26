"""Reuse the four common factors and the fold's rho powers."""
import terminal_factor as f
p=f.root/'weights.rs'
s=p.read_text()
i=s.index('        for k in 0..3 { for d in 0..5 {')
j=s.index('        for k in 0..2 {',i)
s=s[:i]+'''        // Absorption complements coordinates 6 and 7, i.e. digit 4.
        const _: () = assert!(TAU[4]==1);
        for k in 0..2 { for d in 0..5 {
            let a=points[k][9-2*TAU[d]]; let b=points[k][8-2*TAU[d]];
            let ab=a.mul(b);
            factors[k][d]=[K::ONE.sub(a).sub(b).add(ab),a.sub(ab),b.sub(ab),ab];
        }}
        factors[2]=factors[0];
        factors[2][4].reverse();
'''+s[j:]
i=s.index('        for k in 0..5 {',s.index('    fn product_rows('))
j=s.index('        Ok(())',i)
s=s[:i]+'''        let mut shared=E::ONE;
        for k in 0..5 {
            if k==2 && self.factors[0][..4]==self.factors[2][..4] {
                parts[3]=shared.mul(digit_dot(&digits[2],&self.factors[2][4])?);
                continue;
            }
            let scale=Self::scalar_factor(&self.factors[k][0],ap0).mul(Self::scalar_factor(&self.factors[k][1],ap1));
            if k==0 {
                shared=scale.mul(digit_dot(&digits[0],&self.factors[0][2])?)
                            .mul(digit_dot(&digits[1],&self.factors[0][3])?);
                parts[1]=shared.mul(digit_dot(&digits[2],&self.factors[0][4])?);
            } else {
                parts[KINDS[k]]=scale.mul(self.row_product(k,digits)?);
            }
        }
'''+s[j:]
p.write_text(s)
p=f.root/'one_tx.rs'
s=p.read_text()
i=s.index('fn fold_sums(')
j=s.index('    hook.note',i)
head=s[i:j]
s=s[:i]+head+'''    with_coeffs(openings,queries,alpha,g,geometry,hook,&c)
}
#[inline(never)]
'''+head.split(' {\n')[0].replace('fold_sums','with_coeffs').replace('rho: K, ','').replace('hook: Hook)','hook: Hook, c: &Coefficients)')+' {\n'+s[j:]
s=s.replace('let sums = fold_sums(openings, &p.queries, p.rho, &p.alpha, &g, &geometry, hook)?;', '''let c = coefficients(p.rho, &geometry)?;
    if openings.len()!=QUERIES*OPENING { return Err(Error::Parse); }
    let sums = with_coeffs(openings, &p.queries, &p.alpha, &g, &geometry, hook, &c)?;''')
s=s.replace('&proof[format::OFF_CERTIFICATE..], hash, hook)?;', '&proof[format::OFF_CERTIFICATE..], hash, hook, Some(&c.rho))?;')
s=s.replace('certificate, hash, Hook::of(obs))?;', 'certificate, hash, Hook::of(obs), None)?;')
s=s.replace('certificate: &[u8], hash: H, hook: Hook)', 'certificate: &[u8], hash: H, hook: Hook, powers: Option<&[K]>)')
s=s.replace('geometry, &r, &digits)?','geometry, &r, &digits, powers)?')
i=s.index('fn query_weight_mle_pairs(')
j=s.index('// Prover-only',i)
part=s[i:j].replace('digits: &[[E;4];3])','digits: &[[E;4];3], powers: Option<&[K]>)')
part=part.replace('dot.push(product, power)', 'dot.push(product, if let Some(v)=powers { v[i] } else { power })').replace('power = power.mul(p.rho);','if powers.is_none() { power = power.mul(p.rho); }')
p.write_text(s[:i]+part+s[j:])
