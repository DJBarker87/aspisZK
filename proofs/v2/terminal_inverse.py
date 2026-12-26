"""Append five checked M31 reciprocals per query to the eight-coordinate proof."""
import terminal_share as base
p=base.p
s=p.read_text()
s=s.replace('OFF_CERTIFICATE + super::CERTIFICATE_BYTES;', 'OFF_CERTIFICATE + super::CERTIFICATE_BYTES + 20 * super::QUERIES;').replace('PROOF_BYTES == 84423','PROOF_BYTES == 84923')
i=s.index('fn verify_hooked<')
j=s.index('    let openings',i)
s=s[:i]+s[i:j].replace('QueryGeometry::for_range(&p.queries, 0, QUERIES)?','checked_geometry(&p.queries, &proof[format::OFF_CERTIFICATE+CERTIFICATE_BYTES..])?')+s[j:]
s=s.replace('&proof[format::OFF_CERTIFICATE..], hash, hook, Some','&proof[format::OFF_CERTIFICATE..format::OFF_CERTIFICATE+CERTIFICATE_BYTES], hash, hook, Some')
s=s.replace('    out.extend_from_slice(certificate);','''    out.extend_from_slice(certificate);
    let geo=QueryGeometry::for_range(queries,0,QUERIES)?;
    for row in geo.inverses { for x in row { out.extend_from_slice(&x.0.to_le_bytes()); } }''',1)
v=(p.parent/'verifier.rs').read_text()
a=v.index('            let u=query as usize;',v.index('impl QueryGeometry {'))
b=v.index('            let values=',a)
check='''#[inline(never)]
fn checked_geometry(queries:&[u32;QUERIES], hints:&[u8])->Result<QueryGeometry,Error> {
    use aspis_core::r0::domain;
    if hints.len()!=20*QUERIES {return Err(Error::Parse);}
    let mut inverses=Vec::with_capacity(QUERIES);
    let mut line_z=Vec::with_capacity(QUERIES);
    for (&query,row) in queries.iter().zip(hints.chunks_exact(20)) {
'''+v[a:b].replace('let line_z=', 'let z=')+'''
        let check=|d:M31,bytes:&[u8]|->Result<M31,Error>{
            let x=M31(u32::from_le_bytes(bytes.try_into().map_err(|_|Error::Parse)?));
            if x.0>=2147483647 || x.mul(d)!=M31::ONE {return Err(Error::Query);}
            Ok(x)
        };
        inverses.push([check(circle_x,&row[..4])?,check(circle_y,&row[4..8])?,
            check(line_x,&row[8..12])?,check(line_y,&row[12..16])?,check(z,&row[16..])?]);
        line_z.push(z);
    }
    Ok(QueryGeometry{start:0,inverses,line_z})
}
'''
assert s.count('checked_geometry(')==1 and 'for row in geo.inverses' in s
p.write_text(s+'\n'+check)
