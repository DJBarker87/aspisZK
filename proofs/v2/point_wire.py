"""Add the row-25 message and independent host reader to the point experiment."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
examples=src.parent/'examples'
p=src/'r1_wire.rs'
s=p.read_text()
start=s.index('    pub fn new(hash: H, public_bytes:')
end=s.index('    pub fn state(',start)
init=s[start:end].replace('pub fn new(', 'pub(crate) fn new_point(').replace('v2-copy-tail','v2-point-five')
p.write_text(s+'\nimpl<H:Digest32> SemanticTranscript<H> {\n'+init+'}\n')
p=src/'host_semantic.rs'
base,point=p.read_text().split('// BEGIN POINT EXPERIMENT')
point=point.replace('SemanticTranscript::new(', 'SemanticTranscript::new_point(')
point=point.replace('        Ok(bytes)', '''        let extras:[E;29]=core::array::from_fn(|l|{
            let coefficients=variant.coefficients(columns[l].as_slice().try_into().unwrap());
            let mut sum=E::ZERO;
            for i in 0..10 {
                let start=if i<8 {64+32*i} else {960+32*(i-8)};
                for j in 0..28 {
                    let k=start+j+2*(j/14);
                    sum=sum.add(alpha[i].pow(j as u64).mul_qm31(coefficients[k]));
                }
            }
            sum
        });
        assert_eq!(mask(&alpha),extras[28].add(E::V.mul(extras[27])));
        let payload=wire::encode_values(claims.into_iter().flatten().chain(extras));
        bytes.push(4);
        bytes.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&payload);
        Ok(bytes)''')
p.write_text(base+'// BEGIN POINT EXPERIMENT'+point)
p=src/'lib.rs'
if 'pub mod point_verify;' not in p.read_text():
    with p.open('a') as f: f.write('\n#[cfg(feature="prover")] pub mod point_verify;\n')
s=(examples/'copy_sparse.rs').read_text()
(src/'point_verify.rs').write_text(Path('point_verify.rs').read_text()+s[s.index('fn horner_k('):])
p=examples/'point_rounds.rs'
s=p.read_text().replace('through row 24','through row 25').replace('        println!', '''        let read=|b:&[u8]|aspis_r1_cost_probe::point_verify::read(f.public(),b,aspis_core::digest::LegacyHashFn(HOST_HASH));
        let (alpha,_)=read(&bytes).unwrap();
        assert!(alpha.iter().all(|x|!x.c1().is_zero()));
        let mut offset=32;
        for row in 0..25 {
            let n=aspis_r1_cost_probe::r1_wire::row_shape(row).unwrap().1;
            if row>=15 {
                for limb in [0,16] {
                    let mut other=bytes.clone();
                    other[offset+5+limb]^=1;
                    assert!(read(&other).is_err());
                }
            }
            offset+=5+n;
        }
        for index in [0,26,27,114,115] {
            let mut other=bytes.clone();
            other[offset+5+32*index+16]^=1;
            assert!(read(&other).is_err());
        }
        assert!(read(&bytes[..bytes.len()-1]).is_err());
        let mut extra=bytes.clone();
        extra.push(0);
        assert!(read(&extra).is_err());
        println!("Accepted wide terminal and rejected 27 changes");
        println!''').replace('!x.c1().is_zero()', 'x.c1()!=aspis_core::field::QM31::ZERO')
p.write_text(s)
