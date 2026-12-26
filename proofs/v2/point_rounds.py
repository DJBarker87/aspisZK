"""Generate a separate host path for the ten sumcheck rounds, ending before PCS."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
marker='\n// BEGIN POINT EXPERIMENT\n'
def original(file):
    return (src/file).read_text().split(marker)[0]
def append(file,s):
    (src/file).write_text(original(file)+marker+s)
append('r1_wire.rs','''
impl<H:Digest32> SemanticTranscript<H> {
    pub(crate) fn point_sample(&mut self,row:u8,framed:&[u8])->Result<WideExact,Error>{
        if !(15..25).contains(&row) {return Err(Error::InvalidRow);}
        let block=self.sample_block(row,framed)?;
        let [a,b,z,w,c,_,_,_]=crate::sampler::ordinary_sample(&block).to_limbs();
        WideExact::from_limbs([a%(1<<29),(1<<29)+b%(1<<30),z,w,c%(1<<29),0,0,0]).ok_or(Error::Public)
    }
}
''')
s=original('host_sumcheck.rs')
out=s[s.index('    fn set_suffix'):s.index('    // linsum-')]+s[s.index('    fn prove_sumcheck_folded_full'):s.index('    #[cfg(test)]\n    std::thread_local!')]+s[s.index('    fn finish_round'):s.index('#[cfg(test)]\n#[path')]
out=out.replace('QM31','WideExact').replace('WideExact::from_cm31(CM31::from_m31(M31(sample)))','WideExact::from_qm31(QM31::from_cm31(CM31::from_m31(M31(sample))))')
out=out.replace('fn prove_sumcheck_folded_full','pub(crate) fn prove').replace('crate::host_semantic::point_claims(columns, &point)?','points(&point).map(|q| carried_claims(columns,&q))').replace('wire::statement_points(point)','points(point)')
out=out.replace('transcript.semantic(15 + round as u8, &framed)?; crate::prover::check_extra_mask_challenges(round, point)?;', 'transcript.point_sample(15 + round as u8, &framed)?;')
out=out.replace('WideExact::new(evaluate_state_only_polynomial(&lo,x), evaluate_state_only_polynomial(&hi,x))','polynomial.iter().rev().fold(WideExact::ZERO,|a,b|a.mul(x).add(*b))')
append('host_sumcheck.rs','''
pub(crate) mod point {
    use super::*;
    fn points(x:&[WideExact;10])->[[WideExact;10];3] {
        use aspis_statement::pool_v1::point_poseidon::{successor_point,xor12_point};
        [*x,successor_point(x),xor12_point(x)]
    }
    pub fn claims(columns:&[Vec<WideExact>;29],x:&[WideExact;10])->[[WideExact;29];3] {
        points(x).map(|q|carried_claims(columns,&q))
    }
'''+out+'\n}\n')
s=original('host_semantic.rs')
a=s[s.index('    fn build_with_helper_mode'):s.index('        let (alpha, _) = crate::host_sumcheck')]
a=a.replace('build_with_helper_mode','build_point').replace('Result<BuiltSemantics<H>, Error>', 'Result<Vec<u8>, Error>').replace('let challenges = Challenges','let _challenges = Challenges')
b=s[s.index('pub fn build_with_material'):s.index('/// Lean `NoPole')]
b=b.replace('build_with_material','point_with_material').replace('build_with_helper_mode','build_point').replace('Result<BuiltSemantics<H>, Error>', 'Result<Vec<u8>, Error>')
append('host_semantic.rs',b+a+'''
        use crate::host_sumcheck::point;
        use WideExact as E;
        let lifted=columns.each_ref().map(|v|v.iter().copied().map(E::from_qm31).collect());
        let mut proof=Vec::new();
        let mut replay=transcript.clone();
        let mask=|x:&[E;10]| {
            let mut sum=E::ZERO;
            for i in 0..10 {
                let start=if i<8 {64+32*i} else {960+32*(i-8)};
                let mut value=E::ZERO;
                for j in (0..28).rev(){
                    let k=start+j+2*(j/14);
                    value=value.mul(x[i]).add(E::new(dc[k],gc[k]));
                }
                sum=sum.add(value);
            }
            sum
        };
        let (alpha,final_value)=point::prove(&mut transcript,&mut proof,mask_sum,&lifted,
            &mut |claims,x| Ok(mask(x).add(wide[11].mul(public.terminal_point(claims,x,&wide).map_err(|_|Error::Public)?))))?;
        let mut running=mask_sum;
        let mut at=0;
        for i in 0..10 {
            let row=15+i as u8;
            let size=wire::record(row,&[0u8;896])?.len();
            let framed=&proof[at..at+size];
            let p=wire::parse_record(row,framed)?;
            let values=wire::decode_values::<28>(row,p)?;
            assert_eq!(values.iter().fold(values[0],|a,b|a.add(*b)),running);
            let x=replay.point_sample(row,framed)?;
            assert_eq!(alpha[i],x);
            assert_ne!(x.c1(),QM31::ZERO);
            running=values.iter().enumerate().fold(E::ZERO,|a,(j,b)|a.add(b.mul(x.pow(j as u64))));
            at+=size;
        }
        assert_eq!(at,proof.len());
        assert_eq!(running,final_value);
        assert_eq!(replay.state(),transcript.state());
        let claims=point::claims(&lifted,&alpha);
        let v=public.terminal_point(&claims,&alpha,&wide).map_err(|_|Error::Public)?;
        assert_eq!(running,mask(&alpha).add(wide[11].mul(v)));
        bytes.extend_from_slice(&proof);
        Ok(bytes)
    }
''')
s=original('prover.rs')
a=s[s.index('pub fn prove_masked_fixture('):s.index('    #[cfg(all(feature="r1p-check", not(feature="full-check")))]',s.index('pub fn prove_masked_fixture('))]
a=a.replace('prove_masked_fixture','prove_point_fixture').replace('(Vec<u8>,MaskedFixtureAudit)','Vec<u8>')
b=s[s.index('    let (reserved,material)=',s.index('fn prove_masked_with_attempt<')):s.index('    // pv-r3a: `is_some_zero')]
b=b.replace('context,nonce_store)','context,&mut nonce_store)').replace('build_with_material','point_with_material')
append('prover.rs',a+'    let hash=LegacyHashFn(hash);\n'+b+'    Ok(sem)\n}\n')
(src.parent/'examples/point_rounds.rs').write_text('''
use aspis_prover::{r0_fixture,HOST_HASH};
use aspis_r1_cost_probe::{prover,transport::Variant};
fn main(){
    assert!(!cfg!(debug_assertions));
    for withdrawal in [true,false] {
        let f=r0_fixture::prepare_with_fee(withdrawal,37);
        let bytes=prover::prove_point_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[1;32]).unwrap();
        println!("withdrawal={withdrawal} through row 24 bytes={} digest={:02x?}",bytes.len(),HOST_HASH(&[&bytes]));
    }
}
''')
