"""Apply to a fresh prepare_point tree, exclusively for deterministic research fixtures."""
from pathlib import Path
src=Path("crates/aspis-r1-cost-probe/src")
def change(name,*edits):
    p=src/(name+'.rs')
    s=p.read_text()
    for a,b in edits:
        assert a in s,(name,a)
        s=s.replace(a,b)
    p.write_text(s)
change('compact',('R1P3CB18','V2P5CB17'),('(87 + 29) + 29','29'),('145 && COMPACT_SEMANTIC == 11511','29 && COMPACT_SEMANTIC == 13367'),('28695 && MAX_PROOF == 100183','30551 && MAX_PROOF == 102039'),('row >= 25','row >= 26'))
change('r1_wire',('if row>=25 {c|d}', 'if row>=26 {c|d}'))
change('point_verify',('pub fn read<','pub fn read_state<'),('Result<([E;10],[E;116]),Error>', 'Result<([E;10],[E;116],[u8;32]),Error>'),('Ok((alpha,values))','Ok((alpha,values,state))'))
p=src/'point_verify.rs'
with p.open('a') as f:f.write('''
pub fn read<H:Digest32>(public:Public<'_>,bytes:&[u8],hash:H)->Result<([E;10],[E;116]),Error>{
    let (alpha,values,_)=read_state(public,bytes,hash)?;
    Ok((alpha,values))
}
''')
p=src/'host_semantic.rs'
s=p.read_text()
start=s.index('// BEGIN POINT EXPERIMENT')
a=s[start:].replace('Result<Vec<u8>, Error>', 'Result<PointSemantics<H>, Error>')
a=a[:a.index('        bytes.push(4);')]+'''
        let record=wire::record(25,&payload)?;
        let z0=transcript.challenge_reference_circle_point(25,&record)?;
        bytes.extend_from_slice(&record);
        let endpoint=endpoint_values(&columns,variant,Point{x:z0.x,y:z0.y});
        let framed=wire::record(26,&wire::encode_value_slice(&endpoint))?;
        let z1=transcript.challenge_reference_circle_point(26,&framed)?;
        if z0==z1 {return Err(Error::EqualCirclePoints);}
        bytes.extend_from_slice(&framed);
        Ok(PointSemantics{bytes,z:[z0,z1],transcript,alpha})
    }
pub(crate) struct PointSemantics<H:Digest32>{
    pub bytes:Vec<u8>,
    pub z:[aspis_core::circle::SecureCirclePoint;2],
    pub transcript:SemanticTranscript<H>,
    pub alpha:[WideExact;10],
}
'''
p.write_text(s[:start]+a)
p=src/'prover.rs'
s=p.read_text()
body=s[s.index('    let coefficients:Vec<Message<E>>=opening_coefficients'):s.index(' let mut guard_q=[0u32;22];')]
body=body.replace('Weights::new(variant,&sem.alpha,&sem.z)?','crate::weights::PointWeights::new(sem.alpha,&sem.z)?').replace('opening_inactive(&q,&w)','(0..1024).fold(E::ZERO,|a,j|a.add(q[j].mul(w.raw(0,j))))').replace('w.materialize(kappa)?','w.materialize(kappa)').replace('    let (reserved,context)=salts;','    let reserved=&reserved;')
body+='\n'+s[s.index('    publish_compact(&LogicalProof{'):s.index('/// pv-rw-e (lead request R6): the logical messages')]
# Keep the original four-coordinate prover and its privacy checks intact.
# The new fixture-only path stops short of a privacy result.
s=s[:s.rindex('    Ok(sem)')]+'''    if variant!=Variant::S2 {return Err(Error::Semantic);}
    use crate::multiproof;
'''+body
p.write_text(s.rstrip()+'\n')
p=src/'weights.rs'
with p.open('a') as f:f.write('''
impl PointWeights {
    pub fn dual_raw(&self,kind:usize,j:usize,alpha:&[E])->E {
        let a=powers::<4>(alpha[0]);
        let b=powers::<4>(alpha[1]);
        (0..16).fold(E::ZERO,|sum,s|sum.add(
            a[PERM[s%4]].mul(b[PERM[s/4]]).mul(self.raw(kind,16*j+s))
        )).mul_m31(QUARTER.mul(QUARTER))
    }
}
''')
change('verifier',('PROOF_BYTES==100183','PROOF_BYTES==102039'),('pub semantic_alpha:[K;10]', 'pub point_alpha:Option<Box<[E;10]>>,pub semantic_alpha:[K;10]'),('queries,semantic_alpha:sem.alpha','queries,point_alpha:None,semantic_alpha:sem.alpha'),('queries,semantic_alpha,z,claim','queries,point_alpha:None,semantic_alpha,z,claim'))
p=src/'verifier.rs'
s=p.read_text()
i=s.index('        let gamma=t.scalar(27,')
j=s.index('        let claim=prepared_claim(',i)
with p.open('a') as f:f.write('''
impl Prepared {
    #[inline(never)]
    pub fn from_point<H:Digest32>(public:Public<'_>,v:&View<'_>,hash:H,g:&mut [E;29])->Result<Box<Self>,Error>{
        use crate::r1_wire as wire;
        use crate::sampler::{circle_sample,CircleRow};
        let semantic=v.semantic;
        if semantic.len()!=SEMANTIC_BYTES {return Err(Error::Parse);}
        let end=SEMANTIC_BYTES-5-29*32;
        let (point,values,mut state)=crate::point_verify::read_state(public,&semantic[..end],hash).map_err(|_|Error::Semantic)?;
        let end25=5+116*32;
        let r25=&semantic[end-end25..end];
        let r26=&semantic[end..];
        let endpoint=wire::parse_record(26,r26).map_err(|_|Error::Semantic)?;
        let mut sample=|row:u8,framed:&[u8],kind:CircleRow| {
            let absorbed=hash.digest(&[&state,&[0,0xa0+row],framed]);
            state=hash.digest(&[&absorbed,&[2]]);
            circle_sample(&hash.digest(&[&absorbed,&[1]]),kind)
        };
        let z=[sample(25,r25,CircleRow::First),sample(26,r26,CircleRow::Second)];
        if z[0]==z[1] {return Err(Error::Semantic);}
        let roots=[semantic[..32].try_into().unwrap(),semantic[47..79].try_into().unwrap()];
        let mut t=Transcript::new(hash,state,v.variant);
'''+s[i:j]+'''
        let mut parts=[E::ZERO;7];
        parts[0]=v.inactive;
        for row in 0..4 {
            for j in 0..29 {parts[1+row]=parts[1+row].add(g[j].mul(values[29*row+j]));}
        }
        for (i,bytes) in [endpoint,v.y1].into_iter().enumerate() {
            for j in 0..29 {parts[5+i]=parts[5+i].add(g[j].mul_qm31(field(bytes,j).c0()));}
        }
        let claim=horner_claim(kappa,parts);
        Ok(Box::new(Self{variant:v.variant,roots,gamma,kappa,alpha,rho,queries,point_alpha:Some(Box::new(point)),semantic_alpha:point.map(|x|x.c0()),z,claim,state:t.state}))
    }
}
''')
p=src/'one_tx.rs'
s=p.read_text().replace('PROOF_BYTES == 100907','PROOF_BYTES == 102763').replace(r'b"ASPIS\x00\x00\x02"', 'b"ASPIS5P1"')
i=s.index('    #[cfg(feature = "phase-observer")]',s.index('fn prepare_packed<'))
j=s.index('\n}',i)
s=s[:i]+'''    let prepared=Prepared::from_point(public,&v,hash,g)?;
    hook.note(Phase::Semantic);
    Ok(prepared)'''+s[j:]
s=s.replace('let dual_weights = Weights::new(p.variant, &p.semantic_alpha, &p.z)?;', 'let dual_weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;')
i=s.index('    let weights = Weights::new(',s.index('fn final_sumcheck_checks'))
j=s.index('    hook.note',i)
s=s[:i]+'''    let weights=crate::weights::PointWeights::new(**p.point_alpha.as_ref().ok_or(Error::Parse)?,&p.z)?;
    let w_at=weights.mle_at(p.alpha,p.kappa,r)?;
'''+s[j:]
p.write_text(s)
