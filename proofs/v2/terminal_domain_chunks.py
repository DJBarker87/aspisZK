"""Encode aligned blocks and recompute only the requested fibres when opening."""
from pathlib import Path
from hashlib import sha256
p=Path('crates/aspis-r1-cost-probe/src/host_commitment.rs')
backup=Path('clean/host_commitment.rs')
if not backup.exists():backup.write_bytes(p.read_bytes())
s=backup.read_text()
assert sha256(s.encode()).hexdigest()=='63d1de8d61455e76c6ba340babfcff9fffe4b48427550acccc363b5cc5274eec'
s=s.replace('let mut word = filled(WORD_LEN, T::ZERO)?;', 'let mut word = filled(4*self.xy.len(), T::ZERO)?;',1)
i=s.index('        encode_lanes(domain, messages, variant,')
j=s.index('        Ok(Self {',i)
s=s[:i]+'''        let mut leaves=filled(FIBRE_COUNT,[0;32])?;
        let tag=match time {CommitmentTime::C1=>merkle::C1_TAG,CommitmentTime::C2=>merkle::C2_TAG};
        const BLOCK:usize=1<<18;
        assert!(FIBRE_COUNT%BLOCK==0);
        for start in (0..FIBRE_COUNT).step_by(BLOCK) {
            let end=start+BLOCK;
            let mut levels=Vec::with_capacity(9);
            for (depth,level) in domain.levels.iter().enumerate(){
                levels.push(level[start>>depth..end>>depth].to_vec());
            }
            let part=EncodingDomain{xy:domain.xy[start..end].to_vec(),levels};
            saved.clear();
            encode_lanes(&part,messages,variant,&lanes,&mut words,&mut saved)?;
            for u in 0..BLOCK {
                let (bytes,at)=leaf_bytes(&words,&lanes,u);
                leaves[start+u]=match &private_salts {
                    Some(salts)=>aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(
                        hash,tag,&bytes[..at],salts.get(start+u)),
                    None=>merkle::leaf_with_digest(hash,tag,&bytes[..at]),
                };
            }
            words.clear();
        }
        for msg in &mut saved { *msg=variant.coefficients(msg); }
''' +s[j:]
i=s.index('        out.values = opening_values(')
j=s.index('        // No per-query',i)
s=s[:i]+'''        let point:Point<M31>=domain::fibre_point(u);
        let mut basis=[M31::ONE;256];
        let mut x=point.x.mul(point.x).double().sub(M31::ONE);
        for bit in 0..8 {
            let n=1usize<<bit;
            for j in 0..n {basis[n+j]=basis[j].mul(x);}
            x=x.mul(x).double().sub(M31::ONE);
        }
        for (i,&lane) in self.lanes.iter().enumerate() {
            let mut channels=[E::ZERO;4];
            for (j,&b) in basis.iter().enumerate(){
                for k in 0..4 {channels[k]=channels[k].add(self.messages[i][4*j+k].mul_m31(b));}
            }
            let values=fold::phi_inverse(E::from_m31(point.x),E::from_m31(point.y),channels);
            for k in 0..4 {out.values[k][lane]=values[k];}
        }
''' +s[j:]
p.write_text(s)
