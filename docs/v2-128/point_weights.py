from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
p=src/'weights.rs'
s=p.read_text().split('// BEGIN POINT WEIGHTS')[0]
mask=s[s.index('fn mask_weight('):].split('\n}')[0]+'\n}\n'
mask=mask.replace('mask_weight(', 'point_mask_weight(').replace('point:&[K;10]','point:&[E;10]').replace('.mul_qm31(','.mul(')
p.write_text(s+'// BEGIN POINT WEIGHTS\n'+Path('point_weights.rs').read_text()+mask)
examples=src.parent/'examples'
s=(examples/'point_check.rs').read_text()
s=s.replace('        let actual=', '''        use aspis_r1_cost_probe::weights::{PointWeights,PERM,QUARTER};
        let weights=PointWeights::new(x,&sem.z).unwrap();
        let f=[wide[0],wide[1]];
        let kappa=wide[2];
        let raw=weights.materialize(kappa);
        let r=core::array::from_fn(|i|wide[3+i]);
        let mut direct=E::ZERO;
        for j in 0..1024 {
            let mut term=raw[j].mul_m31(QUARTER.mul(QUARTER))
                .mul(f[0].pow(PERM[j&3] as u64)).mul(f[1].pow(PERM[(j>>2)&3] as u64));
            for i in 0..6 {
                term=term.mul(if j&(16<<i)==0 {E::ONE.sub(r[i])} else {r[i]});
            }
            direct=direct.add(term);
        }
        assert_eq!(direct,weights.mle_at(f,kappa,r).unwrap());
        let actual=''')
(examples/'point_weights.rs').write_text(s.replace('Terminal matched','Folded weights matched dense evaluation. Terminal matched'))
