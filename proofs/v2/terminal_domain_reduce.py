"""Reduce the tensor accumulators after collecting equal basis products."""
import terminal_domain_lanes as lanes
p=lanes.p
s=p.read_text()
i=s.index('    let mut high=[E::ZERO;4];',s.index('fn joint_base('))
j=s.index('    for (j,offset)',i)
s=s[:i]+'''    let mut base=[[0u64;8];4];
    for j in 0..26 {
        let x=g[j].to_limbs();
        for k in 0..4 {
            let a=20*j+5*k;
            first[k].push_lean(g[j],k_of([acc[a],acc[a+1],acc[a+2],acc[a+3]]));
            let y=M31::reduce_u64(acc[a+4]).0 as u64;
            for t in 0..8 {base[k][t]+=x[t] as u64*y;}
        }
        if j%3==2 {for row in &mut base {for v in row {*v=(*v&P64)+(*v>>31);}}}
    }
    let mut high=[E::ZERO;4];
    for k in 0..4 {
        high[k]=E::from_limbs(base[k].map(|x|M31::reduce_u64(x).0)).ok_or(Error::Parse)?;
    }
'''+s[j:]
i=s.index('            let mut low=K::ZERO;',s.index('fn joint_base('))
j=s.index('            first[k].push_lean',i)
s=s[:i]+'''            // Fold each entry below 2^34 before forming signed combinations.
            let x=|i:usize,j:usize|{let v=acc[a+20*i+j];(v&P64)+(v>>31)};
            let u=x(2,2)+9*P64-x(3,3);
            let v=x(2,3)+x(3,2);
            let low=k_of([
                x(0,0)+30*P64-x(1,1)+2*u-v,
                x(0,1)+x(1,0)+u+2*v,
                x(0,2)+x(2,0)+20*P64-x(1,3)-x(3,1),
                x(0,3)+x(1,2)+x(2,1)+x(3,0),
            ]);
'''+s[j:]
p.write_text(s)
import terminal_domain_oct
alt=p.read_text()
i=alt.index('fn oct_parents<')
j=alt.index('fn checked_geometry(',i)
p.write_text(s[:s.index('fn oct_parents<')]+alt[i:j]+s[s.index('fn checked_geometry('):])
