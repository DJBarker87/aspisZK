"""Probe a candidate allocation of the active G cells at existing fixture challenges."""
from pathlib import Path
s=Path('theta_check.rs').read_text()
s=s.replace('check_rank(&p,true);','check_rank(&p,true);\n    copy_rank(&p);')
fn=s[s.index("fn check_rank("):]
fn=fn[:fn.index("    let used =")].replace("fn check_rank(p: &Prepared, split: bool)", "fn copy_rank(p: &Prepared)")
fn=fn.replace("    // Fix each coefficient", """    let selected=|j:usize| (64..384).contains(&j) && j%16<14;
    let active=|j:usize| w.raw(0,j)==K::ZERO;
    assert_eq!((0..1024).filter(|&j|active(j)).count(),214);
    for j in 0..1024 {
        assert!(!selected(j) || !active(j));
        m[4][j]=if selected(j) {
            p.semantic_alpha[(j-64)/32].pow((j%16+14*((j/16)%2)) as u64)
        }else{K::ZERO};
    }
    // Fix each coefficient""")
fn=fn.replace("let weights = w.materialize(p.kappa).unwrap();","""let mut weights = w.materialize(p.kappa).unwrap();
    for j in 0..1024 {
        weights[j]=weights[j].add(p.kappa.pow(4).mul_qm31(m[4][j].sub(w.raw(4,j))));
    }""")
fn+="""
    // Individual values before the first fold. From the first fold on
    // the input is proportional to G + gamma D, with gamma fixed.
    let mut joint=Vec::new();
    let mut i=0;
    while i<m.len() {
        if i<7 || (135..339).contains(&i) && (i-135)%12%3==0 {
            let mut g=m[i].clone();g.resize(2048,K::ZERO);
            let mut d=vec![K::ZERO;1024];d.extend(&m[i]);
            joint.push(g);joint.push(d);i+=1;
        }else{
            let mut lo=m[i].clone();
            let mut hi=m[i+1].clone();
            for j in 0..1024 {
                let product=E::new(m[i][j],m[i+1][j]).mul(p.gamma);
                lo.push(product.c0());hi.push(product.c1());
            }
            joint.push(lo);joint.push(hi);i+=2;
        }
    }
    assert_eq!(joint.len(),442);
    let mut rank=0;
    let mut ranks=[0;3];
    for group in 0..3 {
        for j in 0..2048 {
            let class=if j<1024 && active(j) {2} else if selected(j%1024) {1} else {0};
            if class!=group {continue;}
            let Some(i)=(rank..joint.len()).find(|&i|joint[i][j]!=K::ZERO) else {continue};
            joint.swap(i,rank);
            let (top,rest)=joint.split_at_mut(rank+1);
            let pivot=&mut top[rank];
            let inv=pivot[j].try_inv().unwrap();
            for x in pivot.iter_mut(){*x=x.mul(inv);}
            for row in rest {
                let v=row[j];
                if v==K::ZERO {continue;}
                for (x,&y) in row.iter_mut().zip(pivot.iter()) {*x=x.sub(v.mul(y));}
            }
            rank+=1;
        }
        ranks[group]=rank;
    }
    println!("G+D spare, inactive and unrestricted ranks {:?}",ranks);
    assert_eq!(ranks[1]-ranks[0],2);
    assert_eq!(ranks[2],ranks[1]);
}
"""
Path('copy_rank.rs').write_text(s+fn)
