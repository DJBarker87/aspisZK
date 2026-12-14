"""Retain the trace and aggregate tests. Recompute the two layout-dependent ranks."""
from pathlib import Path
src=Path('crates/aspis-r1-cost-probe/src')
p=src/'prover_guard4.rs'
s=p.read_text()
i=s.index(' let mut matrix=',s.index('fn padding_rank('))
j=s.index('fn fold_basis(',i)
s=s[:i]+""" let mut matrix=[[K::ZERO;94];94];
 let mut rank=0;
 for row in 1..1024 {
    if !inactive(active,row) {continue;}
    let mut v=own_k(raw,active,row);
    for p in 0..94 {
        let x=v[p];
        if x==K::ZERO {continue;}
        if matrix[p][p]!=K::ZERO {
            padding_reduce(&mut v,&matrix[p],x,p);
        }else{
            padding_scale(&mut v,x.inv(),p);
            matrix[p]=v;
            rank+=1;
            if rank==94 {return true;}
            break;
        }
    }
 }
 false
}
"""+s[j:]
old='padding_rank(&raw,&active) && aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries) && semantic_rank(&raw,alpha,&active,gamma)'
assert old in s
s=s.replace(old,"""let g=gamma.pow(27);
 let d=gamma.pow(28);
 let det=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0()));
 det!=K::ZERO && padding_rank(&raw,&active)
    && aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries)
    && super::split_rank(w,public_weights,[alpha0,alpha1],&queries[..17])""",1)
p.write_text(s)
p=src/'prover.rs'
s=p.read_text()
r=Path('mask_rank.rs').read_text()
r=r[r.index('fn add_pair'):r.index('    println!(')]
i=r.index('fn check_rank(')
j=r.index('    let a = powers',i)
r=r[:i]+"""fn split_rank(w:&Weights, weights:&[E], alpha:[E;2], queries:&[u32])->bool {
    use crate::{weights::powers,fast_domain::line_node};
    let split=true;
"""+r[j:]
r=r.replace("p.alpha[","alpha[").replace("for u in p.queries","for &u in queries")
r=r.replace('    let weights = w.materialize(p.kappa).unwrap();','')
r=r.replace('let inv = pivot[j].try_inv().unwrap();','let Some(inv)=pivot[j].try_inv() else {return false};')
r=r.replace('let base = basis(line_node(FibreIndex::new(u as usize).unwrap()));','let Ok(index)=FibreIndex::new(u as usize) else {return false}; let base = basis(line_node(index));')
r+="""
    rank == spare + 1 && rank == 293
}
"""
p.write_text(s+'\n'+r)
