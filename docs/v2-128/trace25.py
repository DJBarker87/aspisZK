"""Extra rank measurement alongside unchanged guards on the mixed 25-query proof."""
from pathlib import Path
p=Path('crates/aspis-r1-cost-probe/src/prover.rs')
s=Path('prover.orig').read_text()
a=s.index('type GuardColumn =')
b=s.index('#[cfg(all(test,feature="full-check"))]',s.index('fn guard_scale_cell',a))
g=s[a:b].replace('112','124').replace('i<88','i<100').replace('[u32;22]','[u32;25]')
g=g.replace('fn trace_guard(', 'pub(super) fn trace_guard(')
g=g.replace('while lane<16 && accepted','while lane<16')
g=g.replace('let rank=guard_lane_rank(&matrix,count,n);','''let rank=guard_lane_rank(&matrix,count,n);
        std::eprintln!("trace25 lane={} count={} rank={} target={}",lane,count,rank,n);''')
g=g.replace('accepted=rank==full;', 'accepted &= rank==full; std::eprintln!("private rank={}",full);')
anchor='trace_guard(&w,&sem.alpha,&guard_q)?;'
assert s.count(anchor)==1
s=s.replace(anchor,anchor+'''
    std::eprintln!("trace25 accepted={}",trace25::trace_guard(&w,&sem.alpha,&queries).is_ok());''')
p.write_text(s+'\nmod trace25 { use super::*;\n'+g+'\n}\n')
