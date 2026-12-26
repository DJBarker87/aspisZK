"""Measure candidate 25-position guard subtests; original guards still decide."""
exec(open('trace25.py').read())
import re
p=Path('crates/aspis-r1-cost-probe/src/prover.rs')
s=p.read_text()
g=p.with_name('prover_guard4.rs').read_text()
g=g[:g.index('#[cfg(test)]\nfn padding_rank_pin')]
i=g.index('const SHIFTS')
head=g[:i]
g=g[i:]
head=head.replace('OWN:[u32;112]', 'OWN:[u32;124]').replace('212,213,\n];','212,213,377,378,379,380,381,382,383,429,433,434,435,436,\n];',1)
head=head.replace('PADDING:[u32;94]','PADDING:[u32;106]').replace('216,217,\n];','216,217,218,221,222,223,225,226,227,228,229,230,231,232,\n];')
for a,b in [(112,124),(94,106),(22,25),(88,100)]:
    g=re.sub(r'\b'+str(a)+r'\b',str(b),g)
g=g.replace('if block==9{76}else{124}', 'if block==8{92}else{124}').replace('while block<10','while block<9')
g=g.replace('padding_rank(&raw,&active) && aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries) && semantic_rank(&raw,alpha,&active,gamma)', '''{
 let pad=padding_rank(&raw,&active);
 let agg=aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries);
 let sem=semantic_rank(&raw,alpha,&active,gamma);
 std::eprintln!("extended padding={} aggregate={} semantic={}",pad,agg,sem);
 pad && agg && sem
}''')
g=g.replace('ok && next==1080','{std::eprintln!("extended sem_pivots={}",next);ok} && next==1080')
g=g.replace('{std::eprintln!("extended sem_pivots={}",next);ok} &&', 'std::eprintln!("extended sem_pivots={}",next);ok &&')
anchor='    if !guard4::check(&w,&sem.alpha,&weights,gamma,alpha0,alpha1,&guard_q)'
assert s.count(anchor)==1
s=s.replace(anchor,'''    let _candidate=trace25::check(&w,&sem.alpha,&weights,gamma,alpha0,alpha1,&queries);
'''+anchor)
p.write_text(s.rstrip()[:-1]+head+g+'\n}\n')
