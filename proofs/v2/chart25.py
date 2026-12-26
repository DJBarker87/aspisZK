"""A fixed trial chart for the mixed domain, selected on seed 1."""
exec(open('guard25.py').read())
import ast
rows=[ast.literal_eval(line.split('end=')[1]) for line in Path('chart.txt').read_text().splitlines()]
assert len(rows)==10 and all(len(set(r))==12 for r in rows)
s=p.read_text()
i=s.index('mod trace25 {')
head,s=s[:i],s[i:]
s=s.replace('218,221,222,223,225,226,227,228,229,230,231,232,',','.join(map(str,rows[0]))+',')
s=s.replace('fn local_chart(',f'const EXTRA:[[u32;12];9]={rows[1:]};\nfn local_chart(')
s=s.replace('lane,OWN[j] as usize,a,b,deps','lane,if j<112 {OWN[j] as usize} else {EXTRA[lane-16][j-112] as usize},a,b,deps')
assert 'EXTRA[lane-16]' in s
head=head.replace('let _candidate=trace25::check','let candidate=trace25::check').replace('    if !guard4::check','    if !candidate {return Err(Error::Rejected);}\n    if !guard4::check',1)
head=head.replace('std::eprintln!("trace25 accepted={}",trace25::trace_guard(&w,&sem.alpha,&queries).is_ok());','trace25::trace_guard(&w,&sem.alpha,&queries)?;')
assert 'if !candidate' in head
p.write_text(head+s)
