from pathlib import Path
import os,re,sys
q=int(sys.argv[1])
assert 22<=q<=32 and (q%2==0 or q==25)
base=Path(os.environ.get('PROBE_SOURCE',Path.home()/'project-offloads/review-cu-43efee8'))
def cap(n,d):return sum(min(2**k,n) for k in range(d))+1-n+19-d
a,b=cap(q,19),cap(q,17)
l,r=cap(q//2,19),cap(q//2,17)
h,t=cap(q-q//2,19),cap(q-q//2,17)
slots=[l,l,r,h,h,t]
fixed=10055+832*q
for name in ['compact','candidate','one_tx','verifier','multiproof','prover','transcript']:
 p=Path('crates/aspis-core/src/r0_transcript.rs' if name=='r0_transcript' else f'crates/aspis-r1-cost-probe/src/{name}.rs')
 s=(base/p).read_text()
 if name=='compact':
  s=s.replace('SPLIT: usize = 10;',f'SPLIT: usize = {q//2};').replace('QUERIES: usize = 22;',f'QUERIES: usize = {q};').replace('2 * (146 + 172) + (128 + 150)',str(sum(slots))).replace('[146, 146, 128, 172, 172, 150]',str(slots)).replace('28_359',str(fixed)).replace('57_607',str(fixed+32*sum(slots)))
 elif name=='prover':
  s=s.replace('trace_guard(&w,&sem.alpha,&queries)?;', 'let guard_q:[u32;22]=queries[..22].try_into().unwrap();trace_guard(&w,&sem.alpha,&guard_q)?;').replace('alpha0,alpha1,&queries){return Err','alpha0,alpha1,&guard_q){return Err')
  s=''.join(re.sub(r'\b22\b',str(q),line) if 500<i<700 else line for i,line in enumerate(s.splitlines(True),1))
 elif name=='multiproof':s=s.replace('MAX_MERGED: usize = 22;',f'MAX_MERGED: usize = {q};')
 elif name=='r0_transcript':s=s.replace('QUERY_COUNT: usize = 22;',f'QUERY_COUNT: usize = {q};')
 else:
  s=re.sub(r'\b22\b',str(q),s)
  if name=='one_tx':s=s.replace('[296, 296, 254]',str([a,a,b])).replace('55_815',str(fixed+384+32*(2*a+b)))
 p.write_text(s)
core=Path('crates/aspis-core/src/r0_transcript.rs')
s=(base/core).read_text()
def fn(name):
 i=s.index(name)
 return s[i:s.index('\n}',i)+2]+'\n'
p=Path('crates/aspis-r1-cost-probe/src/transcript.rs')
p.write_text(p.read_text().replace('aspis_core::r0_transcript::queries_from_pairs','cu_scan::queries_from_pairs')+'''
mod cu_scan {
 type Rank=[u32;8];
 pub enum QuerySampleError { DrawLimitExhausted{accepted:usize,max_draws:usize} }
'''+s[s.index('pub const QUERY_COUNT'):s.index('/// Provisional row')].replace('= 22;',f'= {q};')+fn('fn block_rank(')+fn('fn query_words(')+'#[derive(Default)]\n'+fn('struct QueryScan {')+fn('impl QueryScan {')+fn('pub fn queries_from_pairs(')+'}\n')
p=Path('crates/aspis-r1-cost-probe/src/verifier.rs')
s=p.read_text().replace('57_607&&SPLIT==10',f'{fixed+32*sum(slots)}&&SPLIT=={q//2}')
i=s.index('    ];\n    validate_checkpoint_queries(&queries)?;')
p.write_text(s[:i]+('        u32::from_le_bytes(r.raw()),\n'*(q-22))+s[i:])
p=Path('programs/r1-cost-probe/src/lib.rs')
p.write_text((base/p).read_text().replace('57_607&&verifier::SPLIT==10',f'{fixed+32*sum(slots)}&&verifier::SPLIT=={q//2}'))
root=Path("crates/aspis-r1-cost-probe/src")
def write(p,t):
 if p.read_text()!=t:p.write_text(t)
for file, edits in [('mod.rs',[('WORD_LEN: usize = 1 << 20','WORD_LEN: usize = 1 << 21'),('FIBRE_COUNT: usize = 1 << 18','FIBRE_COUNT: usize = 1 << 19')]),('domain.rs',[('>> 14u32','>> 13u32'),('1024 + 4096 * rev18','512 + 2048 * rev18')])]:
 p=Path('crates/aspis-core/src/r0')/file
 s=(base/p).read_text()
 for a,b in edits:
  assert a in s
  s=s.replace(a,b)
 write(p,s)
p=root/'fast_domain.rs'
s=(base/p).read_text()
P=2**31-1
def mul(x,y):
 a,b=x;c,d=y
 return ((a*c-b*d)%P,(a*d+b*c)%P)
def power(i):
 x=(1,0);y=(2,1268011823)
 while i:
  if i&1:x=mul(x,y)
  y=mul(y,y);i>>=1
 return x
def rev(i,w):return int(format(i,'0%db'%w)[::-1],2)
a=[power(512+2048*(rev(i,9)<<10)) for i in range(512)]
b=[power(2048*rev(i,10)) for i in range(1024)]
assert power(2**30)==(P-1,0)
assert all(mul(a[i%512],b[i>>9])==power(512+2048*rev(i,19)) for i in [0,1,2,3,511,512,524287,262144])
write(p,s[:s.index('const TABLE_A')]+f'const TABLE_A: [(u32,u32);512]={a};\nconst TABLE_B: [(u32,u32);1024]={b};\n'+s[s.index('#[inline]\nfn table_value'):])
p=root/'multiproof.rs'
s=p.read_text().replace('LEAF_BITS: u32 = 18','LEAF_BITS: u32 = 19')
old='Counted::Done { root_ok: n == 1 && idx[0] == 0 && val[0] == *root, used: at }'
i=s.index(old,s.index('pub fn verify_counting_merged'))
s=s[:i]+'''match merged_level(hash, idx, val, &mut other, n, slot, at) {
        None => Counted::Short,
        Some((nr, used)) => Counted::Done { root_ok: nr==1 && idx[0]==0 && other[0]==*root, used }
    }'''+s[i+len(old):]
p.write_text(s)
p=root/'transcript.rs'
p.write_text(p.read_text().replace('QUERY_BOUND: u32 = 1 << 18','QUERY_BOUND: u32 = 1 << 19'))
p=root/'prover.rs'
p.write_text(p.read_text().replace('1usize<<18u32','1usize<<19u32').replace('1usize<<16u32','1usize<<17u32'))
p=root/'verifier.rs'
p.write_text(p.read_text().replace('q>=1<<18','q>=1<<19'))
