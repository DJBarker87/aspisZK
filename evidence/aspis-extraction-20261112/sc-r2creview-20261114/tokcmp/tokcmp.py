#!/usr/bin/env python3
"""Token comparison (whitespace and comments stripped) of X8's kept frozen bodies against the pre-round text at 8ba85f1946b.
usage: tokcmp.py  (run from any dir; uses git -C /Users/dominic/ZK)"""
import re, subprocess, sys
G=['git','-C','/Users/dominic/ZK']
def sh(*a): return subprocess.run(G+list(a),capture_output=True,text=True,check=True).stdout
def strip(s):
    s=re.sub(r'/\*.*?\*/','',s,flags=re.S); s=re.sub(r'//[^\n]*','',s)
    return re.findall(r'[A-Za-z_][A-Za-z_0-9]*|\d[\w.]*|==|!=|<=|>=|&&|\|\||->|=>|::|<<|>>|\S',s)
def extract(src,startpat):
    m=re.search(startpat,src,flags=re.M)
    if not m: return None
    i=src.index('{',src.index(')',m.start())) if False else None
    # find body: first '{' after the signature's closing ')' and return type; scan balanced braces from the first '{' that follows '->' or ')'
    j=src.index('{',m.end()-1)
    # signature may contain braces? no
    d=0;k=j
    while True:
        if src[k]=='{':d+=1
        elif src[k]=='}':
            d-=1
            if d==0:break
        k+=1
    return src[m.start():k+1]
def norm(toks,old,new):
    return [new if t==old else t for t in toks]
X8='f8c521f75ed'; P='evidence/aspis-extraction-20261112/tests/differential/'
def patch_src(name):
    t=sh('show',f'{X8}:{P}{name}')
    return '\n'.join(l[1:] for l in t.splitlines() if l.startswith('+') and not l.startswith('+++'))
cases=[
 ('decode_lane_state','crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs','aspis-statement__pool_v1_pair_forest_accounts.patch',
   r'^pub fn decode_pool_v1_pair_forest_lane_state_v1\b', r'^\s*fn frozen_decode_pool_v1_pair_forest_lane_state_v1\b','frozen_decode_pool_v1_pair_forest_lane_state_v1','decode_pool_v1_pair_forest_lane_state_v1'),
 ('encode_checkpoint','crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs','aspis-statement__pool_v1_pair_forest_accounts.patch',
   r'^pub fn encode_pool_v1_pair_forest_checkpoint_v1\b', r'^\s*fn frozen_encode_pool_v1_pair_forest_checkpoint_v1\b','frozen_encode_pool_v1_pair_forest_checkpoint_v1','encode_pool_v1_pair_forest_checkpoint_v1'),
 ('plan_checkpoint','crates/aspis-statement/src/pool_v1/pair_forest_accounts.rs','aspis-statement__pool_v1_pair_forest_accounts.patch',
   r'^pub fn plan_pool_v1_pair_forest_checkpoint_v1\b', r'^\s*fn frozen_plan_pool_v1_pair_forest_checkpoint_v1\b','frozen_plan_pool_v1_pair_forest_checkpoint_v1','plan_pool_v1_pair_forest_checkpoint_v1'),
 ('leaf_witness_validate','crates/aspis-statement/src/pool_v1/pair_tree_profile.rs','aspis-statement__pool_v1_pair_tree_profile.patch',
   r'^\s*pub fn validate\(&self\)', r'^\s*fn frozen_validate\b','frozen_validate','validate'),
]
for name,path,patch,pre_pat,x8_pat,x8_name,pre_name in cases:
    for rev in ['8ba85f1946b','3d700effcabe']:
        try: pre=extract(sh('show',f'{rev}:{path}'),pre_pat)
        except Exception as e: pre=None
        x8=extract(patch_src(patch),x8_pat)
        if pre is None or x8 is None: print(name,rev,'EXTRACT FAIL',pre is None,x8 is None); continue
        a=strip(pre); b=strip(x8)
        a=norm(a,pre_name,'FN'); b=norm(b,x8_name,'FN')
        # drop leading qualifiers: pub, #[inline..]
        def clean(t):
            t=[x for x in t if x not in ('pub',)]
            return t
        a=clean(a); b=clean(b)
        # receiver adaptation for validate
        if name=='leaf_witness_validate':
            b=['self' if x=='this' else x for x in b]
            a=[x for x in a]
        # compare from first '{' to end (body), and separately signature
        ia=a.index('{'); ib=b.index('{')
        same = a[ia:]==b[ib:]
        print(f'{name:24s} vs {rev}: body tokens {"IDENTICAL" if same else "DIFFER"} (pre {len(a)-ia}, x8 {len(b)-ib}); signature pre={" ".join(a[:ia])[:150]} | x8={" ".join(b[:ib])[:150]}')
        if not same:
            for n,(p,q) in enumerate(zip(a[ia:],b[ib:])):
                if p!=q: print('   first diff at token',n,repr(p),repr(q),' context:',a[ia+n-4:ia+n+4],b[ib+n-4:ib+n+4]); break
