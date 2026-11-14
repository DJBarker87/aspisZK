# Token comparison (whitespace and comments stripped) of X8's kept frozen bodies against the pre-round text (2c4e41d232e)
# and the frozen text (3d700effcab), function by function.
import subprocess,re
R='/Users/dominic/ZK'
def git(*a): return subprocess.check_output(['git','-C',R]+list(a)).decode()
D='evidence/aspis-extraction-20261112/tests/differential/'
CASES=[('aspis-core__state_only_hiding','crates/aspis-core/src/state_only_hiding.rs','state_only_selected_mask_value','frozen_state_only_selected_mask_value'),
('aspis-statement__state_only_poseidon','crates/aspis-statement/src/state_only_poseidon.rs','evaluate_state_only_poseidon_oracle_projected','frozen_evaluate_state_only_poseidon_oracle_projected'),
('aspis-statement__pool_v1_pair_forest_semantic_terminal','crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs','composition_parts','frozen_composition_parts'),
('aspis-statement__pool_v1_pair_forest_copy_terminal','crates/aspis-statement/src/pool_v1/pair_forest_copy_terminal.rs','expand','frozen_expand'),
('aspis-r1-cost-probe__candidate','crates/aspis-r1-cost-probe/src/candidate.rs','wide_view','frozen_wide_view'),
('aspis-r1-cost-probe__candidate','crates/aspis-r1-cost-probe/src/candidate.rs','parse_shape','frozen_parse_shape'),
('aspis-r1-cost-probe__one_tx','crates/aspis-r1-cost-probe/src/one_tx.rs','relation_view','frozen_relation_view'),
('aspis-r1-cost-probe__one_tx','crates/aspis-r1-cost-probe/src/one_tx.rs','final_rounds','frozen_final_rounds'),
('aspis-r1-cost-probe__one_tx','crates/aspis-r1-cost-probe/src/one_tx.rs','parse_packed_shape','frozen_parse_packed_shape'),
('aspis-r1-cost-probe__weights','crates/aspis-r1-cost-probe/src/weights.rs','scalar_factor','frozen_scalar_factor'),
('aspis-r1-cost-probe__verifier','crates/aspis-r1-cost-probe/src/verifier.rs','polynomial','frozen_polynomial')]
def strip(s):
    s=re.sub(r'//[^\n]*','',s); s=re.sub(r'/\*.*?\*/','',s,flags=re.S)
    return re.findall(r'[A-Za-z_][A-Za-z_0-9]*|\d[\w.]*|\S',s)
def extract(src,name):
    m=[x.start() for x in re.finditer(r'fn '+re.escape(name)+r'\b',src)]
    if not m: return None
    idx=m[0]; j=src.index('{',idx); d=0;k=j
    while True:
        if src[k]=='{':d+=1
        elif src[k]=='}':
            d-=1
            if d==0:break
        k+=1
    return src[idx:k+1]
def norm(toks,name):
    # drop the fn name token, `pub`, and #[inline..] attributes
    t=[x for x in toks]
    return t
for patch,path,fn,frz in CASES:
    p=git('show','f8c521f75ed:'+D+patch+'.patch')
    added='\n'.join(l[2:] for l in p.splitlines() if l.startswith('+') and not l.startswith('+++'))
    kept=extract(added,frz)
    res=[]
    for rev in ('3d700effcabe','2c4e41d232e','8ba85f1946b'):
        try: src=git('show',rev+':'+path)
        except Exception as e: res.append((rev,'nofile'));continue
        body=extract(src,fn)
        a=strip(kept)[2:]; b=strip(body)[2:]   # skip the function-name token only (first token after `fn`)
        res.append((rev,'IDENTICAL' if a==b else 'DIFFERENT'))
    print(fn,res)
