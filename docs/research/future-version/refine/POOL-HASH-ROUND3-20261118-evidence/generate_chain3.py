"""Generate bounded computation certificates from the pinned Pool emission."""
import argparse
import hashlib
import json
import pathlib
import re

P = 2147483647
EXPECTED = '610cf434bcf73f9d50be77690278ec20ee18a76414d22e755f243d6e97b471cc'
ROOT = pathlib.Path('docs/research/future-version/lean/refine')
DEST = ROOT / 'poolhash3cert'
EVIDENCE = pathlib.Path('docs/research/future-version/refine/POOL-HASH-ROUND3-20261118-evidence')
HEADER = '''set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3.Cert
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
'''
END = 'end AspisRefine.PoolHash3.Cert\nend\n'

def u(n):
    return f'(index3 {n} (by decide))'

def w(n):
    return f'{n}#u32'

def arr(xs):
    return '(Array.make '+str(len(xs))+'#usize ['+','.join(w(x) for x in xs)+'])'

def state(p, r):
    return f'state_{p:02d}_{r:02d}'

def mixed(p, r):
    return f'mixed_{p:02d}_{r:02d}'

def const(kind, i):
    return f'{kind}_constant_{i:02d}'

def mat(v):
    a,b,c,d=v
    return [(2*a+3*b+c+d)%P,(a+2*b+3*c+d)%P,(a+b+2*c+3*d)%P,(3*a+b+c+2*d)%P]

def ext(v):
    rows=[mat(v[i:i+4]) for i in range(0,16,4)]
    sums=[sum(row[i] for row in rows) for i in range(4)]
    return [(row[i]+sums[i])%P for row in rows for i in range(4)]

def internal(v, shifts):
    part=sum(v[1:]); full=part+v[0]
    return [(part+P-v[0])%P]+[(full+(v[i]<<shifts[i-1]))%P for i in range(1,16)]

def trace(left, right, initial, partial, final, shifts, tweak):
    v=left+right
    v[15]=(v[15]+tweak)%P
    result={'left':left,'right':right,'input':v.copy(),'linear':ext(v),'rounds':[]}
    v=result['linear']
    for kind,constants in [('initial',initial),('internal',partial),('final',final)]:
        for i,c in enumerate(constants):
            if kind=='internal':
                sb=v.copy(); sb[0]=pow((v[0]+c)%P,5,P); out=internal(sb,shifts)
            else:
                sb=[pow((x+y)%P,5,P) for x,y in zip(v,c)]; out=ext(sb)
            assert all(0<=x<P for x in sb+out)
            result['rounds'].append({'kind':kind,'index':i,'input':v,'sboxes':sb,'output':out})
            v=out
    result['output']=v[:8]
    return result

def get_constants(funs,name,width,count):
    block=funs[funs.index('def aspis_statement.poseidon2.'+name):]
    block=block.split('/--',1)[0]
    values=[int(x.replace('_','')) for x in re.findall(r'(\d[\d_]*)#u'+str(width),block)]
    assert len(values)==count,(name,len(values))
    return values

def template(name,theorem):
    s=(ROOT/(name+'.lean')).read_text()
    s=s[s.index('theorem '+theorem):]
    s=s[s.index(' := by\n')+len(' := by\n'):].split('\n#print',1)[0]
    vectors=list(re.finditer(r'\(Array.make 16#usize \[[^\]]*\]\)',s))
    assert len(vectors)==2
    for m,replacement in reversed(list(zip(vectors,['@INPUT@','@OUTPUT@']))):
        s=s[:m.start()]+replacement+s[m.end():]
    return s

def canonical(name, values):
    cells=','.join(w(n) for n in values)
    cases=' | '.join('rfl' for _ in values)
    return f'''theorem canonical_{name} : CanonicalWords11 {name} := by
  intro x hx
  change x ∈ [{cells}] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with {cases}
  all_goals decide
#print axioms canonical_{name}
'''

def chain_data_text():
    names=[f'chain_{i:02d}' for i in range(22)]
    source='import poolhash3cert.Data3\nimport AspisPoolHashTableConstruction3\n\n'+HEADER+'open AspisRefine.PoolHash2\n'
    source+='/-! Bounded observations of literal source data. The recurrence itself\n is proved by root_constructs3 and table_constructs3. -/\n'
    source+='def chainList3 : List Digest12 := ['+','.join(names)+']\n'
    source+='def chain3 (i : Nat) : Digest12 := chainList3[i]!\n'
    proof='True.intro'
    for name in reversed(names):proof=f'⟨canonical_{name},{proof}⟩'
    source+='theorem chain_list_canonical3 : NodeListCanon chainList3 := by\n  exact '+proof+'\n#print axioms chain_list_canonical3\n'
    source+='''theorem chain_canonical3 (i : Nat) (bound : i < 22) : CanonicalWords11 (chain3 i) := by
  apply nodeListCanon_mem chain_list_canonical3
  have length : i < chainList3.length := by change i < 22; exact bound
  simp only [chain3,getElem!_pos,length]
  exact List.getElem_mem _
#print axioms chain_canonical3
'''
    for i,name in enumerate(names):
        source+=f'''theorem chain_at_{i:02d}_3 : chain3 {i} = {name} := by
  change {name} = {name}
  exact Eq.refl _
#print axioms chain_at_{i:02d}_3
'''
    for i in range(21):
        source+=f'''theorem source_root_value_{i:02d}_3 : empty_roots.POOL_V1_EMPTY_ROOTS.val[{i}]'(by simp) = chain3 {i} := by
  unfold empty_roots.POOL_V1_EMPTY_ROOTS
  simp only [Array.make_val]
  rw [chain_at_{i:02d}_3]
'''
        if i==0:
            source+='''  apply Aeneas.Std.Array.ext
  simp only [Array.repeat,Array.from_val,chain_00,Array.make_val,aspis_core.field.M31.ZERO,UScalar.ofNatCore_val_eq]
  rfl
'''
        else:
            source+=f'  change chain_{i:02d} = chain_{i:02d}\n  exact Eq.refl _\n'
        source+=f'#print axioms source_root_value_{i:02d}_3\n'
    source+='''theorem source_root_value3 (i : Nat) (bound : i < 21) :
    empty_roots.POOL_V1_EMPTY_ROOTS.val[i]'(by simpa using bound) = chain3 i := by
  interval_cases i
'''
    for i in range(21):source+=f'  · exact source_root_value_{i:02d}_3\n'
    source+='''#print axioms source_root_value3
@[local step] theorem source_root_index3 (i : Usize) (bound : i.val < 21) :
    Array.index_usize empty_roots.POOL_V1_EMPTY_ROOTS i ⦃ fun out => out = chain3 i.val ⦄ := by
  apply spec_mono (Array.index_usize_spec empty_roots.POOL_V1_EMPTY_ROOTS i (by simpa using bound))
  intro out eq
  rw [eq]
  exact source_root_value3 i.val bound
#print axioms source_root_index3

theorem pair_table_image3 : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok (constructedEmpty3 chain3) := by
  have hs : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS ⦃ fun out => out = constructedEmpty3 chain3 ⦄ := by
    unfold empty_roots.POOL_V1_PAIR_EMPTY_ROOTS
    step*
    all_goals try scalar_tac
    apply Aeneas.Std.Array.ext
    simp_all only [constructedEmpty3,Array.make_val,UScalar.ofNatCore_val_eq]
'''
    source+='    change ['+','.join(f'chain3 {i}' for i in range(1,22))+'] = rootPrefix3 chain3 21\n'
    source+='    have prefix00 : ([] : List Digest12) = rootPrefix3 chain3 0 := root_prefix_zero3 chain3\n'
    for n in range(1,22):
        previous='['+','.join(f'chain3 {i}' for i in range(1,n))+']'
        current='['+','.join(f'chain3 {i}' for i in range(1,n+1))+']'
        source+=f'    have prefix{n:02d} : {current} = rootPrefix3 chain3 {n} := by\n'
        source+=f'      simpa only [List.nil_append,List.cons_append] using root_prefix_extend3 chain3 {n-1} {previous} prefix{n-1:02d}\n'
    source+='''    exact prefix21
  obtain ⟨_,success,rfl⟩ := spec_result hs
  exact success
#print axioms pair_table_image3
'''
    return source+END

def build(funs,indices):
    iv=get_constants(funs,'EXTERNAL_INITIAL',32,64)
    fv=get_constants(funs,'EXTERNAL_FINAL',32,64)
    partial=get_constants(funs,'INTERNAL',32,14)
    shifts=get_constants(funs,'INTERNAL_SHIFTS',8,15)
    tweak=get_constants(funs,'MERKLE_NODE_COMPRESSION_V3_TWEAK',32,1)[0]
    initial=[iv[i:i+16] for i in range(0,64,16)]
    final=[fv[i:i+16] for i in range(0,64,16)]
    assert all(0<=x<P for x in iv+fv+partial+[tweak])
    chain=[[0]*8]; records=[]
    for _ in range(21):
        r=trace(chain[-1],chain[-1],initial,partial,final,shifts,tweak)
        records.append(r); chain.append(r['output'])
    # The exceptional mixed-input cell is separate from the 21 chain links.
    records.append(trace(chain[19],chain[0],initial,partial,final,shifts,tweak))
    assert records[21]['output']!=chain[20]
    files={}
    data='import AspisPoolHashRoundCells3\n\n'+HEADER
    data+='''def progress3 (input output : State) (i : Nat) : State :=
  Array.make 16#usize (output.val.take i ++ input.val.drop i) (by
    simp only [List.length_append,List.length_take,List.length_drop,Array.length_eq,UScalar.ofNatCore_val_eq]
    omega)
'''
    for i,d in enumerate(chain):
        name=f'chain_{i:02d}'
        data+=f'abbrev {name} : Digest12 := {arr(d)}\n'+canonical(name,d)
    data+=f'abbrev bad_root3 : Digest12 := {arr(records[21]["output"])}\n'
    data+=canonical('bad_root3',records[21]['output'])
    for kind,rows in [('initial',initial),('final',final)]:
        for i,row in enumerate(rows):
            data+=f'abbrev {const(kind,i)} : State := {arr(row)}\n'
    for i,c in enumerate(partial):
        data+=f'abbrev {const("internal",i)} : U32 := {w(c)}\n'
    for p,r in enumerate(records):
        data+=f'abbrev input_{p:02d} : State := {arr(r["input"])}\n'
        data+=f'abbrev {state(p,0)} : State := {arr(r["linear"])}\n'
        for j,round in enumerate(r['rounds']):
            data+=f'abbrev {mixed(p,j)} : State := {arr(round["sboxes"])}\n'
            data+=f'abbrev {state(p,j+1)} : State := {arr(round["output"])}\n'
    files['Data3']=data+END
    files['ChainData3']=chain_data_text()
    constants='import poolhash3cert.Data3\n\n'+HEADER
    for kind,count,emitted in [('initial',4,'EXTERNAL_INITIAL'),('final',4,'EXTERNAL_FINAL'),('internal',14,'INTERNAL')]:
        for i in range(count):
            constants+=f'''theorem lookup_{kind}_{i:02d}_3 : Array.index_usize aspis_statement.poseidon2.{emitted} {u(i)} = .ok {const(kind,i)} := by
  obtain ⟨_,he,rfl⟩ := spec_result (Array.index_usize_spec aspis_statement.poseidon2.{emitted} {u(i)} (by simp only [Array.length,Array.length_eq,index_val3,UScalar.ofNatCore_val_eq]; decide))
  rw [he]
  simp only [index_val3]
  unfold aspis_statement.poseidon2.{emitted}
  all_goals congr 1
#print axioms lookup_{kind}_{i:02d}_3
'''
        constants+=f'''theorem length_{kind}_3 : Slice.len (Array.to_slice aspis_statement.poseidon2.{emitted}) = {u(count)} := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val,Array.length_to_slice]
  simp only [index_val3,UScalar.ofNatCore_val_eq]
#print axioms length_{kind}_3
'''
    files['Constants3']=constants+END
    ext_body=template('AspisPoolHashLinearProbe3','linear_probe3')
    int_body=template('AspisPoolHashInternalProbe3','internal_probe3').replace('[List.getElem_set,','[List.getElem_set,modWord3,')
    for p in indices:
        r=records[p]
        external=[('lead',r['input'],r['linear'],'input_'+f'{p:02d}',state(p,0))]
        external += [(f'r{j:02d}',row['sboxes'],row['output'],mixed(p,j),state(p,j+1)) for j,row in enumerate(r['rounds']) if row['kind']!='internal']
        mats='import poolhash3cert.Data3\n\n'+HEADER
        for tag,values,_,_,_ in external:
            for k in range(4):
                vals=values[4*k:4*k+4]; out=mat(vals)
                args=' '.join(w(v) for v in vals)
                name=f'mat_{p:02d}_{tag}_{k}_3'
                mats+=f'''theorem {name} : aspis_statement.poseidon2.mat4_lazy_values {args} = .ok {arr(out)} := by
  obtain ⟨_,he,rfl⟩ := spec_result (mat_exact3 {args} (by decide) (by decide) (by decide) (by decide))
  rw [he]
  all_goals congr 1
#print axioms {name}
'''
        files[f'Mat{p:02d}']=mats+END
        linear=f'import poolhash3cert.Mat{p:02d}\n\n'+HEADER+'attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3\n'
        for tag,_,_,input_name,out_name in external:
            name=f'external_{p:02d}_{tag}_3'
            body=ext_body.replace('@INPUT@',input_name).replace('@OUTPUT@',out_name)
            body=body.replace('[Array.set_val_eq,Array.make_val','[Array.set_val_eq,Array.from_val,Array.make_val')
            body=body.replace('[Array.index_usize,lift','[Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,lift')
            body=body.replace('    unfold aspis_statement.poseidon2.external_linear_lazy',f'    dsimp only [{input_name},{out_name}]\n    unfold aspis_statement.poseidon2.external_linear_lazy')
            for k in range(4): body=body.replace(f'mat_probe_{k}_3',f'mat_{p:02d}_{tag}_{k}_3')
            linear+=f'''set_option maxRecDepth 4000 in
theorem {name} : aspis_statement.poseidon2.external_linear_lazy {input_name} = .ok {out_name} := by
'''+body+f'\n#print axioms {name}\n'
        files[f'External{p:02d}']=linear+END
        for part,js in [('A',range(4,11)),('B',range(11,18))]:
            internal_text='import poolhash3cert.Data3\n\n'+HEADER+'attribute [local step] numeric_get3 linear_put_exact3 reduce_exact3\n'
            for j in js:
                name=f'internal_{p:02d}_{j:02d}_3'
                body=int_body.replace('@INPUT@',mixed(p,j)).replace('@OUTPUT@',state(p,j+1))
                body=body.replace('[Array.set_val_eq,Array.make_val','[Array.set_val_eq,Array.from_val,Array.make_val')
                body=body.replace('[Array.index_usize,aspis_statement','[Array.index_usize,Array.getElem?_Usize_eq,Array.make,Array.from_val,index3,index_val3,aspis_statement')
                body=body.replace('    unfold aspis_statement.poseidon2.internal_linear_lazy',f'    dsimp only [{mixed(p,j)},{state(p,j+1)}]\n    unfold aspis_statement.poseidon2.internal_linear_lazy')
                internal_text+=f'''set_option maxRecDepth 4000 in
theorem {name} : aspis_statement.poseidon2.internal_linear_lazy {mixed(p,j)} = .ok {state(p,j+1)} := by
'''+body+f'\n#print axioms {name}\n'
            files[f'Internal{p:02d}{part}']=internal_text+END
        sboxes='import poolhash3cert.Data3\n\n'+HEADER
        for j,row in enumerate(r['rounds']):
            if row['kind']=='internal':continue
            cname=const(row['kind'],row['index'])
            for i in range(17):sboxes+=f'abbrev progress_{p:02d}_{j:02d}_{i:02d} := progress3 {state(p,j)} {mixed(p,j)} {i}\n'
            for i in range(16):
                before=f'progress_{p:02d}_{j:02d}_{i:02d}'; after=f'progress_{p:02d}_{j:02d}_{i+1:02d}'
                name=f'sbox_body_{p:02d}_{j:02d}_{i:02d}_3'
                sboxes+=f'''theorem {name} : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body {cname} ⟨{u(i)},{u(16)}⟩ {before} = .ok (.cont (⟨{u(i+1)},{u(16)}⟩,{after})) := by
  convert sbox_body3 {cname} {before} {u(i)} (by decide) (by decide) (by decide) using 1 <;> congr 1
#print axioms {name}
'''
            name=f'sbox_loop_{p:02d}_{j:02d}_3'
            sboxes+=f'''theorem {name} : aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨{u(0)},{u(16)}⟩ {state(p,j)} {cname} = .ok {mixed(p,j)} := by
'''
            sboxes+=f'  change aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 ⟨{u(0)},{u(16)}⟩ progress_{p:02d}_{j:02d}_00 {cname} = .ok progress_{p:02d}_{j:02d}_16\n'
            for i in range(16):sboxes+=f'  rw [sbox_continue3 _ _ _ _ _ sbox_body_{p:02d}_{j:02d}_{i:02d}_3]\n'
            sboxes+='  exact sbox_finished3 _ _\n'+f'#print axioms {name}\n'
        files[f'Sboxes{p:02d}']=sboxes+END
        flow='\n'.join('import poolhash3cert.'+n for n in ['Constants3',f'External{p:02d}',f'Internal{p:02d}A',f'Internal{p:02d}B',f'Sboxes{p:02d}'])+'\n\n'+HEADER
        for j,row in enumerate(r['rounds']):
            kind=row['kind'];i=row['index']; count=14 if kind=='internal' else 4
            loop={'initial':0,'internal':1,'final':2}[kind]
            name=f'round_body_{p:02d}_{j:02d}_3'
            flow+=f'''theorem {name} : aspis_statement.poseidon2.permute_optimized_untraced_loop{loop}.body ⟨{u(i)},{u(count)}⟩ {state(p,j)} = .ok (.cont (⟨{u(i+1)},{u(count)}⟩,{state(p,j+1)})) := by
'''
            if kind=='internal':
                flow+=f'''  have image : firstSboxImage3 {state(p,j)} {const(kind,i)} = {mixed(p,j)} := by congr 1
  convert internal_body_cell3 ⟨{u(i)},{u(count)}⟩ {state(p,j)} {mixed(p,j)} {state(p,j+1)} {const(kind,i)} (by decide) (by decide) lookup_{kind}_{i:02d}_3 (by decide) (by decide) image internal_{p:02d}_{j:02d}_3 using 1 <;> congr 1
'''
            else:
                flow+=f'''  convert {kind}_body_cell3 ⟨{u(i)},{u(count)}⟩ {state(p,j)} {mixed(p,j)} {state(p,j+1)} {const(kind,i)} (by decide) (by decide) lookup_{kind}_{i:02d}_3 sbox_loop_{p:02d}_{j:02d}_3 external_{p:02d}_r{j:02d}_3 using 1 <;> congr 1
'''
            flow+=f'#print axioms {name}\n'
        for kind,js,start,finish,count,loop in [('initial',range(4),0,4,4,0),('internal',range(4,18),4,18,14,1),('final',range(18,22),18,22,4,2)]:
            name=f'phase_{p:02d}_{kind}_3'
            flow+=f'''theorem {name} : aspis_statement.poseidon2.permute_optimized_untraced_loop{loop} ⟨{u(0)},{u(count)}⟩ {state(p,start)} = .ok {state(p,finish)} := by
'''
            for j in js:flow+=f'  rw [{kind}_continue3 _ _ _ _ round_body_{p:02d}_{j:02d}_3]\n'
            flow+=f'  exact {kind}_finished3 _ _ (by decide)\n#print axioms {name}\n'
        flow+=f'''theorem permutation_{p:02d}_cell3 : aspis_statement.poseidon2.permute_optimized_untraced input_{p:02d} = .ok {state(p,22)} := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced
  simp only [external_{p:02d}_lead_3,lift,bind_ok,length_initial_3,length_internal_3,length_final_3]
  change (do
    let x ← aspis_statement.poseidon2.permute_optimized_untraced_loop0 ⟨{u(0)},{u(4)}⟩ {state(p,0)}
    let y ← aspis_statement.poseidon2.permute_optimized_untraced_loop1 ⟨{u(0)},{u(14)}⟩ x
    aspis_statement.poseidon2.permute_optimized_untraced_loop2 ⟨{u(0)},{u(4)}⟩ y) = _
  simp only [bind_tc_eq,phase_{p:02d}_initial_3,phase_{p:02d}_internal_3,phase_{p:02d}_final_3,bind_ok]
#print axioms permutation_{p:02d}_cell3
'''
        left=f'chain_{p:02d}' if p<21 else 'chain_19'
        right=left if p<21 else 'chain_00'
        out=f'chain_{p+1:02d}' if p<21 else 'bad_root3'
        flow+=f'''theorem parent_{p:02d}_cell3 : aspis_statement.pool_v1.format.pool_v1_tree_parent {left} {right} = .ok {out} := by
  have inputEq : compressionInput3 {left} {right} = input_{p:02d} := by
    unfold compressionInput3 aspis_statement.poseidon2.MERKLE_NODE_COMPRESSION_V3_TWEAK
    congr 1
  have cell := permutation_{p:02d}_cell3
  rw [←inputEq] at cell
  convert compression_from_cell3 {left} {right} {state(p,22)} canonical_{left} canonical_{right} cell using 1 <;> congr 1
#print axioms parent_{p:02d}_cell3
'''
        files[f'Flow{p:02d}']=flow+END
    return files

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--funs',required=True)
    parser.add_argument('--indices',default='0,21')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    raw=pathlib.Path(args.funs).read_bytes()
    if hashlib.sha256(raw).hexdigest()!=EXPECTED:raise SystemExit('Emission source does not match the pinned digest.')
    indices=list(range(22)) if args.indices=='all' else sorted(set(map(int,args.indices.split(','))))
    if not indices or min(indices)<0 or max(indices)>21:raise SystemExit('Cell index is outside the construction.')
    files=build(raw.decode(),indices)
    manifest={'pin':'25693841f3e','emission_source_sha256':EXPECTED,'chain_cells':list(range(21)),
              'exceptional_mixed_cell':21,'selected_cells':indices,'modules':[]}
    for name,source in sorted(files.items()):
        path=DEST/(name+'.lean')
        manifest['modules'].append({'module':str(path),'source_sha256':hashlib.sha256(source.encode()).hexdigest()})
        if args.check:
            if not path.exists() or path.read_text()!=source:raise SystemExit('Generated source differs from its construction.')
        else:
            path.parent.mkdir(parents=True,exist_ok=True);path.write_text(source)
    target=EVIDENCE/'CHAIN-MANIFEST.json'
    text=json.dumps(manifest,indent=2)+'\n'
    if args.check:
        if not target.exists() or target.read_text()!=text:raise SystemExit('Construction manifest differs.')
    else:target.write_text(text)
    print('Construction manifest check exits 0.' if args.check else f'Generated {len(files)} bounded modules.')

if __name__=='__main__':main()
