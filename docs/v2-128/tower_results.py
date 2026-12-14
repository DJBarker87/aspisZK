#!/usr/bin/env python3
"""Extract measured SBF costs and source-call censuses, then a conditional model."""
import ast,csv,json,re,statistics
from pathlib import Path
D=Path(__file__).parent;O=D/'tower-evidence'
def write(name,header,rows):
    with (O/name).open('w',newline='') as f:
        w=csv.writer(f,lineterminator='\n');w.writerow(header);w.writerows(rows)
ops=['mul','square','add','reduction','dot_term','scalar_mul','barrier']
raw=[];cost={}
for part in (O/'sbf-all.log').read_text().split('SEED')[1:]:
    seed=int(part.split()[0]);a={int(k,16):int(v) for k,v in re.findall(r'0x544f5745, (0x[0-9a-f]+),.*?Program consumption: (\d+)',part,re.S)}
    bracket=a[0]-a[1]
    for d in (1,2,4,5,6,8,12):
        for j,op in enumerate(ops):
            cu=(a[d*100+2*j]-a[d*100+2*j+1]-bracket)/128
            raw.append([seed,d,op,128,bracket,cu])
for d in (1,2,4,5,6,8,12):
    for op in ops:cost[d,op]=statistics.median(r[-1] for r in raw if r[1:3]==[d,op])
write('microbench.csv',['seed','limbs','operation','iterations','empty_bracket_CU','CU_per_operation_with_loop_and_barriers'],raw)
pairs=[('selector',100,101),('poseidon',101,102),('payment',102,103),('copy',103,104),('combine',104,105),('batch',30,31),('folds',31,32),('weights',40,41),('horner',20,21)]
allcounts={};rows=[]
for build in ('e','copy'):
    labels=json.loads((O/f'labels-{build}.json').read_text());s=(O/f'counts-{build}.log').read_text().split('TOWER_START')[1]
    before=ast.literal_eval(s.splitlines()[0]);after=ast.literal_eval(s.split('TOWER_TOTAL')[1].splitlines()[0]);total=dict(zip(labels,[b-a for a,b in zip(before,after)]))
    points=[]
    for line in s.splitlines():
        m=re.match(r'TOWER_COUNT (\d+) (\[.*\])',line)
        if m:points.append((int(m[1]),ast.literal_eval(m[2])))
    counts={}
    for name,start,end in pairs:
        sums=[0]*len(labels);pending=None
        for id,a in points:
            if id==start:pending=a
            if id==end and pending is not None:
                sums=[x+b-a for x,a,b in zip(sums,pending,a)];pending=None
        counts[name]=dict(zip(labels,sums))
        for label,n in counts[name].items():
            if n:rows.append([build,name,label,n])
    for label,n in total.items():
        if n:rows.append([build,'entire_native_verification',label,n])
    allcounts[build]=counts
write('counts.csv',['build','component','top_level_operation','count'],rows)
# A barrier-subtracted primitive score. Function dispatch, decoding, sparse
# multipliers and raw private kernels are not inferred to be dense products.
def price(label,target=8):
    typ,op=label.split('.')
    d={'M31':1,'CM31':2,'QM31':4,'WideExact':target,'PreparedQm31Multiplier':4,'Prepared':target,'DenseDot':target,'ScalarDot':target}.get(typ)
    if d is None:return 0
    if op in ['add','sub','neg','double','half']:k='add'
    elif op in ['mul','mul_add']:k='mul'
    elif op=='square':k='square'
    elif op=='reduce_u64':k='reduction'
    elif op in ['mul_m31']:k='scalar_mul'
    elif op in ['mul_qm31','mul_cm31']:k='mul' # conservative dense proxy
    elif op=='push':k='dot_term' if typ=='DenseDot' else 'scalar_mul'
    elif op=='finish':k='reduction'
    else:return 0 # inversions outside bracketed arithmetic, separately disclosed
    return max(0,cost[d,k]-cost[d,'barrier'])
def score(counts,target=8):return sum(n*price(label,target) for label,n in counts.items())
copy_measured=dict(zip([x[0] for x in pairs],[13439,44922,59472,120109,8820,3729,271665,110081,82820]))
e_measured=dict(zip([x[0] for x in pairs],[44740,133299,172245,254274,19088,3728,271443,144672,96160]))
modelled=['selector','poseidon','payment','copy','combine','weights']
rawcopy=sum(score(allcounts['copy'][name]) for name in modelled);scale=sum(copy_measured[name] for name in modelled)/rawcopy
fixed=1263868-sum(copy_measured[name] for name in modelled)
result=[]
for build,target,measured in [('copy',8,1263868),('e',8,1712102),('p5',5,None),('p6',6,None),('p12',12,None)]:
    source='copy' if build=='copy' else 'e'
    pred=fixed+scale*sum(score(allcounts[source][name],target) for name in modelled)
    result.append([build,target,round(pred),measured if measured else 'NA',round(pred-measured) if measured else 'NA',scale,fixed])
write('model.csv',['candidate','target_limbs','predicted_CU','measured_CU','prediction_error_CU','COPY_calibrated_primitive_scale','fixed_allowance_CU'],result)
write('model-components.csv',['component','COPY_measured_CU','COPY_raw_score','E_measured_CU','E_raw_score','model_component_CU'],[[name,copy_measured[name],score(allcounts['copy'][name]),e_measured[name],score(allcounts['e'][name]),scale*score(allcounts['e'][name]) if name in modelled else copy_measured[name]] for name,_,_ in pairs])
write('source-loop-counts.csv',['build','component','operation','count','source'],[
 ['COPY','horner','specialised_K_multiply_add',540,'r1_semantic.rs:541; ten rounds, 27 steps, two K halves'],
 ['E','horner','specialised_five_coordinate_E_multiply_add',270,'point_verify.rs:55-80; ten rounds, 27 steps'],
 ['COPY','horner','variable_base_products_in_horner',8640,'r1_semantic.rs:541; 32 products per step'],
 ['E','horner','variable_base_products_in_horner',11340,'point_verify.rs:65-77; 42 products per step, constant factors excluded'],
 ['both','opening_joint_base','raw_limb_products',12920,'one_tx.rs:3574-3590; 17*38*4*5'],
 ['both','opening_joint_base','raw_high_scalar_products',832,'one_tx.rs:3620-3625; 26*4*8'],
 ['both','opening_joint_base','EbyK_dot_push',116,'one_tx.rs:3620-3649; (26+3)*4'],
 ['both','opening_line_sums','raw_high_scalar_products',680,'one_tx.rs:3671-3677; 17*5*8'],
 ['both','opening_line_sums','EbyK_dot_push',85,'one_tx.rs:3671-3677; 17*5'],
])
# Only replace E wire values. K wire values and geometry remain fixed.
wire=[('semantic_mask_sum',1),('semantic_round_coefficients',280),('semantic_terminal_claims',116),('inactive',1),('opening_two_polynomials',14),('final_message',64),('folded_query_values',17*4),('certificate',12)]
assert sum(n for _,n in wire)==556
write('wire.csv',['section','E_elements','current_bytes','p5_bytes','p6_bytes','p12_bytes'],[[name,n,32*n,20*n,24*n,48*n] for name,n in wire]+[['total_E',556,556*32,556*20,556*24,556*48],['whole_proof_width_only',556,102763,102763-556*12,102763-556*8,102763+556*16]])
print(json.dumps({'model':result,'wire_E_count':556,'cost':{str(d):{op:cost[d,op] for op in ops} for d in (1,2,4,5,6,8,12)}},indent=2))
