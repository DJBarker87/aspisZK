"""Bind retained Rust read certificates to the selected model descriptors.

Only structural source layout is emitted here. Arithmetic certificates are
emitted permanently by the optimized Rust generator, never computed by this
bridge or by a concrete Lean field evaluator.
"""
import hashlib,json,pathlib,re
E=pathlib.Path(__file__).resolve().parents[1]
root=E.parents[1]
source=root/'docs/research/future-version/lean/refine/bind/R0P/CopyConstants.lean'
s=source.read_text()
def links(part):
 text=s.split('def '+part+' :')[1].split('\n]')[0]
 return [tuple(map(int,m)) for m in re.findall(r'⟨(\d+), (\d+), (\d+), ⟨(\d+), (\d+), (\d+)⟩, ⟨(\d+), (\d+), (\d+)⟩⟩',text)]
rows=links('copyLinksBeforePositivity')
for i in range(4):
 rows.append(tuple(map(int,re.search(r'def copyPositivityLink'+str(i)+r' : CopyLink :=\s*⟨(\d+), (\d+), (\d+), ⟨(\d+), (\d+), (\d+)⟩, ⟨(\d+), (\d+), (\d+)⟩⟩',s).groups())))
rows+=links('copyLinksAfterPositivity')
assert len(rows)==136
native=json.loads((E/'cert/r022/copy-tuples.json').read_text())
assert len(native)==136
patterns=[list(range(16)),list(range(8)),list(range(2,8)),list(range(6)),list(range(2)),list(range(6,8)),[0],[10],[1],[2],list(range(8,16)),list(range(2,10)),list(range(1,9)),list(range(8,16))]
ends={};adds=set()
for model,nat in zip(rows,native):
 tag,kind,level,pr,ps,pp,cr,cs,cp=model
 assert tag==nat['tag'] and pr==nat['producer_row'] and cr==nat['consumer_row']
 assert nat['active']==(kind in (0,1,3))
 for row,pat,side in [(pr,pp,'producer'),(cr,cp,'consumer')]:
  reads=nat[side+'_reads'];assert len(reads)==16
  for i,r in enumerate(reads):
   if i>=len(patterns[pat]):assert r['kind']==0 and r['value']==0
   else:
    assert r['kind']==1 and r['row']==row and r['column']==patterns[pat][i]
    assert r['offset']==(1051521018 if pat==10 and i==7 else 0)
    if r['offset']:adds.add(tuple(r[k] for k in ('cell','offset','value','quotient')))
  old=ends.setdefault((row,pat),reads);assert old==reads
addindex={a:i for i,a in enumerate(sorted(adds))}
head=['import SatPaymentReadback','import SatReadCells0','import SatReadCells1','import SatReadCells2','import SatReadCells3','import SatOffsetData','','noncomputable section','namespace PTOP.Satisfier.CopyReadback','open PTOP.Satisfier PTOP.Satisfier.Payment PTOP.Satisfier.ReadCells','set_option autoImplicit false','set_option maxRecDepth 4096','set_option maxHeartbeats 800000','attribute [local irreducible] pre','']
# A 16-cell vector is a bounded read structure. Values remain Nat-cast atoms.
for group in range(4):
 lines=list(head)
 for idx,((row,pat),reads) in enumerate(sorted(ends.items())):
  if idx%4!=group:continue
  values=','.join(str(r['value']) for r in reads)
  lines += [f'def tuple{row}_{pat} : Fin 16 → F := fun i => (([{values}] : List Nat).getD i.val 0 : F)',f'theorem endpoint{row}_{pat} :',f'    R0P.copyPatternTuple (R0P.copyPatterns {pat})',f'      (fun c : Fin 16 => pre ⟨c.val,by omega⟩ (PTOP.TraceModelP.physicalRow {row})) = tuple{row}_{pat} := by','  funext i','  fin_cases i']
  for r in reads:
   if r['kind']==0:
    lines += ['  · change (0 : F) = ((0 : Nat) : F)','    exact (Nat.cast_zero).symm']
   else:
    c=r['column'];cell=r['cell'];off=r['offset'];value=r['value']
    hr=f'pre_read {c} {row} column{c} {cell} (by rfl) cell{c}_{row}'
    lines += [f'  · change pre ⟨{c},by omega⟩ (PTOP.TraceModelP.physicalRow {row}) + (({off} : Nat) : F) = (({value} : Nat) : F)']
    if off==0:lines += ['    rw [Nat.cast_zero, add_zero]',f'    exact {hr}']
    else:
     n=addindex[tuple(r[k] for k in ('cell','offset','value','quotient'))]
     lines += [f'    rw [{hr}]',f'    exact checked_offset {cell} {off} {value} {r["quotient"]} PTOP.Satisfier.OffsetCertificate.offset{n}']
  lines.append('')
 lines += ['end PTOP.Satisfier.CopyReadback','end','']
 (E/'lean'/f'SatEndpointReads{group}.lean').write_text('\n'.join(lines))
meta={'source_path':str(source.relative_to(root)),'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'native_export':'cert/r022/copy-tuples.json','native_sha256':hashlib.sha256((E/'cert/r022/copy-tuples.json').read_bytes()).hexdigest(),'endpoint_count':len(ends),'links':rows,'endpoints':[[r,p,idx%4] for idx,(r,p) in enumerate(sorted(ends))]}
(E/'cert/COPY-READ-BINDING.json').write_text(json.dumps(meta,indent=2)+'\n')
print(len(ends),'distinct model endpoints bound structurally to the retained native export')

text=(E/'lean/SatEndpointReads0.lean').read_text()
for g in range(4):
 text=(E/'lean'/f'SatEndpointReads{g}.lean').read_text()
 m=re.search(r'def tuple44_6 .*?(?=\ndef tuple|\nend PTOP)',text,re.S)
 if m:break
assert m
sample='\n'.join(x for x in head if x not in ['import SatReadCells1','import SatReadCells2','import SatReadCells3','import SatOffsetData']).replace('namespace PTOP.Satisfier.CopyReadback','namespace PTOP.Satisfier.EndpointSample')+'\n'+m.group()+'\n#print axioms endpoint44_6\nend PTOP.Satisfier.EndpointSample\nend\n'
(E/'lean/SatEndpointSample.lean').write_text(sample)
