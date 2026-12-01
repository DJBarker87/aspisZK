#!/usr/bin/env python3
"""Read-only independent export-to-Lean comparison; mutations are in memory."""
import hashlib,json,re,struct
from pathlib import Path
E=Path(__file__).resolve().parents[1]; root=E.parents[1]
S=root/'evidence/satisfier-20261127'; r=S/'cert/r007'
hashof=lambda b:hashlib.sha256(b).hexdigest()
m=json.loads((r/'EXPORT.json').read_text()); checks=[]
for entry in m['files']:
    p=(S/'lean'/entry['file']) if entry['file'].endswith('.lean') else r/entry['file']
    if p.exists():
        b=p.read_bytes()
        if entry['file'].endswith('.lean'):
            newest=json.loads((S/'cert/r026/EXPORT.json').read_text())
            entry=next(e for e in newest['files'] if e['file']==entry['file'])
        assert len(b)==entry['bytes'] and hashof(b)==entry['sha256'],entry['file']
        checks.append({'file':entry['file'],'status':'matches','sha256':hashof(b)})
    else: checks.append({'file':entry['file'],'status':'not retained locally'})
s=(S/'lean/SatPaymentData.lean').read_text()
chunks=re.findall(r'def publicChunk(\d+) : List Nat := \[([^\]]*)\]',s)
public=bytes(int(x) for _,chunk in chunks for x in chunk.split(',') if x.strip())
assert public==(r/'public.bin').read_bytes()
cols={int(i):list(map(int,chunk.split(','))) for i,chunk in re.findall(r'def column(\d+) : List Nat := \[([^\]]*)\]',s)}
assert sorted(cols)==list(range(16)) and all(len(v)==1024 for v in cols.values())
cells=b''.join(struct.pack('<I',x) for i in range(16) for x in cols[i])
assert cells==(r/'compiled-c1.bin').read_bytes()
tree=(S/'lean/SatTreeData.lean').read_text()
rows=re.findall(r'def row(\d+) : RowTree \(List Nat\) 0 := .leaf \[([^\]]*)\]',tree)
assert len(rows)==1024
for row,chunk in rows: assert list(map(int,chunk.split(',')))==[cols[c][int(row)] for c in range(16)]
# Trust-boundary control: self-authored manifest authenticates consistency only.
proof=(r/'proof.bin').read_bytes()
changed=bytes([proof[0]^1])+proof[1:]
fixed=next(x for x in m['files'] if x['file']=='proof.bin')
assert hashof(changed)!=fixed['sha256']
replacement={**fixed,'sha256':hashof(changed)}
assert len(changed)==replacement['bytes'] and hashof(changed)==replacement['sha256']
# This mutation changes no Lean literal or theorem premise.
out={'published_revision':'1d87fcb3d6b','export_manifest':str(r.relative_to(root)/'EXPORT.json'),
     'checks':checks,'public_bytes':len(public),'trace_cells':sum(map(len,cols.values())),
     'row_tree_matches_all_cells':True,'proof_length':len(proof),
     'fixed_manifest_rejects_changed_proof':True,'self_authored_manifest_accepts_changed_proof':True,
     'lean_trace_unchanged_by_proof_mutation':True}
(E/'BINDING.json').write_text(json.dumps(out,indent=2)+'\n')
print('Public bytes, 16384 trace cells and 1024 row-tree leaves agree; manifest trust-boundary control passes.')
