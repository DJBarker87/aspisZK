#!/usr/bin/env python3
"""Compile-free identity check: Lean's literal blocks versus extracted byte blobs."""
import hashlib,json,pathlib,re
H=pathlib.Path(__file__).resolve().parent
s=(H/'../../lean/refine/bind/BindRecordedGates.lean').resolve().read_text()
rows=json.loads((H/'extracted-fixtures.json').read_text());output=[]; mutations=[]; withdrawal=next(r for r in rows if r['kind']=='withdrawal')
for row in rows:
 k=row['kind'];part=s.split('namespace '+k+'\n',1)[1].split('end '+k,1)[0];env={}
 def expr(t):
  t=re.sub(r'([a-z_0-9]+)\.val',r'\1',t)
  t=t.replace('1 :: destination','([1] + destination)').replace(' ++ ',' + ')
  return eval(t,{'__builtins__':{}},env)
 for name,ty,body in re.findall(r'def (\w+) : (List Byte|Bytes32) := ([^\n]+)',part):
  if ty=='Bytes32':body=body[1:body.index('],')+1]
  env[name]=expr(body)
 b=bytes(env['recordedPublicBytes']);assert b.hex()==row['public_bytes_hex']
 expected=bytes(json.loads((H/(k+'-public-bytes.json')).read_text()));assert b==expected
 output.append(dict(kind=k,length=len(b),sha256=hashlib.sha256(b).hexdigest(),exact_literal_identity=True))
 prefix=bytes(env['recordedPrefix']); flagOffset=1519 if k=='transfer' else 1491
 assert prefix==b[:flagOffset]
 variants={'append_one_byte':b+bytes([0]),'flag_two':prefix+bytes([2])+b[flagOffset+1:]}
 if k=='withdrawal': variants['withdrawal_without_destination']=prefix+bytes([0])
 else: variants['transfer_with_destination']=prefix+bytes([1])+bytes(withdrawal['destination'])
 for name,v in variants.items():
  mutations.append(dict(kind=k,mutation=name,flag_offset=flagOffset,length=len(v),sha256=hashlib.sha256(v).hexdigest(),hex=v.hex()))
(H/'gate-mutations.json').write_text(json.dumps(mutations,indent=2)+'\n')
(H/'gate-literal-identity.json').write_text(json.dumps(output,indent=2)+'\n');print(json.dumps(output))
