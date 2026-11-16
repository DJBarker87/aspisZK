#!/usr/bin/env python3
"""Compare the complete public serializer and repository callees by function span."""
import difflib, hashlib, json, pathlib, re, subprocess
HERE=pathlib.Path(__file__).resolve().parent
path='crates/aspis-statement/src/pool_v1/pair_forest_semantic_terminal.rs'
refs=['3d700effcab','3df10bfced17']
texts=[subprocess.check_output(['git','show',r+':'+path]).decode() for r in refs]
rows=[];diff=[]
for name in ['private_public','withdrawal_public','semantic','public_bytes']:
    spans=[];lines=[]
    for text in texts:
        matches=list(re.finditer(r'(?m)^\s*(?:pub )?fn '+name+r'(?:\s|\(|<)',text))
        assert len(matches)==1
        start=matches[0].start();end=text.index('{',matches[0].end())+1;depth=1
        while depth:
            if text[end]=='{':depth+=1
            if text[end]=='}':depth-=1
            end+=1
        spans.append(text[start:end]+'\n');lines.append(text[:start].count('\n')+1)
    rows.append(dict(function=name,identical=spans[0]==spans[1],revisions={
        r:dict(sha256=hashlib.sha256(s.encode()).hexdigest(),first_line=line)
        for r,s,line in zip(refs,spans,lines)}))
    diff.extend(difflib.unified_diff(*[s.splitlines(keepends=True) for s in spans],
        fromfile=refs[0]+':'+name,tofile=refs[1]+':'+name))
result=dict(path=path,functions=rows,nested_callees=['public_bytes.fields','public_bytes.frontier'],
    note='Nested callees are included verbatim in public_bytes span. Primitive M31 tuple projection and u32/u64 to_le_bytes and Vec methods use Rust builtins/library; no other repository functions are called.')
(HERE/'freeze-pin-serializer-check.json').write_text(json.dumps(result,indent=2)+'\n')
(HERE/'freeze-pin-serializer.diff').write_text(''.join(diff))
assert all(r['identical'] for r in rows)
print('Four complete function spans, including both nested serializer helpers: identical')
