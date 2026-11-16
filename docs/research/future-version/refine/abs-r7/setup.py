import pathlib,subprocess,json,hashlib,re
root=pathlib.Path.cwd(); d=pathlib.Path('/tmp/p0abs-r7'); src=d/'src';src.mkdir(exist_ok=True)
paths=subprocess.check_output(['git','diff','--name-only','--diff-filter=A','origin/future-version','HEAD','--','docs/research/future-version/lean/refine/*.lean'],text=True).splitlines()
rows=[]
for p in paths:
 b=subprocess.check_output(['git','show','HEAD:'+p]); m=p.split('/lean/refine/')[1][:-5].replace('/','.')
 out=src/(m.replace('.','/')+'.lean');out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(b)
 rows.append(dict(module=m,source=p,source_sha256=hashlib.sha256(b).hexdigest(),source_revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()))
(d/'manifest.json').write_text(json.dumps(rows,indent=2)+'\n')
g='\n'.join('import '+r['module'] for r in rows)+'''
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut out : Array String := #[]
  for i in [0:names.size] do
    let m := names[i]!
    let md := env.header.moduleData[i]!
    if md.imports.isEmpty then out := out.push s!"{m}\\t"
    for imp in md.imports do
      out := out.push s!"{m}\\t{imp.module}"
  IO.FS.writeFile "/home/dombarker/project-offloads/future-version-20261111/p0/abs/r7/import-graph.tsv.new" (String.intercalate "\\n" out.toList ++ "\\n")
  logInfo m!"modules {names.size} edges {out.size}"
'''
(d/'R7ImportGraph.lean').write_text(g)
print(len(rows))
