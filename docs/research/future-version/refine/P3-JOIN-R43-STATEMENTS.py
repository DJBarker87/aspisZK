"""Inventory final source statements, without any proof replay."""
from pathlib import Path
import json,re,hashlib
rec=Path(__file__).parent;root=rec.parent/'lean/refine'
mods=sorted(p.stem for p in root.glob('AspisPinnedProduct*.lean'))+['AspisPinnedFinalProduct']
(rec/'P3-JOIN-R43-ALL-MODULES.json').write_text(json.dumps(mods,indent=2)+'\n')
s=['# Round 43 statement inventory\n','These are source statements of recorded-input model certificates and their symbolic/bounded arithmetic helpers. None is an emitted-verifier acceptance or security-composition theorem. FinalPartR33 and ModelAccepts assembly remain out of scope. F1B is MEASURED, not proved.\n']
rows=[]
for mod in mods:
 p=root/(mod+'.lean');src=p.read_text()
 for m in re.finditer(r'^[ \t]*theorem\s+(\w+)',src,re.M):
  end=src.index(':=',m.end());statement=src[m.start():end].strip();name=m.group(1);line=src[:m.start()].count('\n')+1
  classification='local mathematical helper; all concrete premises are discharged by consumers'
  if name.endswith('_of_recorded'):classification='recorded-input model-reader helper; RecordedAgreement H is retained as the brief-authorized experiment condition'
  if 'Chunk' in mod:classification='unconditional bounded arithmetic/model certificate; one operation or one named predecessor'
  if name=='pinned_input_final_product_of_recorded':classification='recorded-input model-reader certificate under RecordedAgreement H alone'
  elif name=='pinned_product_circles_of_recorded':classification='recorded-input reader projection under RecordedAgreement H; its local successful-view-read premise is discharged in the final product theorem'
  rows.append(dict(name='AspisRefine.PinnedArithmetic.'+name,module=mod,file=str(p),line=line,statement=statement,classification=classification))
  s+=[f'## `{name}`\n',f'[{mod}.lean:{line}](../lean/refine/{mod}.lean#L{line}) — {classification}. Establishes exactly the equality/statement below; does not establish emitted acceptance, F1B, FinalPartR33 or ModelAccepts assembly.\n','```lean\n'+statement+'\n```\n']
(rec/'P3-JOIN-R43-STATEMENTS.md').write_text('\n'.join(s))
(rec/'P3-JOIN-R43-DECLARATIONS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(len(rows),'full statements;',len(mods),'source modules')
