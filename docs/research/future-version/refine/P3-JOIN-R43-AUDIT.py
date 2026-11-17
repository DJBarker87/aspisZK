from pathlib import Path
import json
rec=Path(__file__).parent;src=rec.parent/'lean/refine'
mods=[m for m in json.loads((rec/'P3-JOIN-R43-ALL-MODULES.json').read_text()) if m!='AspisPinnedProductAudit']
rows=json.loads((rec/'P3-JOIN-R43-DECLARATIONS.json').read_text())
s=''.join(f'import {m}\n' for m in mods)
s+='set_option autoImplicit false\n'
s+='#check @AspisRefine.PinnedArithmetic.pinned_input_final_product_of_recorded\n'
s+='#print axioms AspisRefine.PinnedArithmetic.pinned_input_final_product_of_recorded\n'
for row in rows:
 s+='#check @'+row['name']+'\n#print axioms '+row['name']+'\n'
s+='#print axioms AspisRefine.PinnedArithmetic.product_segment\n'
(src/'AspisPinnedProductAudit.lean').write_text(s)
print(len(mods),'imports;',len(rows),'full theorem checks and axiom audits')
