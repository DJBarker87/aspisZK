"""Named additive cells for the ten recorded semantic boundary equations."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
data=json.loads((rec/'P3-JOIN-R36-ARITHMETIC-DATA.json').read_text())
def addcell(n,c,a):
 raw=plus(c,a);r=reduced(raw)
 s=f'theorem {n} : {w(c)} + {w(a)} = {w(r)} := by\n  ext <;> norm_num [word]\n'
 for z,t in zip(raw,r):
  if z!=t:s+=f"  · exact (ZMod.intCast_eq_intCast_iff' ({z}) {t} {p}).mpr (by norm_num)\n"
 return s,r
mods=[]
for j,d in enumerate(data[:10]):
 stem=d['name'];cs=d['coefficients'];acc=zero;results={len(cs):zero}
 s=f'import AspisPinnedArithmetic{stem}\nimport AspisPinnedBoundaryCertificates\n'+head
 for i in reversed(range(len(cs))):
  text,acc=addcell(stem+f'Add{i:02}',cs[i],acc);s+=text;results[i]=acc
 text,r=addcell(stem+'BoundaryCell',cs[0],acc);s+=text
 expected=low(155) if j==0 else tuple(data[j-1]['value']);assert r==expected
 s+='attribute [local irreducible] word\n'
 s+=f'theorem {stem}Sum{len(cs)} : {stem}Tail{len(cs)}.sum = {w(zero)} := by rw [{stem}Tail{len(cs)},List.sum_nil,word]; rfl\n'
 for i in reversed(range(len(cs))):
  s+=f'theorem {stem}Sum{i} : {stem}Tail{i}.sum = {w(results[i])} := by\n  rw [{stem}Tail{i}]\n  exact sum_step _ _ _ _ {stem}Sum{i+1} {stem}Add{i:02}\n'
 s+=f'theorem {stem}Boundary : (AspisR1.OpeningPolynomialView.polynomial {stem}Coefficients).eval 0 +\n    (AspisR1.OpeningPolynomialView.polynomial {stem}Coefficients).eval 1 = {w(expected)} := by\n'
 s+=f'  rw [polynomial_zero,polynomial_one,{stem}Spine,{stem}Sum0]\n  exact {stem}BoundaryCell\n#print axioms {stem}Boundary\n'
 m=f'AspisPinnedBoundary{stem}';mods.append(m);emit(m,s+end)
path=rec/'P3-JOIN-R36-BOUNDARY-MODULES.json';s=json.dumps(mods,indent=2)+'\n'
if check:assert path.read_text()==s
else:path.write_text(s)
print('Validated' if check else 'Generated',len(mods),'boundary modules')
