"""Bounded opening-boundary arithmetic, with symbolic inverse-four theorem."""
from pathlib import Path
exec(Path('docs/research/future-version/refine/P3-JOIN-R36-ARITHMETIC.py').read_text().split('specs=[]')[0])
data=json.loads((rec/'P3-JOIN-R36-ARITHMETIC-DATA.json').read_text())
def addcell(n,a,b):
 raw=plus(a,b);r=reduced(raw);s=f'theorem {n} : {w(a)} + {w(b)} = {w(r)} := by\n  ext <;> norm_num [word]\n'
 for z,t in zip(raw,r):
  if z!=t:s+=f"  · exact (ZMod.intCast_eq_intCast_iff' ({z}) {t} {p}).mpr (by norm_num)\n"
 return s,r
q=(pow(4,-1,p),)+(0,)*7
s='import AspisPinnedOpeningBoundaryCertificates\nimport AspisPinnedFinalInitial\n'+head
s+='open AspisR1\n'
# One multiplication is a c+x*a cell, with a symbolic zero-add simplification.
t,r=cell('FourQuarterCell',zero,(4,)+(0,)*7,q);assert r==one
t=t.split(' := by')[0]+''' := by
  ext <;> first
    | (change (0 : M31Exact) = 0; rfl)
    | (change (4 : M31Exact) * 536870912 = 1; norm_num; exact (ZMod.intCast_eq_intCast_iff' (2147483648) 1 2147483647).mpr (by norm_num))
'''
s+=t
s+=f'''theorem QuarterValue : (RoundPairing.quarter : WideExact) = {w(q)} := by
  unfold RoundPairing.quarter
  apply inverse_of_product_one
  have h := FourQuarterCell
  rw [show {w(zero)} = (0 : WideExact) from rfl,zero_add,
    show {w(one)} = (1 : WideExact) from rfl] at h
  exact h
'''
for i,d in enumerate(data[10:]):
 t,r=addcell(f'Opening{i}BoundaryCell',d['coefficients'][0],d['coefficients'][4]);s+=t
 s+=f'''theorem Opening{i}BoundaryValue : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening{i}Coefficients) = {w(r)} := by
  rw [opening_boundary]
  exact Opening{i}BoundaryCell
'''
 if i==1:
  prev=tuple(data[10]['value']);t,qr=cell('OpeningBoundaryQuarterCell',zero,q,prev);s+=t;assert qr==r
  s+=f'''theorem OpeningBoundaryJoin : TwoRoundComparison.boundary
    (OpeningPolynomialView.polynomial Opening1Coefficients) = RoundPairing.quarter *
      (OpeningPolynomialView.polynomial Opening0Coefficients).eval Opening0Point := by
  rw [Opening1BoundaryValue,Opening0Polynomial,QuarterValue]
  have h := OpeningBoundaryQuarterCell
  rw [show {w(zero)} = (0 : WideExact) from rfl,zero_add] at h
  exact h.symm
'''
s+='''theorem FinalClaimSFromOpening :
    (OpeningPolynomialView.polynomial Opening1Coefficients).eval Opening1Point = FinalClaimS :=
  Opening1Polynomial
#print axioms QuarterValue
#print axioms Opening0BoundaryValue
#print axioms Opening1BoundaryValue
#print axioms OpeningBoundaryJoin
#print axioms FinalClaimSFromOpening
'''
emit('AspisPinnedOpeningBoundaryArithmetic',s+end)
print('Validated' if check else 'Generated','opening boundary arithmetic')
