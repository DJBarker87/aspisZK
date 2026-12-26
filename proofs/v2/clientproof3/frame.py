"""Strengthen the permutation and late-append inductions with a state frame."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
prior = here.parent/'clientproof2'
def take(folder, module, start, end):
    text = (folder/(module+'.lean')).read_text()
    return text[text.index('theorem '+start):text.index(end, text.index('theorem '+start))]

print('''import ClientFrame
noncomputable section
namespace V2.ClientProof.Construction.Framed
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
open V2.ClientProof.Matrix V2.Funds.BoundedCollision
open Perm (DigestCanonical digest24OfArray StateCanonical state24OfArray digestOfState24)
open V2.ClientProof.Interval (inc number more ended)
open IncrementalMerkleTree24 (append_one_loop)
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000
variable {before : CTrace}
''')
source = (take(prior,'WriteRows','row','#print') +
          take(prior,'WriteBlock','addRate','#print') +
          take(prior,'WriteHash','finishHash','theorem leaf') +
          take(prior,'WriteHash','nodeWrite','#print') +
          take(here,'ClientWalk','compress','def branchAt') +
          take(here,'ClientAppend','appendBoth','#print'))
source = re.sub(r'\bGood\b', 'Fixed before', source)
for old,new in [
    ('13 ≤ 1024','13 ≤ 912'),
    ('hs.1 hi','hs.1.1 hi'),
    ('⟨h,hs.2⟩','⟨⟨h,keep hv (by rw [plus (by omega)]; omega) hs.1.2⟩,hs.2⟩'),
    ('x g.1\n','x g.1.1\n'),
    ('⟨fw,g.2⟩','⟨⟨fw,keep hw (by rw [plus (by change base.val+12 ≤ 1024; omega),UScalar.ofNatCore_val_eq]; omega) g.1.2⟩,g.2⟩'),
]:
    assert old in source
    source = source.replace(old,new)
print(source)
print('''#print axioms block
#print axioms late
end V2.ClientProof.Construction.Framed''')
