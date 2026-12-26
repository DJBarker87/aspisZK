"""Prepare sources in an unused build directory, with no copied object caches."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
dest = Path(sys.argv[1])
dest.mkdir(exist_ok=False)
src = dest/'src'
src.mkdir()
for p in here.glob('*.lean'):
    shutil.copyfile(p,src/p.name)
old = (here.parent/'keytree13/Identity13.lean').read_text()
assert hashlib.sha256(old.encode()).hexdigest() == 'ed9db8fcbd49c181ec7981325866edf3cf5b90d24bb401d6c15183ab9af11efd'
# The lemmas depend only on the probability library and the key tree definitions.
s = old.replace('import RealWalletCoupling10\nimport Tree13\n',
                  'import B12P16SimOracle\nimport keysproof.KeyTreeModel\n')
(src/'Identity13.lean').write_text(s)
for p in [here/'one.sh', here/'audit.py', here.parent/'auditfix/axioms-pin6.tsv']:
    shutil.copyfile(p,dest/p.name)
subprocess.run([sys.executable,'-B',str(here/'stage.py'),str(dest/'rust')],check=True)
