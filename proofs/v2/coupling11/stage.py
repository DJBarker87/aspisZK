"""Recover the universal attempt lemmas alongside the COUPLING10 imports."""
from pathlib import Path
from hashlib import sha256
import os

root = Path(os.environ["THREE"]) / "src"
out = Path("src")
here = Path(__file__).resolve().parent
hashes = {s.split()[0]:s.split()[-1] for s in
          (here.parent / "coupling3/runs.tsv").read_text().splitlines()[1:]}

def read(mod):
    data = (root / (mod + ".lean")).read_bytes()
    if sha256(data).hexdigest() != hashes[mod]:
        raise ValueError(mod)
    return data.decode()

def emit(mod, data):
    with (out / (mod + ".lean")).open("x") as f:
        f.write(data)

modules = """UniversalTerminal UniversalCheckpoint UniversalPayment WalletFields WalletTransition
UniversalMask UniversalWord Window MaskCursor MaskRead UniversalSeed MaskPayment UniversalState
UniversalBase UniversalSums UniversalProject UniversalHelpers UniversalPrefix UniversalReplay
GeneralGeometry GeneralProjection ReplayGeometry UniversalFrames UniversalAttempt""".split()

# COUPLING10 imports the original traceOrder versions under the same names.
# Keep only the lemmas about the consecutive tape, in a separate namespace.
d, t, c = map(read, ("Derivation", "TraceDraw", "Columns"))
head = t[t.index("open Aeneas"):t.index("theorem taggedSalt")]
tape = (t[t.index("variable (e :"):t.index("def cells")] +
        t[t.index("theorem sequence"):t.index("#print axioms coordinate")])
tape = tape.replace("expanded", "alignedExpansion")
tape = tape.replace("have same := counterLaw", """have orig : MultiRho3.collect 8246 (cells H p s i e) = some u := h
  have same := counterLaw""").replace("fp,h,Option.map_some", "fp,orig,Option.map_some")
# The two layouts have definitionally equal noise and column tapes.
tape = tape.replace("(available H p s i e ok).2.1", """(by
    have b := (available H p s i e ok).2.1
    simp only [alignedExpansion,permSeed,aligned,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.prodCongr_apply,Prod.map] at b
    simpa only [cells,expanded,permSeed,traceOrder,Equiv.trans_apply,Equiv.apply_symm_apply,
      Equiv.prodCongr_apply,Prod.map] using b)""")
cols = c[c.index("theorem oneColumn"):c.index("#print axioms source")].replace("expanded,", "alignedExpansion,")
emit("Aligned11", """import MaskOrder
import Join
noncomputable section
namespace V2.Coupling.Aligned11
""" + head + d[d.index("theorem nonzero"):d.index("theorem rootSalt")] +
    tape + c[c.index("local instance"):c.index("variable (H :")] + cols + """
#print axioms nonzero
#print axioms sequence
#print axioms allColumns
end V2.Coupling.Aligned11
""")
for mod in modules:
    data = read(mod)
    if mod in ("UniversalState", "UniversalPrefix"):
        for name in ("nonzero", "sequence", "allColumns"):
            data = data.replace(name + " H P₀", "Aligned11." + name + " H P₀")
    if mod == "MaskPayment":
        data = "import Aligned11\n" + data.replace("Coupling.available", "Aligned11.available")
    if mod == "UniversalState":
        data = "import Aligned11\n" + data
    emit(mod, data)
print("Aligned11", *modules)

# The prover package already exports Bridge9 and Prover8.Encoding.
# Isolate the two-variant encoder and the client bridge before importing both.
base = Path(os.environ["TEN"])
ten = {s.split()[0]:s.split()[-1] for s in
       (here.parent / "coupling10/runs.tsv").read_text().splitlines()[1:]}
for name in "prior/Both8 prior/Lists8 prior/Trees8 prior/Payment8 prior/Builder8 nine/Bridge9 nine/Gap9".split():
    package, mod = name.split("/")
    data = (base / package / "src" / (mod + ".lean")).read_bytes()
    if sha256(data).hexdigest() != ten[name]:
        raise ValueError(name)
    data = data.decode().replace("Prover8.Encoding", "Prover8.EncodingBoth")
    emit("PaymentBridge11" if mod == "Bridge9" else mod,
         data.replace("import Bridge9\n", "import PaymentBridge11\n"))
