"""Retarget the existing permutation proofs to the balanced imports."""
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1])
out.mkdir(exist_ok=True)


def stage(source, old, new):
    path = here.parent / (source + ".lean")
    code = path.read_text()
    assert code.count(old) == 1
    (out/path.name).write_text(code.replace(old,new))


stage("coupling3/MaskRoute","import Priv3.RunningPrivacy","import Model12")
stage("coupling3/MaskOrder","import MaskRoute","import MaskRoute")
stage("coupling7/FieldOrder","import Monitor7","import Seed")
stage("coupling7/FieldValues","import FieldOrder","import FieldOrder")
for name in ("Campaign15","Bound15"):
    code = (here.parent/"coupling15"/(name+".lean")).read_text()
    code = code.replace("import Campaign15","import OrderedCampaign15")
    code = "import FieldValues\n"+code.replace("V2.Coupling.Fifteen","V2.Coupling.Fifteen.Ordered")
    code = code.replace("traceOrder","R3.FieldOrder.layout")
    (out/("Ordered"+name+".lean")).write_text(code)
for path in here.glob("*.lean"):
    (out/path.name).write_bytes(path.read_bytes())
