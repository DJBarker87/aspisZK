"""Specialise the existing failure monitor to the staged PIN-5 privacy namespace."""
from pathlib import Path

v2 = Path(__file__).resolve().parents[1]
src = Path("src")
text = (v2 / "multirho/Aborts.lean").read_text()
for old, new in [
    ("import RunningPrivacy", "import Priv3.RunningPrivacy"),
    ("import Priv.P12.Result", "import Priv3.Priv.P12.Result"),
    ("ZK", "ZK3"), ("MultiRho", "MultiRho3"), ("ProverRefine2", "Helper3"),
]:
    text = text.replace(old, new)
(src / "Monitor.lean").write_text(text)

# PROVER9 refers to a private declaration by module name. Here the root is src.
for package, modules in [
    (7, ["Contracts7"]), (8, ["Contracts8"]),
    (9, ["Contracts9", "Generalise9", "Trees9", "Opening9", "Attempt9"]),
    (10, ["Boundary10"]), (11, ["Contracts11"]),
]:
    for name in modules:
        file = name + ".lean"
        text = (v2 / f"prover{package}" / file).read_text()
        if name == "Opening9":
            text = text.replace("`src.MultiproofRefine", "`MultiproofRefine")
        (src / file).write_text(text)

# Keep the original monitor, including RefinesUntilFailure. Generalise its
# running part for the extra permutation of the free trace coordinates.
monitor = (src / "Monitor.lean").read_text()
head = monitor[:monitor.index("/-- The simulator")]
body = monitor[monitor.index("abbrev SourceCoins"):monitor.index("theorem sourcePrivacy")]
for name in ["SourceCoins", "checkedRun", "RefinesUntilFailure", "monitoredRuns"]:
    body = body.replace(name + " e ", name + "For π e ").replace(" " + name + " ", " " + name + "For ")
header = head[head.index("noncomputable section"):].replace(
    "(e : Fin orderF", "(π : Equiv.Perm Observer.Expansion) (e : Fin orderF")
(src / "MonitorFor.lean").write_text("import Monitor\n" + header + """
variable (family : I → PublicPayment) (t : Client I V n r)
  (w : ∀ i, Online.Witness (statement (family i)))
""" + body.replace("traceOrder", "π") + """
#print axioms monitoredRunsFor
end V2.MultiRho3
""")
