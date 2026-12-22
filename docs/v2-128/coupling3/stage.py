"""Specialise the local coupling lemmas to the consecutive mask schedule."""
from pathlib import Path

here = Path(__file__).resolve().parent
src = Path("src")
if src.is_symlink() or any(f.is_symlink() for f in src.glob("*.lean")):
    raise ValueError("Use a separate, unlinked PIN-5 source directory")
for file in here.glob("*.lean"):
    (src / file.name).write_bytes(file.read_bytes())

for name in ("TraceOrder5 Derivation TraceDraw Columns Attempt UniversalPrefix "
             "UniversalSeed UniversalState UniversalAttempt Join Physical UniversalJoin Pathwise").split():
    path = src / (name + ".lean")
    code = path.read_text()
    if "traceOrder" in code:
        code = "import MaskOrder\n" + code.replace("traceOrder", "aligned")
    # Keep the original monitor definitions and instantiate the generalised
    # predicate. Its expansion permutation is part of the statement.
    code = code.replace("RefinesUntilFailure e family", "RefinesUntilFailureFor sequential.perm e family")
    if name == "UniversalAttempt":
        code = "import MaskPayment\nimport ReplayGeometry\n" + code
        start = code.index("    (∀ j, index r j")
        stop = code.index("attribute [local", start)
        code = code[:start] + """    ∃ small : ∀ j, index r j < 2^21,
      Replay.Remaining (pad r size) (paddedSize r size) (block ∘ H) pub r
        (fun j => Exchange.line.symm ⟨index r j,small j⟩)

""" + code[stop:]
        code = code.replace("⟨v,run,_,inv⟩", "⟨v,_,_,inv⟩").replace(
            "ar v run", "Replay.arithmetic _ _ _ _ _ lines ord v inv ar")
        for old, new in [
            ("  Mask.available (block ∘ H) (legacySeed H P₀ s i) ∧\n", ""),
            ("Residual H s i x pub a t", "Residual H s i pub a t"),
            ("((Mask.exactSchedule _ _).mpr extra.1)", "(Mask.reached H P₀ s i e ok)"),
            ("lib extra.2", "lib extra"),
        ]:
            assert code.count(old) == 1, old
            code = code.replace(old, new)
    if name in ("UniversalJoin", "Pathwise"):
        assert code.count("Residual H s i (family j)") == 1
        code = code.replace("Residual H s i (family j)", "Residual H s i")
    if name == "Pathwise":
        code = "import RankStop\n" + code.replace("Decisions i e l result", "Guard.Branches i e l result")
        code = "import Disclose\n" + code.replace("Published H c.publicInput s i l result",
            "Publication.Before H c.publicInput s i l result")
        code = code.replace("refine ⟨?_,d,p⟩",
            "refine ⟨?_,Guard.decision i e _ _ lib d,Publication.after H c.publicInput s i _ _ p⟩")
        code = "import WalletTransition\n" + code.replace("PublicFields (family j)", "Wallet.Input (family j)")
        code = code.replace("obtain ⟨f,wf,eq,step⟩ := h", "obtain ⟨data,wf,eq,step⟩ := h\n  have f := Wallet.mappedFields data")
    path.write_text(code)
