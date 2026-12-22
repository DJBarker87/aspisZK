"""Specialise the existing sampler inductions to a common recorded oracle."""
from recording import prior, emit

v7 = prior.parent / "prover7"


def route(src):
    return (src.replace("namespace V2.Prover8", "namespace V2.Prover9").replace("end V2.Prover8", "end V2.Prover9")
            .replace("sha256Real", "Tape.O")
            .replace("noncomputable section", "noncomputable section\nvariable [t : Tape]"))


def derivation():
    data = (v7 / "Seeds7.lean").read_text()
    data = data.replace("import Contracts7", "import Contracts9\nimport Recording9")
    data = data.replace("namespace V2.Prover7.Withdrawal", """namespace V2.Prover9
open V2.Prover7 V2.Prover7.Withdrawal""").replace("end V2.Prover7.Withdrawal", "end V2.Prover9")
    data = data.replace("(lib : Contracts pinned)", "(lib : PinnedAt Tape.O)")
    return route(data)


def statement():
    data = (prior / "Statement8.lean").read_text()
    data = data.replace("import Record8\nimport Seeds7", "import Derivation9\nopen V2.Prover8")
    data = data.replace("recorded", "publicKey")
    data = data.replace("sha256Real,public_hash", "t.answers.public_eq")
    for name in ["maskNonce", "leafSeed", "fieldEntropy"]:
        data = data.replace(f"payload_eq,sha256Real]\n  exact congrArg blockOfBytes {name}_hash",
                            f"payload_eq]\n  exact t.answers.{name}_eq")
    return route(data)


def sources():
    yield "Derivation9", derivation()
    yield "Statement9", statement()
    import fill
    import balance
    for name, dep in [("Material", "Seeds"), ("Expansion", "Material"),
                      ("Fill", "Expansion"), ("Balance", "Fill"),
                      ("Padding", "Balance"), ("Build", "Padding"), ("Geometry", "Build")]:
        if name == "Fill":
            data = fill.source()
        elif name == "Balance":
            data = balance.source()
        else:
            data = (prior / (name+"8.lean")).read_text()
        data = data.replace("import "+dep+"8", "import "+dep+"9")
        data = data.replace("import Range8", "import Draw9\nopen V2.Prover8")
        data = data.replace("expandStartBytes", "legacyFirst").replace("expandEndBytes", "legacyLast")
        if name == "Build":
            data = data.replace("import Link8\n", "")
            data = data.replace("(h : Interior) ", "")
            data = data.replace("legacy_reads h", "expansion legacy_interior")
            data = data.replace("exact for_layout h ", "exact for_layout ")
        yield name+"9", route(data)


if __name__ == "__main__":
    emit(sources())
