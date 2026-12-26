"""Evaluate the powers by successor equations and the folded openings one row at a time."""
from data import audit, emit, HEAD, END

rd = audit.rd
header = HEAD.replace("open V2.Sound.RO.Exchange hiding bytes", "open V2.Sound.IOP\nopen V2.Sound.RO.Exchange hiding bytes")


def cases(n, name):
    return "\n".join(f"  · exact {name}{i}" for i in range(n))


def source():
    f = audit.fixture()
    powers = audit.powers(rd.f_mul, rd.F1, f["coins"]["residual"], 21)
    lines = ["import Halves14" + header, "def rp (i : Fin 21) : FNat := ([\n  " +
             ",\n  ".join(map(str, powers)) + "][i.val]?).getD fZero",
             """private theorem advance (i j : Fin 21) (e : i.val+1 = j.val)
    (prev : rpower i = rp i)
    (h : fMul (rp i) (raw recorded.rho) = rp j) : rpower j = rp j := by
  rw [rpower,← e,fPow]
  rw [rpower] at prev
  rw [prev,h]
private theorem pow0 : rpower 0 = rp 0 := by rw [rpower,show (0:Fin 21).val = 0 from rfl,fPow]; rfl"""]
    for i in range(1,21):
        lines.append(f"private theorem pow{i} : rpower {i} = rp {i} := advance {i-1} {i} rfl pow{i-1} (by decide +kernel)")
    lines.append("theorem powers : rpower = rp := by\n  funext i\n  fin_cases i\n"+cases(21,"pow"))
    lines.append("""def halves (i : Fin 21) (l : Lane) : GNat := (([
  """ + ",\n  ".join(map(str, f["fold_lanes"])) + """][i.val]?).getD [])[l.val]?.getD gZero
def part (n : ℕ) (i : Fin 21) (l : Lane) :=
  if n = 0 then (halves i l).1 else (halves i l).2
#print axioms powers""")
    yield "Powers14","\n".join(lines) + END
    imports = []
    for start in range(0,21,3):
        name = f"FoldData14_{start}"
        imports.append("import "+name)
        lines = ["import Powers14"+header]
        for i in range(start,start+3):
            for n in range(2):
                for l in range(4):
                    lines.append(f"private theorem v{n}_{i}_{l} : foldCell {i} {l} {n} = part {n} {i} {l} := by decide +kernel")
                lines.append(f"theorem row{n}_{i} (l : Lane) : foldCell {i} l {n} = part {n} {i} l := by\n  fin_cases l\n"+
                             cases(4,f"v{n}_{i}_")+f"\n#print axioms row{n}_{i}")
        yield name, "\n".join(lines)+END
    lines = ["\n".join(imports)+header]
    for n in range(2):
        lines.append(f"theorem half{n} (i : Fin 21) (l : Lane) : foldCell i l {n} = part {n} i l := by\n  fin_cases i\n"+
                     "\n".join(f"  · exact row{n}_{i} l" for i in range(21))+f"\n#print axioms half{n}")
    yield "FoldData14","\n".join(lines)+END


if __name__ == "__main__":
    emit(source())
