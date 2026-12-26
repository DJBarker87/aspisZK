"""Split the finite opening and initial claim calculations at row boundaries."""
from data import audit, emit, HEAD, END

rd = audit.rd


def mixture(f, cells):
    z = rd.g_of_f(cells[0])
    for c, v in zip(f["coins"]["affineBatch"], cells[1:], strict=True):
        z = rd.g_add(z, rd.g_mul_f(v, c))
    return z


def summands(f, data):
    powers = audit.powers(rd.f_mul, rd.F1, f["coins"]["residual"], 21)
    left, right = [], []
    add, sub, mul = rd.g_add, rd.g_sub, rd.g_mul_m
    for q, row, lanes, geom in zip(powers, data, f["fold_lanes"], f["geom_data"], strict=True):
        x, y, lx, ly, z = geom["hints"]
        a, b, c, d = row
        cols = [add(add(a, b), add(c, d)), mul(y, sub(sub(a, b), sub(c, d))),
                mul(x, sub(add(a, b), add(c, d))), mul(x*y, add(sub(a, b), sub(c, d)))]
        a, b, c, d = lanes
        e, g = mul(lx, sub(a, b)), mul(ly, sub(d, c))
        terms = [add(add(a, b), add(c, d)), add(e, g),
                 mul(z, sub(add(a, b), add(c, d))), mul(z, sub(e, g)),
                 mul(4, lanes[geom["lane"]])]
        left.append([rd.g_mul_f(q, mul(rd.INV4,t)) for t in cols])
        right.append([rd.g_mul_f(q, mul(rd.INV4,t)) for t in terms])
    return left, right


def evaluate(name, column, fn, rules, target, field):
    code = [f"private def {name} (i : Fin 21) : {field}Nat := ([\n  " +
            ",\n  ".join(map(str, column)) + f"][i.val]?).getD {field.lower()}Zero"]
    for i in range(21):
        code.append(f"""private theorem {name}_{i} : ({fn}) {i} = {name} {i} := by
  simp only [{rules}]
  decide +kernel""")
    code.append(f"private theorem {name}_eq : ({fn}) = {name} := by\n  funext i\n  fin_cases i")
    code.extend(f"  · exact {name}_{i}" for i in range(21))
    code.append(f"""private theorem {name}_total : {target} := by
  change Num.sum{field} ({fn}) = _
  rw [{name}_eq]
  decide +kernel""")
    return code


def source():
    f = audit.fixture()
    data = [[mixture(f, cells) for cells in lanes] for lanes in f["lane_cols"]]
    header = HEAD.replace("open V2.Sound.RO.Exchange hiding bytes", "open V2.Sound.IOP\nopen V2.Sound.RO.Exchange hiding bytes")
    yield "Mix14", "import Batch14" + header + """
def mixed (i : Fin 21) (l : Lane) : GNat := (([
  """ + ",\n  ".join(map(str, data)) + """][i.val]?).getD [])[l.val]?.getD gZero
""" + END
    imports = ["import Powers14"]
    for start in range(0, 21, 3):
        name = f"Mix14_{start}"
        imports.append("import " + name)
        lines = ["import Mix14" + header]
        for i in range(start, start+3):
            lines.extend(f"private theorem cell_{i}_{l} : rowMix {i} {l} = mixed {i} {l} := by decide +kernel"
                         for l in range(4))
            lines.append(f"theorem mixed_{i} (l : Lane) : rowMix {i} l = mixed {i} l := by\n  fin_cases l")
            lines.extend(f"  · exact cell_{i}_{l}" for l in range(4))
            lines.append(f"#print axioms mixed_{i}")
        yield name, "\n".join(lines) + END
    lines = ["\n".join(imports) + header, """theorem mixtures : rowMix = mixed := by
  funext i
  fin_cases i"""]
    lines.extend(f"  · exact funext mixed_{i}" for i in range(21))
    left, right = summands(f,data)
    for k in range(4):
        fn = f"fun i : Fin 21 => gMulF (scale i {k}) (had {k} (mixed i 0) (mixed i 1) (mixed i 2) (mixed i 3))"
        lines.extend(evaluate(f"col{k}",[v[k] for v in left],fn,"scale,powers",
                              f"column mixed {k} = Poly.limbs Poly.a{k}", "G"))
    lines.append("""theorem joint : joint_base_g openings9 batch Poly.proj.circle = .ok (.Ok Poly.merged) := by
  apply joint_of_columns
  rw [mixtures]
  intro k
  fin_cases k
  · exact col0_total
  · exact col1_total
  · exact col2_total
  · exact col3_total

#print axioms joint""")
    yield "JointValues14", "\n".join(lines) + END

    for n, side, limb in [(0,"low","lo"), (1,"high","hi")]:
        lines = ["import FoldData14" + header]
        for k in range(5):
            lines.extend(evaluate(f"value_{limb}{k}",[v[k][n] for v in right],
                                  f"lineTerm {n} {k}",f"lineTerm,powers,half{n}",
                                  f"total {n} {k} = raw Poly.b{k}.{limb}", "F"))
        lines.append(f"""theorem {side}_ok : line_sums_half_g openings9 recorded.queries Poly.geo Geo.w
    (alloc.vec.Vec.deref Poly.proj.line) {n}#usize = .ok Poly.{side} := by
  apply half _ (by decide)
  · unfold CanonF CanonM31
    decide +kernel
  intro k
  fin_cases k""")
        lines.extend(f"  · exact value_{limb}{k}_total" for k in range(5))
        lines.append(f"#print axioms {side}_ok")
        yield f"Half14_{n}", "\n".join(lines) + END

    cols = [rd.g_eval([rd.g_of_f(v[i]) for v in f["answers"]], rd.g_of_f(f["coins"]["kappa"]))
            for i in range(30)]
    assert all(c[1] == (0,)*5 for c in cols)
    columns = [c[0] for c in cols]
    assert f["inactive_claim"] == rd.G0
    assert rd.g_mul_f(f["coins"]["kappa"], mixture(f, columns)) != rd.G0
    lines = ["import Claim14" + header,
             "def values (c : Col) : FNat := ([\n  " + ",\n  ".join(map(str, columns)) +
             "][c.val]?).getD fZero"]
    for i in range(30):
        lines.append(f"private theorem column{i} : evalColumn {i} = values {i} := by decide +kernel")
    lines.append("theorem columns : evalColumn = values := by\n  funext i\n  fin_cases i")
    lines.extend(f"  · exact column{i}" for i in range(30))
    lines.append(f"""theorem claim : gMulF (raw recorded.kappa) (affine evalColumn) = claim0 := by
  rw [columns]
  have step : affine values = {mixture(f, columns)} := by decide +kernel
  rw [step]
  decide +kernel

#print axioms claim""")
    yield "ClaimValues14", "\n".join(lines) + END


if __name__ == "__main__":
    emit(source())
