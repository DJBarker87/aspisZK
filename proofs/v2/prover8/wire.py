"""Check the bytes of each frame, opening, sibling level and geometry row in Lean."""
import re
from log import fixture, header, end, data, emit_file


def decode(src):
    """Read the literal lists back in the order specified by recordedProof."""
    values = {}
    for name,expr in re.findall(r"^def (\w+) : Bytes := (.*)$",src,re.M):
        if expr.startswith("List.flatten ["):
            parts = re.findall(r"unpack (\d+) (0x[0-9a-f]+)",expr)
            values[name] = b"".join(int(d,16).to_bytes(int(n),"little") for n,d in parts)
        elif expr.startswith("[") and expr.endswith("].flatten"):
            values[name] = b"".join(values[item] for item in expr[1:-9].split(","))
        else:
            values[name] = b"".join(bytes(int(item.split()[1])) if item.startswith("List.replicate ")
                                    else values[item] for item in expr.split(" ++ "))
    return values["recordedProof"]


def source():
    f = fixture()
    buf = f["proof_bytes"]
    out = ["import Log8",header]
    pos = 0

    def part(tag, expr, size):
        nonlocal pos
        b = buf[pos:pos+size]
        pos += size
        assert len(b)==size
        out.append(f"""def {tag} : Bytes := {data(b)}
theorem {tag}_eq : {expr} = {tag} := by decide +kernel
theorem {tag}_len : {tag}.length = {size} := by decide +kernel""")

    def group(tag, expr, items):
        start = pos
        defs, eqs, vals, lens = [], [], [], []
        for j,(term,size) in enumerate(items):
            name = f"{tag}Part{j}"
            part(name,term,size)
            defs.append(name)
            eqs.append(name+"_eq")
            vals.append(term)
            lens.append(name+"_len")
        size = pos-start
        if tag in ["opens","inverse"]:
            rewrite = "rw ["+("openings" if tag == "opens" else "geometries")+" log _ indices]"
        elif tag.startswith("nodes"):
            t = int(tag[-1])
            rewrite = f"rw [missing log {t} (addresses {t}) (by rw [indices]; rfl)]"
        else:
            rewrite = "unfold V2.ZK3.Campaign.Seeded.Online.Wire."+{"sumcheck":"semantic","folds":"folding","cert":"certificate"}[tag]
        out.append(f"""def {tag} : Bytes := [{','.join(defs)}].flatten
theorem {tag}_len : {tag}.length = {size} := by
  simp only [{tag},List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,
    {','.join(lens)}]
theorem {tag}_eq : {expr} = {tag} := by
  {rewrite}
  change [{','.join(vals)}].flatten = {tag}
  rw [{','.join(eqs)}]
  rfl
#print axioms {tag}_eq""")

    part("startBytes","Wire.headerBytes ++ octets (root log 0 0)",48)
    def frame(r,slot,off):
        key = f['trans_qs'][f['row_abs_idx'][r]]['key']
        return (f"Wire.frame log 0 {slot} {off}",len(key)-off)
    group("sumcheck","Wire.semantic log 0",[frame(r,1+3*r,34) for r in range(28)])
    group("folds","Wire.folding log 0",[frame(r,slot,38) for r,slot in zip(range(30,35),[133,193,196,200,204])])
    assert pos == 12952
    group("opens","(List.ofFn (Wire.opening log 0)).flatten",[(f"opening log atLine {j}",928) for j in range(21)])
    for t,tree in enumerate(f['merkle_trees']):
        levels = []
        for n in range(21):
            active = {i>>n for i in tree['locs']}
            count = len({i^1 for i in active}-active)
            levels.append((f"level log {t} (addresses {t}) {n}",count*32))
        group(f"nodes{t}",f"Wire.missing log 0 {t}",levels)
        pad = tree["cap"]*32-sum(n for _,n in levels)
        assert buf[pos:pos+pad]==bytes(pad)
        pos += pad
        out.append(f"""def area{t} : Bytes := nodes{t} ++ List.replicate {pad} 0
theorem area{t}_eq : Wire.pad log 0 {t} {tree["cap"]} = area{t} := by
  simp only [Wire.pad,nodes{t}_eq,nodes{t}_len]
  rfl
theorem area{t}_len : area{t}.length = {tree["cap"]*32} := by
  rw [area{t},List.length_append,nodes{t}_len,List.length_replicate]""")
    assert pos == 64472
    group("cert","Wire.certificate log 0",[frame(r,227+3*(r-50),38) for r in range(50,56)])
    group("inverse","(List.ofFn (Wire.hintsAt log 0)).flatten",[(f"quick (atLine {j})",20) for j in range(21)])
    assert pos == len(buf)
    out.append("""def body : Bytes := startBytes ++ sumcheck ++ folds ++ opens ++ area0 ++ area1 ++ area2
def recordedProof : Bytes := body ++ cert ++ inverse
def padded : Bytes := body ++ List.replicate 900 0

theorem body_len : body.length = 64472 := by
  simp only [body,List.length_append,startBytes_len,sumcheck_len,folds_len,opens_len,
    area0_len,area1_len,area2_len]

private theorem joined_size {a b c : Bytes}
    (ha : a.length = 64472) (hb : b.length = 480) (hc : c.length = 420) :
    (a ++ b ++ c).length = 65372 := by
  rw [List.length_append,List.length_append,ha,hb,hc]

theorem recorded_len : recordedProof.length = 65372 :=
  joined_size body_len cert_len inverse_len

theorem padded_len : padded.length = 65372 := by
  rw [padded,List.length_append,List.length_replicate,body_len]

theorem encode : Wire.encode log 0 = recordedProof := by
  rw [V2.ZK3.Campaign.Seeded.Online.Wire.encode,startBytes_eq,sumcheck_eq,folds_eq,opens_eq,area0_eq,area1_eq,area2_eq,
    cert_eq,inverse_eq]
  rfl

#print axioms encode
#print axioms recorded_len
#print axioms padded_len
""")
    src = "\n\n".join(out)+end
    if decode(src) != buf:
        raise ValueError("recordedProof literal differs from the withdrawal")
    return src

if __name__ == "__main__":
    emit_file(source())
