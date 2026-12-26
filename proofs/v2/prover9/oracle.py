"""Extend the initial recording to the verifier events and the encoder log."""
from hashlib import sha256
from recording import calls, emit, fixed, groups
import log


def index(k):
    return ((int.from_bytes(k[2:6],"little") << 32) +
            int.from_bytes(k[32:36],"little")) * 4096 + len(k)


def tree(xs):
    if len(xs) == 1:
        return log.word(xs[0][1])
    n = len(xs)//2
    return f"(if i < {xs[n][0]} then\n  {tree(xs[:n])} else\n  {tree(xs[n:])})"


def sources():
    tables = {}
    log.source(tables.__setitem__)
    f = log.fixture()
    assert {v[0] for v in f["merkle_qs"]} == {k for t,m in tables.items() if t != "frames" for k,d in m.values()}
    keys = calls()
    entries = dict(v for m in tables.values() for v in m.values())
    assert len(entries) == 1115
    extra = {i:(q["key"],q["digest"]) for i,q in enumerate(f["trans_qs"]) if q["key"] not in entries}
    assert len(extra) == 148
    entries.update(extra.values())
    assert all(sha256(k).digest()==v for k,v in entries.items())
    assert len(entries) == len(set(map(index,entries))) == 1263
    assert not (entries.keys() & set(keys))
    tables["rest"] = extra
    header = """namespace V2.Prover9.Events
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2
open V2.Prover8.Witness
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option exponentiation.threshold 512
"""
    end = "end\nend V2.Prover9.Events\n"
    out = ["import Recording9\nimport Log8",header,
           "def rest (k : ℕ) : Option (Bytes × Digest) :=\n  "+log.lookup("k",sorted(extra.items())).replace("unpack ","V2.Prover8.Witness.unpack "),
           "def table (i : ℕ) : Digest :=\n  "+tree(sorted((index(k),v) for k,v in entries.items()))]
    out.append("""
def index (k : Bytes) := (Payload.word k 2 * 4294967296 + Payload.word k 32) * 4096 + k.length
def early (k : Bytes) : Bool :=
  (k.length == 36 && k.head? != some 176) ||
  [69,79,135,137,138,142,182,184,280,2037,2105,2106,2109,2152].contains k.length

def combined (k : Bytes) : Block :=
  if early k then recordedOracle k else blockOfBytes (octets (table (index k)))

theorem initial : Answers combined where""")
    for name in fixed:
        out.append(f"  {name}_eq := by rw [combined,show early {name}Key = true by decide +kernel,ite_eq_left rfl]; exact consistent.{name}_eq")
    for name,i,size,width in groups:
        code = "le64" if width == 8 else "le32"
        key = f"({name}Pre ++ {code} j)"
        out.append(f"""  {name}_eq := by
    intro j hj
    have len : {key}.length = {len(keys[i])} := by rw [List.length_append]; rfl
    have hd : {key}.head? = some {keys[i][0]} := rfl
    have e : early {key} = true := by rw [early,len,hd]; decide
    rw [combined,e,ite_eq_left rfl]
    exact consistent.{name}_eq j hj""")
    out.append("""
abbrev Event := Option (Bytes × Digest)
def accepted (e : Event) : Bool :=
  match e with
  | none => false
  | some (k,d) => !early k && table (index k) == d

def AnswersEvent (O : Bytes → Block) (e : Event) : Prop :=
  ∃ k d, e = some (k,d) ∧ O k = blockOfBytes (octets d)

theorem sound {e} (h : accepted e = true) : AnswersEvent combined e := by
  rcases e with _ | ⟨k,d⟩
  · cases h
  simp only [accepted,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at h
  exact ⟨k,d,rfl,by rw [combined,h.1,h.2]; rfl⟩

#print axioms initial
#print axioms sound
""")
    yield "Table9", "\n".join(out)+end
    rows = []
    for t,m in tables.items():
        for i in range(0,len(m),40):
            ids = sorted(m)[i:i+40]
            rows.append(f"[{','.join(map(str,ids))}].map {t}")
    out = ["import Table9",header,"def events : List Event := [\n  "+",\n  ".join(rows)+"].flatten"]
    out.append("""
def Contains (O : Bytes → Block) : Prop := ∀ e ∈ events, AnswersEvent O e

theorem total : events.length = 1263 := by decide +kernel

theorem contains : Contains combined := by
  have h : events.all accepted = true := by
    simp only [events,List.flatten_cons,List.flatten_nil,List.all_append,List.all_nil,
      Bool.and_eq_true,true_and,and_true]
    repeat' first | apply And.intro | decide +kernel
  exact fun e he => sound (List.all_eq_true.mp h e he)

def tape : Tape := ⟨combined,initial⟩

#print axioms total
#print axioms contains
""")
    yield "Events9", "\n".join(out)+end


if __name__ == "__main__":
    emit(sources())
