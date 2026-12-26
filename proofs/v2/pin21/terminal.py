"""Extract the joined handler conditions and the exact records used in settlement."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
v = p.parent
handlers = (v / "funds5/Handlers.lean").read_text()
physical = (v / "funds5/Physical.lean").read_text()
decode = (v / "funds5/Decode.lean").read_text()
text = (p / "terminal.lean.in").read_text()
mapped = decode[decode.index("theorem mapped_ok "):decode.index("private theorem pair_capacity_24_spec")]
read = physical[physical.index("  unfold decode_and_validate_inputs_w24 at h"):physical.index("  rw [borrowed_bytes matchAll row hm hdata hs0] at hdec")]
read = read.replace("tryValue ", "creditTry ").replace("rejectValue ", "creditReject ")
inv = handlers[handlers.index("  unfold process_pair_forest_terminal_w24 at h"):handlers.index("  exact ⟨bytes,n,req,master,lane,native")]
inv = inv.replace("  takeCall h withdrawal hw", """  takeCall h expiry hexp
  takeCall h endSlot hend
  split at h
  · rejectPair h
  rename_i live
  takeCall h withdrawal hw""")
inv = inv.replace("  split at h\n  · rejectPair h\n  takeTry h afterState", """  split at h
  · rejectPair h
  rename_i matched
  takeTry h afterState""")
for op in ("takeCall", "takeTryPair", "takeTry", "rejectPair"):
    read = read.replace(op + " ", "pin7" + op + " ")
    inv = inv.replace(op + " ", "pin7" + op + " ")
text = text.replace("-- MAPPED", mapped).replace("-- READ", read).replace("-- CALLS", inv)
head, rest = text.split("def Verified ")
out = Path(sys.argv[1])
out.with_name("Inputs7.lean").write_text(head + """#print axioms master_read
#print axioms selection
end V2.Pin7.Terminal
""")
out.write_text(head[:head.index("theorem mapped_ok")].replace("import Legs7\nimport Registry7", "import Inputs7")
               + head[head.index("variable {p"):head.index("theorem master_read")]
               + "def Verified " + rest.replace("#print axioms master_read\n#print axioms selection\n", ""))
