"""Reuse the handler inversions and retain the master bytes at each write."""
from pathlib import Path
import sys

v = Path(__file__).resolve().parent.parent
rows = (v / "funds2/RuntimeRows24.lean").read_text()
outer = (v / "funds5/Outer.lean").read_text()
handlers = (v / "funds5/Handlers.lean").read_text()


def block(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i)]


header = """import Vault7
import Master7

noncomputable section
namespace V2.Pin7.Writes
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool AspisV2Pool.pair_forest_w24
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option autoImplicit false

"""
header += block(rows, "theorem std_bind_eq_ok_iff", "theorem usize_add_eq_ok")
header += block(rows, "theorem try_branch_ok", "#print axioms")
header += block(outer, "abbrev AI", "theorem deposit_calls")
header += block(handlers, 'macro "rejectPair', "open aspis_statement")

# In both handlers map_err changes the error type after encoding.
mapped = """unfold core.result.Result.map_err at him
  rcases enc with raw | bad
  case Err =>
    rw [result_bind_eq_ok_iff] at him
    obtain ⟨_,_,hf⟩ := him
    cases Result.ok_injective hf
  cases core.result.Result.Ok.inj (Result.ok_injective him)
  have hb := Master.encode_bump he
"""
init = block(outer, "theorem finalize_calls", "theorem initialize_calls")
init = init.replace("finalize_calls", "initial_master").replace("InitialWrites a", """∃ plan created image lanes,
      plan_initialize_accounts_24 p a mint native vault rent = .ok (.Ok plan) ∧
      create_initialize_accounts_24 rt p a plan mint native vault payer sys rent () =
        .ok (.Ok created, ()) ∧
      image.val[50]? = some plan.vault_authority_bump ∧
      write_initialize_accounts_24 a created image lanes = .ok (.Ok ())""")
init = init.replace("∃ plan created image lanes,", "∃ plan created, ∃ (image : Array U8 384#usize), ∃ lanes,")
init = init.replace("takeTry h image hi\n", "takeTry h image him\n    " + mapped.replace("\n", "\n  ").rstrip() + "\n")
init = init.replace("⟨c, image, alloc.vec.Vec.deref lanes, ?_⟩",
                    "⟨pl, c, image, alloc.vec.Vec.deref lanes, plan, hc, hb, ?_⟩")
ck = block(handlers, "theorem checkpoint_calls", "def TerminalCalls")
ck = ck.replace("checkpoint_calls", "checkpoint_master").replace("∃ m c len bytes masterImage ref back s master lanes, ∃ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),",
    "∃ m c len bytes, ∃ (image : Array U8 384#usize), ∃ ref back s master,")
ck = ck[:ck.index("      core.slice.index")] + """      (∃ next seqs, encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true
          next_checkpoint_sequence := next
          last_checkpoint_lane_sequences := seqs } = .ok (.Ok image)) ∧
      write_checkpoint_accounts_24 c m len bytes image = .ok (.Ok ()) := by
""" + ck[ck.index("  unfold process_pair"):]
ck = ck.replace("  takeCall h fresh hf", "  " + mapped + "  takeCall h fresh hf")
ck = ck.replace("""⟨m,c,len,bytes,image,ref,back,s,_,lanes,
      ⟨key,_,_,root,seqs,bump⟩,hm,hc,hd,hdata,hdecoded,hl,hr8,rfl,hbytes,?_⟩""",
    """⟨m,c,len,bytes,image,ref,back,s,_,hm,hc,hd,hdata,hdecoded,⟨_,_,he⟩,?_⟩""")
ck = ck.replace("  have hb := Master.encode_bump he\n", "")
for tok in ("takeCall", "takeTry", "takePair", "finishPair", "rejectPair"):
    header, init, ck = (x.replace(tok, "pin7" + tok) for x in (header, init, ck))
Path(sys.argv[1]).write_text(header + init + ck + """#print axioms initial_master
#print axioms checkpoint_master
end V2.Pin7.Writes
""")
