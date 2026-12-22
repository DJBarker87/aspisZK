"""Isolate the two pair-leaf calculations in add_schedule_lanes_24."""
import argparse
from hashlib import sha256
from pathlib import Path
from textwrap import indent
from terminal import part


def source(funs):
    data = funs.read_bytes()
    if sha256(data).hexdigest() != '6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8':
        raise ValueError('unexpected PIN-5 prover translation')
    raw = data.decode().split('def aspis_statement.pool_v1.f5w24_terminal.add_schedule_lanes_24\n',1)[1]
    raw = raw.split('/--',1)[0]
    i = raw.index('  let q9 ← Array.index_usize sel.high 4#usize')
    j = raw.index('  let q11 ← aspis_core.field.quintic.Quintic.add full_init_sel node_init_sel')
    k = raw.index('  let q21 ← Array.index_usize z 22#usize')
    l = raw.index('  let q24 ← Array.index_usize packed 0#usize')
    head = """import Terminal8
namespace V2.Prover8.Term
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Prover V2.Sound
open V2.ProverRefine2 V2.ProverRefine3
open aspis_core.field aspis_core.field.quintic aspis_statement.pool_v1.f5w24_terminal
open aspis_statement.pool_v1.f5w24_copy
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
"""
    init = """def leafInit {T : Type} (sel : Selectors24) (variant : Variant24)
    (p_low0 : Prepared) (full_init_sel : Quintic)
    (next : Quintic → Quintic → Prepared → Quintic → Result T) : Result T := do
"""+raw[i:j]+"  next in_leaf_init pair_leaf_init p_right out_leaf_occ\n"
    adjust = """def adjustments {T : Type} (z : Array Quintic 24#usize)
    (in_leaf_init pair_leaf_init out_leaf_occ node_init_sel : Quintic)
    (next : Quintic → Quintic → Result T) : Result T := do
"""+raw[k:l]+"  next lane22_adj lane23_tweak\n"
    grouped = "def schedule\n"+raw[:i]+"""  leafInit sel variant p_low0 full_init_sel fun in_leaf_init pair_leaf_init p_right out_leaf_occ => do
"""+indent(raw[j:k],'  ')+"""    adjustments z in_leaf_init pair_leaf_init out_leaf_occ node_init_sel fun lane22_adj lane23_tweak => do
"""+indent(raw[l:],'    ')
    end = """
theorem schedule_eq : add_schedule_lanes_24 = schedule := rfl

#print axioms prepared_mul
#print axioms schedule_eq
end
end V2.Prover8.Term
"""
    return "\n".join([head,part("PrepMultiply","theorem prepared_mul ","theorem prepared_mul_add"),
                       init,adjust,grouped,end])


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    p.add_argument("--funs", type=Path, default=Path("src/AspisV2Prover/Funs.lean"))
    args = p.parse_args()
    data = source(args.funs)
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("pair source differs")
    else:
        args.output.write_text(data)
