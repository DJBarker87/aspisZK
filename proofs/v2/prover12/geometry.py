"""Specialise the PIN-5 domain calculation to checking each supplied inverse."""
import argparse
from pathlib import Path


def generate(src):
    wire = (src / "WireAssemblyPart1.lean").read_text()
    check = (src / "CheckedGeometry.lean").read_text()
    chunks = (src / "ExactChunks.lean").read_text()
    leaf = (src / "LeafBytes.lean").read_text()
    steps = []
    for k, (d, h) in enumerate(zip(("pt.x", "pt.y", "lx", "ly", "z"),
                                    ("hpt_x", "hpt_y", "hlx_c", "hly_c", "hz_c"))):
        steps.append(f"""  obtain ⟨s{k},es{k},v{k}⟩ := slice_index_range_u8_ok row {4*k}#usize {4*k+4}#usize
    (by decide) (by rw [rlen]; decide)
  obtain ⟨x{k},ex{k},cx{k},ax{k}⟩ := accepted {d} {h} (hd{k} ▸ V2.Sound.Geom.run_divisor_ne_zero li {k}) s{k}
    (by rw [v{k},List.length_take,List.length_drop,rlen]; decide) (by
      rw [hd{k},v{k},bytes,List.map_take,List.map_drop,← bytes,rbytes]
      exact cut (fun j : Fin 5 => le32 ((Exchange.Strict.Run.divisor li j)⁻¹).val) 4
        (fun _ => rfl) {k})""")
    return """import Hint12
namespace V2.Prover12.Geo
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO
open V2.Sound.RO.Exchange hiding bytes
open V2.Sound.RO.Exchange.Strict.Sequential
open V2.ProverRefine2
open V2.ProverRefine3 hiding fibre_index_new_ok
open V2.ProverRefine4 V2.ZK3.Honest.Trial
open aspis_core.field f5w24_one_tx alloc.vec
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

def enumChunks (xs : List (Slice U8)) (rem : Slice U8) (i : Usize) :
    core.iter.adapters.enumerate.Enumerate (core.slice.iter.ChunksExact U8) :=
  { iter := ⟨xs,rem⟩, count := i }

""" + chunks[chunks.index("theorem exact_chunks"):chunks.index("#print axioms")] + \
        leaf[leaf.index("theorem usize_add_result"):leaf.index("theorem usize_mul_result")] + \
        wire[wire.index("private theorem slice_index_range_u8_ok"):wire.index("private theorem slice_index_range_to")] + \
        wire[wire.index("private lemma zk3_mul_eq"):wire.index("/-- **Headline `geometry_row")] + """
abbrev InvRow := Array M31 5#usize

def rowOK (li : Line₁) (r : InvRow) :=
  ∀ k : Fin 5, ∃ u, r.val[k.val]? = some u ∧ CanonM31 u ∧
    absM31 u = (Exchange.Strict.Run.divisor li k)⁻¹

theorem step (queries : Array U32 21#usize) (q : U32) (li : Line₁)
    (hli : (Exchange.line li).val = q.val)
    (row : Slice U8) (xs : List (Slice U8)) (rem : Slice U8)
    (idx : Usize) (hi : idx.val < 21) (hq : Array.index_usize queries idx = Result.ok q)
    (inverses : Vec InvRow) (line_z : Vec M31)
    (hilen : inverses.val.length = idx.val) (hzlen : line_z.val.length = idx.val)
    (rlen : row.val.length = 20) (rbytes : bytes row.val = rowAt li) :
    ∃ (invRow : InvRow) (lz : M31) (inv1 : Vec InvRow) (lz1 : Vec M31),
      checked_geometry_f5_loop.body queries (enumChunks (row :: xs) rem idx) inverses line_z =
        Result.ok (ControlFlow.cont (enumChunks xs rem (Usize.wrapping_add idx 1#usize), inv1, lz1)) ∧
      inv1.val = inverses.val ++ [invRow] ∧ lz1.val = line_z.val ++ [lz] ∧
      rowOK li invRow ∧ CanonM31 lz ∧ absM31 lz = replayLineZ q.val := by
""" + wire[wire.index("  have hq_lt :", wire.index("theorem geometry_row_refines")):
           wire.index("  obtain ⟨x0, hx0_ok", wire.index("theorem geometry_row_refines"))] + \
        "\n".join(steps) + """
  obtain ⟨inv1,einv1,vinv1⟩ := vec_push_ok' inverses (Array.make 5#usize [x0,x1,x2,x3,x4]) (by omega)
  obtain ⟨lz1,elz1,vlz1⟩ := vec_push_ok' line_z z (by omega)
  have nxt := usize_add_wrap_eq idx 1#usize (by simp; omega)
""" + check[check.index("  have next_it :"):check.index("  simp only [checked_geometry_f5_loop.body")].replace(
        "(next_val idx 21#usize hi).symm", "nxt.symm") + """
  refine ⟨_,z,inv1,lz1,?_,vinv1,vlz1,?_,hz_c,?_⟩
  · simp only [checked_geometry_f5_loop.body, next_it, Aeneas.Std.uncurry, bind_ok, hq, bind_lift,
      show UScalar.cast .Usize q = u from rfl, hfi0, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch, hpt_ok, hdiv_ok,
      show Usize.wrapping_mul i 4#usize = i1 from rfl, hfi1, hlx_ok,
      show Usize.wrapping_add i1 3#usize = i3 from rfl,hfi2,hly_ok,hm_ok,hm1_ok,hz_ok,
      es0,es1,es2,es3,es4,ex0,ex1,ex2,ex3,ex4,einv1,elz1]
  · intro k
    fin_cases k
""" + "".join(f"    · exact ⟨x{k},rfl,cx{k},by rw [ax{k},hd{k}]; rfl⟩\n" for k in range(5)) + """
  · rw [hz_a,hm1_a,hm_a,show absM31 M31.ONE = 1 by rw [M31.ONE]; rfl,
      hlx_a,hi1,Nat.mul_comm 4,replayLineZ]
    ring

#print axioms step
end
end V2.Prover12.Geo
"""


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("src", type=Path)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    file = args.src / "Step12.lean"
    data = generate(args.src)
    if args.check:
        if file.read_text() != data:
            raise ValueError(file.name)
    else:
        file.write_text(data)
