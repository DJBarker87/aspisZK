"""Prove successful balancing for each field by induction on the remaining rows."""
from pathlib import Path
import argparse


def arithmetic(op):
    out = [f"""theorem m31_{op} (x y : M31) : ∃ z, M31.{op} x y = Result.ok z := by
  unfold M31.{op}
  simp only [bind_lift]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
"""]
    for name, base, a, b in [('CM31','m31','a','b'),('QM31','cm31','c0','c1')]:
        out.append(f"""theorem {name.lower()}_{op} (x y : {name}) : ∃ z, {name}.{op} x y = Result.ok z := by
  obtain ⟨_,e⟩ := {base}_{op} x.{a} y.{a}
  obtain ⟨_,f⟩ := {base}_{op} x.{b} y.{b}
  unfold {name}.{op}
  rw [e,bind_ok,f,bind_ok]
  exact ⟨_,rfl⟩
""")
    return "\n".join(out)


induction = """
theorem step_KIND (v : Slice TYPE) (d i : Usize) (b : Bool) (x : TYPE)
    (hi : i.val < v.val.length) :
    ∃ y, inactive_KIND_sum_except_step x b i d v = Result.ok y := by
  unfold inactive_KIND_sum_except_step
  split
  · exact ⟨_,rfl⟩
  split
  · have he : Slice.index_usize v i = Result.ok (v.val[i.val]'hi) := by
      simp [Slice.index_usize,List.getElem?_eq_getElem hi]
    rw [he,bind_ok]
    exact KIND_add _ _
  · exact ⟨_,rfl⟩

theorem sum_KIND (v : Slice TYPE) (a : Flags) (d : Usize) (len : v.val.length = 1024)
    (n : ℕ) (i : Usize) (x : TYPE) (bound : i.val + n = 1024) :
    ∃ y, inactive_KIND_sum_except_loop v a d x i = Result.ok y := by
  unfold inactive_KIND_sum_except_loop
  induction n generalizing i x with
  | zero =>
    rw [loop]
    dsimp only [inactive_KIND_sum_except_loop.body]
    rw [trace_rows,bind_ok,ite_eq_right (show ¬ i < 1024#usize from (by change ¬ i.val < 1024; omega)),bind_ok]
    exact ⟨_,rfl⟩
  | succ n ih =>
    have hi : i.val < 1024 := by omega
    have hi' := inc i (by omega)
    obtain ⟨y,hy⟩ := step_KIND v d i (a.val[i.val]'(by rw [a.property]; exact hi)) x (by omega)
    rw [loop]
    dsimp only [inactive_KIND_sum_except_loop.body]
    rw [trace_rows,bind_ok,ite_eq_left (show i < 1024#usize from hi),flag a i hi,bind_ok,
        hy,bind_ok,bind_lift,bind_ok,← trace_rows]
    exact ih (i.wrapping_add 1#usize) y (by omega)

theorem balance_KIND (v : Slice TYPE) {a : Flags} {d : Usize} (h : Inactive a d)
    (len : v.val.length = 1024) :
    ∃ w, balance_KIND_copy_inactive v d a = Result.ok (.Ok (),w) := by
  have hl : Slice.len v = 1024#usize := UScalar.val_eq_imp _ _ len
  obtain ⟨x,hx⟩ := sum_KIND v a d len 1024 0#usize TYPE.ZERO rfl
  obtain ⟨y,hy⟩ := KIND_sub TYPE.ZERO x
  obtain ⟨w,hw,_⟩ := slice_update_ok v d y (by rw [len]; exact h.2)
  refine ⟨w,?_⟩
  unfold balance_KIND_copy_inactive inactive_KIND_sum_except
  rw [trace_rows,bind_ok,hl,ite_eq_right (by decide),h.1,bind_ok,ite_eq_right (by decide),
      hx,bind_ok,hy,bind_ok,hw,bind_ok]

#print axioms balance_KIND
"""

def source():
    header = """import Fill8
namespace V2.Prover8.Fill
open Aeneas Aeneas.Std AspisV2Prover V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4
open aspis_prover.state_only_hiding aspis_core.field
noncomputable section
set_option maxHeartbeats 600000
"""
    out = [header,arithmetic("add"),arithmetic("sub")]
    for k in ['m31','qm31']:
        out.append(induction.replace("KIND",k).replace("TYPE",k.upper()))
    return "\n".join(out)+"\nend\nend V2.Prover8.Fill\n"


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("output", type=Path)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    data = source()
    if args.check:
        if data != args.output.read_text():
            raise SystemExit("balance source differs")
    else:
        args.output.write_text(data)
