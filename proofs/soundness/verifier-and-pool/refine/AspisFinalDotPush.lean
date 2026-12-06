import AspisFinalDotRawLoop
import AspisCanonicalQRawRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing

noncomputable def finalRawWord (raw : FinalRaw4) : QM31Exact :=
  ⟨⟨((raw.val[0]'(by simp)).val : M31Exact),((raw.val[1]'(by simp)).val : M31Exact)⟩,
   ⟨((raw.val[2]'(by simp)).val : M31Exact),((raw.val[3]'(by simp)).val : M31Exact)⟩⟩

def finalQ (x : aspis_core.field.QM31) : canonical.Q :=
  Array.make 4#usize [x.c0.a,x.c0.b,x.c1.a,x.c1.b]

/-- Interprets the exact four-cell loop after discharging both scalar additions. -/
theorem final_dot_raw_refines (d : canonical.Dot) (raw : FinalRaw4)
    (n : Nat) (hn : n < 4096) (hb : finalDotBound d n) :
    ∃ out, canonical.Dot.push_loop ⟨0#usize,4#usize⟩ d raw = Result.ok out ∧
      finalDotBound out (n+1) ∧ finalAbsDot out = finalAbsDot d+finalRawWord raw := by
  obtain ⟨out,ho,eo⟩ := final_dot_raw_loop d raw ⟨0#usize,4#usize⟩ rfl (by simp)
  have eout (k : Fin 4) : out.sums.val[k.val]'(by simp) =
      U64.wrapping_add (d.sums.val[k.val]'(by simp)) (finalDotFold (raw.val[k.val]'(by simp))) := by
    simpa using eo k
  have hc (k : Fin 4) := final_dot_add (d.sums.val[k.val]'(by simp))
    (raw.val[k.val]'(by simp)) n hn (hb k)
  have ec (k : Fin 4) : ((out.sums.val[k.val]'(by simp)).val : M31Exact) =
      ((d.sums.val[k.val]'(by simp)).val : M31Exact)+((raw.val[k.val]'(by simp)).val : M31Exact) := by
    rw [eout]; exact (hc k).2.2
  refine ⟨out,ho,?_,?_⟩
  · intro k; rw [eout]; exact (hc k).2.1
  · ext <;> first | exact ec 0 | exact ec 1 | exact ec 2 | exact ec 3

/-- The actual private product accumulator, using P0-ABS's raw-kernel
refinement. Its count bound will be supplied by each enclosing public type. -/
theorem final_dot_push_refines (d : canonical.Dot) (x y : aspis_core.field.QM31)
    (n : Nat) (hn : n < 4096) (hb : finalDotBound d n)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ out, canonical.Dot.push d (finalQ x) (finalQ y) = Result.ok out ∧
      finalDotBound out (n+1) ∧ finalAbsDot out = finalAbsDot d+absQM31 x*absQM31 y := by
  obtain ⟨a,b,c,e,hr,er⟩ := canonical_q_raw_refines x y hx hy
  obtain ⟨out,ho,bo,eo⟩ := final_dot_raw_refines d (Array.make 4#usize [a,b,c,e]) n hn hb
  refine ⟨out,?_,bo,?_⟩
  · simpa only [canonical.Dot.push,finalQ,hr,bind_ok] using ho
  · rw [eo]
    have he : finalRawWord (Array.make 4#usize [a,b,c,e]) = absQM31 x*absQM31 y := by
      simpa [finalRawWord] using er
    rw [he]

#print axioms final_dot_raw_refines
#print axioms final_dot_push_refines
end AspisRefine
