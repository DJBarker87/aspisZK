import AspisFinalRange
import AspisFinalDotScalar

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe.fast_pairing

abbrev FinalRaw4 := Array U64 4#usize

def finalDotRawUpdate (d : canonical.Dot) (raw : FinalRaw4) (j : Usize) : canonical.Dot :=
  ⟨d.sums.set j (U64.wrapping_add (d.sums.val.getD j.val 0#u64)
    (finalDotFold (raw.val.getD j.val 0#u64)))⟩

/-- Exact one-cell source execution, on arbitrary raw u64 data. -/
theorem final_dot_raw_step (d : canonical.Dot) (raw : FinalRaw4)
    (it : core.ops.range.Range Usize) (he : it.end = 4#usize) (hj : it.start.val < 4) :
    ∃ it', canonical.Dot.push_loop.body raw it d =
        Result.ok (ControlFlow.cont (it',finalDotRawUpdate d raw it.start)) ∧
      it'.start.val = it.start.val+1 ∧ it'.end = 4#usize := by
  obtain ⟨it',hi,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hj)
  refine ⟨it',?_,hs,he'.trans he⟩
  simp [canonical.Dot.push_loop.body,hi,Array.index_usize,bind_lift,
    finalDotRawUpdate,finalDotFold,core.num.U64.wrapping_add,U64.wrapping_add,Array.update,Aeneas.Std.Array.set,List.getD,hj]

/-- Exact private loop before arithmetic interpretation; each coordinate is
updated once. No arithmetic bound or product-value equality is assumed. -/
theorem final_dot_raw_loop (d : canonical.Dot) (raw : FinalRaw4)
    (it : core.ops.range.Range Usize) (he : it.end = 4#usize) (hj : it.start.val ≤ 4) :
    ∃ out, canonical.Dot.push_loop it d raw = Result.ok out ∧
      ∀ k : Fin 4, out.sums.val[k.val]'(by simp) =
        if k.val < it.start.val then d.sums.val[k.val]'(by simp)
        else U64.wrapping_add (d.sums.val[k.val]'(by simp))
          (finalDotFold (raw.val[k.val]'(by simp))) := by
  have aux (n : Nat) : ∀ (it : core.ops.range.Range Usize) (d : canonical.Dot),
      it.end = 4#usize → it.start.val+n = 4 →
      ∃ out, canonical.Dot.push_loop it d raw = Result.ok out ∧
        ∀ k : Fin 4, out.sums.val[k.val]'(by simp) =
          if k.val < it.start.val then d.sums.val[k.val]'(by simp)
          else U64.wrapping_add (d.sums.val[k.val]'(by simp))
            (finalDotFold (raw.val[k.val]'(by simp))) := by
    induction n with
    | zero =>
      intro it d he hn
      have hx := Final.range_next_none it (by simp [he]; omega)
      refine ⟨d,?_,?_⟩
      · unfold canonical.Dot.push_loop
        rw [loop]
        simp [canonical.Dot.push_loop.body,hx]
      · intro k; simp [show k.val < it.start.val by have := k.isLt; omega]
    | succ n ih =>
      intro it d he hn
      have hb : it.start.val < 4 := by omega
      obtain ⟨it',hh,hs,he'⟩ := final_dot_raw_step d raw it he hb
      obtain ⟨out,ho,eo⟩ := ih it' (finalDotRawUpdate d raw it.start) he' (by omega)
      refine ⟨out,?_,?_⟩
      · unfold canonical.Dot.push_loop at ho ⊢
        rw [loop]
        simpa only [hh,bind_ok] using ho
      · intro k
        rw [eo,hs]
        by_cases hk : k.val = it.start.val
        · simp [hk,finalDotRawUpdate,Array.set_val_eq,List.getD,hb]
        · have hl : (k.val < it.start.val+1) ↔ k.val < it.start.val := by omega
          simp [finalDotRawUpdate,Array.set_val_eq,hl,hk,Ne.symm hk,List.getD,k.isLt]
  exact aux (4-it.start.val) it d he (by omega)

#print axioms final_dot_raw_step
#print axioms final_dot_raw_loop
end AspisRefine
