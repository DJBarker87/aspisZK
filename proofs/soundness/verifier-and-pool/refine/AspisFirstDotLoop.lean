import AspisFirstDotStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Internal prefix invariant for four independent dot sum updates. -/
def FirstDotPrefix (orig : aspis_r1_cost_probe.fast_pairing.canonical.Dot)
    (raw : Array U64 4#usize) (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot) (i : Nat) : Prop :=
  ∀ k : Fin 4, d.sums.val[k.val]'(by simp) =
    if k.val < i then firstDotRawAdd (orig.sums.val[k.val]'(by simp)) (raw.val[k.val]'(by simp))
    else orig.sums.val[k.val]'(by simp)

/-- Exact wrapping semantics on all states, before the count bound is applied. -/
theorem first_dot_raw_loop (orig d : aspis_r1_cost_probe.fast_pairing.canonical.Dot)
    (raw : Array U64 4#usize) (i : Usize) (hi : i.val ≤ 4)
    (pre : FirstDotPrefix orig raw d i.val) :
    ∃ out, aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop ⟨i,4#usize⟩ d raw = Result.ok out ∧
      ∀ k : Fin 4, out.sums.val[k.val]'(by simp) =
        firstDotRawAdd (orig.sums.val[k.val]'(by simp)) (raw.val[k.val]'(by simp)) := by
  generalize he : 4-i.val = n
  induction n generalizing i d with
  | zero =>
    have ei : i.val = 4 := by omega
    refine ⟨d,?_,?_⟩
    · unfold aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop
      rw [loop]
      simp! only [aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop.body,
        usize_range_next_ge i 4#usize (by change 4 ≤ i.val; omega),bind_ok]
    · intro k
      simpa only [ei,show k.val < 4 from k.isLt,ite_true] using pre k
  | succ n ih =>
    have hil : i.val < 4 := by omega
    obtain ⟨next,en,hstep⟩ := first_dot_raw_step raw d i 4#usize hil (by decide)
    let d1 : aspis_r1_cost_probe.fast_pairing.canonical.Dot := ⟨Aeneas.Std.Array.set d.sums i
      (firstDotRawAdd (d.sums.val[i.val]'(by simp; omega)) (raw.val[i.val]'(by simp; omega)))⟩
    have di : d.sums.val[i.val]'(by simp; omega) = orig.sums.val[i.val]'(by simp; omega) := by
      simpa only [Nat.lt_irrefl,ite_false] using pre ⟨i.val,hil⟩
    have pre1 : FirstDotPrefix orig raw d1 next.val := by
      intro k
      change (Aeneas.Std.Array.set d.sums i
        (firstDotRawAdd (d.sums.val[i.val]'(by simp; omega)) (raw.val[i.val]'(by simp; omega)))).val[k.val]'(by simp) = _
      simp only [Aeneas.Std.Array.set_val_eq,List.getElem_set,di]
      by_cases heq : i.val = k.val
      · simp (disch := omega) [heq,en]
      · rw [if_neg heq,pre k]
        by_cases hki : k.val < i.val
        · rw [if_pos hki,if_pos (by omega)]
        · rw [if_neg hki,if_neg (by omega)]
    obtain ⟨out,ho,hout⟩ := ih d1 next (by omega) pre1 (by omega)
    refine ⟨out,?_,hout⟩
    unfold aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Count-bounded actual raw update: every arithmetic site is nonwrapping.
The empty prefix and intermediate loop invariant are discharged here. -/
theorem first_dot_raw_bounded (d : aspis_r1_cost_probe.fast_pairing.canonical.Dot)
    (raw : Array U64 4#usize) (n : Nat) (hn : n < 4096)
    (hb : ∀ k : Fin 4, (d.sums.val[k.val]'(by simp)).val ≤ n*10737418238) :
    ∃ out, aspis_r1_cost_probe.fast_pairing.canonical.Dot.push_loop ⟨0#usize,4#usize⟩ d raw = Result.ok out ∧
      ∀ k : Fin 4,
        (out.sums.val[k.val]'(by simp)).val =
          (d.sums.val[k.val]'(by simp)).val+mersenneFold (raw.val[k.val]'(by simp)).val ∧
        (out.sums.val[k.val]'(by simp)).val ≤ (n+1)*10737418238 ∧
        ((out.sums.val[k.val]'(by simp)).val : M31Exact) =
          ((d.sums.val[k.val]'(by simp)).val : M31Exact)+((raw.val[k.val]'(by simp)).val : M31Exact) := by
  obtain ⟨out,ho,he⟩ := first_dot_raw_loop d d raw 0#usize (by decide) (by
    intro k
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,ite_false])
  refine ⟨out,ho,?_⟩
  intro k
  rw [he k]
  exact first_dot_add_value _ _ n hn (hb k)

#print axioms first_dot_raw_loop
#print axioms first_dot_raw_bounded
end AspisRefine
