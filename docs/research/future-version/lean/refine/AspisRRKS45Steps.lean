import AspisRRKS44Bound

set_option autoImplicit false
namespace AspisRR.RoundKS45
open Aeneas Aeneas.Std AspisX1

/-- A finite sequence of continuing body executions. -/
inductive Steps (indices : Slice U32) : Bool → Usize → List Usize → Bool → Usize → Prop
  | nil (b : Bool) (i : Usize) : Steps indices b i [] b i
  | cons (b b' last : Bool) (i j finish : Usize) (rest : List Usize)
      (step : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices b i =
        .ok (ControlFlow.cont (b', j)))
      (tail : Steps indices b' j rest last finish) :
      Steps indices b i (i :: rest) last finish

/-- Every continuing body in a finite execution ending in true reads ordered,
    bounded adjacent values. -/
theorem steps_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (finish : Usize)
    (steps : Steps indices b i reads last finish) (hfinal : last = true) :
    b = true ∧ ∀ k ∈ reads,
      ∃ a c, Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val := by
  induction steps with
  | nil => simp [hfinal]
  | @cons b b' last i j finish rest step tail ih =>
    obtain ⟨hb', hall⟩ := ih hfinal
    subst b'
    have hp := AspisRR.RoundKS44.body_true_predecessor indices b i j step
    obtain ⟨a, c, ha, hc, hac⟩ := AspisRR.RoundKS43.body_true_order indices b i j step
    obtain ⟨c', hc', hbound⟩ := AspisRR.RoundKS44.body_true_bound indices b i j step
    have eq : c = c' := Result.ok_injective (hc.symm.trans hc')
    subst c'
    refine ⟨hp.1, ?_⟩
    intro k hk
    simp only [List.mem_cons] at hk
    rcases hk with rfl | hk
    · exact ⟨a, c, ha, hc, hac, hbound⟩
    · exact hall k hk

/-- A true-ending finite execution cannot start with a false accumulator. -/
theorem steps_start_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (finish : Usize)
    (steps : Steps indices b i reads last finish) (hfinal : last = true) : b = true :=
  (steps_true indices b i reads last finish steps hfinal).1

#print axioms steps_start_true
#print axioms steps_true
end AspisRR.RoundKS45
