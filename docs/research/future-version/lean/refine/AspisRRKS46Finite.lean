import AspisRRKS44Bound
import AspisRRKS43Gate

set_option autoImplicit false
namespace AspisRR.RoundKS46
open Aeneas Aeneas.Std AspisX1 Lean.Order Aeneas.Data.Coinductive

inductive Execution (indices : Slice U32) : Bool → Usize → List Usize → Bool → Prop
  | done (b last : Bool) (i : Usize)
      (step : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices b i = .ok (.done last)) :
      Execution indices b i [] last
  | cont (b b' last : Bool) (i j : Usize) (rest : List Usize)
      (step : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices b i = .ok (.cont (b', j)))
      (tail : Execution indices b' j rest last) :
      Execution indices b i (i :: rest) last

unseal Result in
 theorem successful_admissible {α : Type} (P : α → Prop) :
    admissible (fun m : Result α => ∀ y, m = .ok y → P y) := by
  intro c hc hall y hy
  exact hall _ (ITree.csup_ret_mem hc hy) y rfl

theorem loop_execution (indices : Slice U32) (b : Bool) (i : Usize)
    (last : Bool)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged_loop indices b i = .ok last) :
    ∃ reads, Execution indices b i reads last := by
  have hgen : ∀ x : Bool × Usize, ∀ last,
      loop (fun x => aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices x.1 x.2) x = .ok last →
      ∃ reads, Execution indices x.1 x.2 reads last := by
    apply loop.fixpoint_induct
      (motive := fun f => ∀ x : Bool × Usize, ∀ last, f x = .ok last →
        ∃ reads, Execution indices x.1 x.2 reads last)
    · apply admissible_pi
      intro x
      exact admissible_apply (fun (_ : Bool × Usize) (m : Result Bool) => ∀ last, m = .ok last → ∃ reads, Execution indices x.1 x.2 reads last) x (successful_admissible _)
    · intro f ih x last h
      cases x with
      | mk b i =>
        simp only at h
        cases hs : aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body indices b i with
        | div => simp [hs] at h
        | vis e k => simp [hs] at h
        | ret flow =>
          cases flow with
          | done v =>
            simp [hs] at h
            subst v
            exact ⟨[], .done b last i hs⟩
          | cont x =>
            cases x with
            | mk b' j =>
              simp [hs] at h
              obtain ⟨reads, tail⟩ := ih (b', j) last h
              exact ⟨i :: reads, .cont b b' last i j reads hs tail⟩
  exact hgen (b, i) last h

theorem execution_true (indices : Slice U32) (b : Bool) (i : Usize)
    (reads : List Usize) (last : Bool) (h : Execution indices b i reads last)
    (hlast : last = true) :
    b = true ∧ ∀ k ∈ reads,
      ∃ a c, Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val := by
  induction h with
  | done b last i step =>
    subst last
    have hb : b = true := by
      unfold aspis_r1_cost_probe.multiproof.well_formed_merged_loop.body at step
      by_cases hi : i < Slice.len indices
      · simp only [if_pos hi] at step
        cases b with
        | false => simp [lift] at step
        | true => rfl
      · simpa [hi] using step
    exact ⟨hb, by simp⟩
  | cont b b' last i j rest step tail ih =>
    obtain ⟨hb', hall⟩ := ih hlast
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

theorem gate_execution (indices : Slice U32)
    (h : aspis_r1_cost_probe.multiproof.well_formed_merged indices = .ok true) :
    ∃ first reads, Slice.index_usize indices 0#usize = .ok first ∧
      first.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val ∧
      Execution indices true 1#usize reads true ∧
      ∀ k ∈ reads, ∃ a c,
        Slice.index_usize indices (Usize.wrapping_sub k 1#usize) = .ok a ∧
        Slice.index_usize indices k = .ok c ∧ a.val < c.val ∧
        c.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val := by
  obtain ⟨first, hf, hl⟩ := AspisRR.RoundKS43.gate_exposes_loop indices h
  obtain ⟨reads, he⟩ := loop_execution indices _ 1#usize true hl
  obtain ⟨hb, ha⟩ := execution_true indices _ 1#usize reads true he rfl
  have hbound : first.val < (U32.wrapping_shl 1#u32 aspis_r1_cost_probe.multiproof.LEAF_BITS).val := by
    simpa using hb
  simp only [hb] at he
  exact ⟨first, reads, hf, hbound, he, ha⟩

#print axioms gate_execution
#print axioms execution_true
#print axioms successful_admissible
#print axioms loop_execution
end AspisRR.RoundKS46
