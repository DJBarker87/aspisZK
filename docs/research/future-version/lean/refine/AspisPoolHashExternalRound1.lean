import AspisPoolHashExternalLinear1
import AspisPoolHashConstants1

/-! The sixteen S-box updates are a terminating loop with canonical state
as its invariant. The final phase uses the same invariant. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash1
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11
abbrev State := Array U32 16#usize
abbrev Range := core.ops.range.Range Usize

def RoundInv (n : Usize) (s : Range × State) : Prop :=
  s.1.end = n ∧ s.1.start.val ≤ n.val ∧ CanonicalWords11 s.2

@[step] theorem external_sboxes (constants : State) (iter : Range) (state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state)
    (he : iter.end = 16#usize) (hs : iter.start.val ≤ 16) :
    aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0 iter state constants
      ⦃ CanonicalWords11 ⦄ := by
  unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
  apply loop.spec_decr_nat (fun s => 16 - s.1.start.val) (RoundInv 16#usize)
    CanonicalWords11
  · rintro ⟨range, current⟩ ⟨hend,hbound,hcanon⟩
    dsimp only at hend hbound hcanon
    unfold aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0.body
    apply spec_bind (core.iter.range.IteratorRange.next_UScalar_spec
      (fun _ => rfl) (fun _ _ => rfl) range)
    rintro ⟨opt,next⟩ ⟨hnext,hendnext⟩
    have hend' : next.end = 16#usize := hendnext.trans hend
    change range.start.val ≤ 16 at hbound
    by_cases hlt : range.start.val < range.end.val
    · rw [if_pos hlt] at hnext
      rcases hnext with ⟨rfl,hstart⟩
      have hi : range.start.val < 16 := by simpa only [hend] using hlt
      dsimp only
      step*
      dsimp only [RoundInv]
      refine ⟨⟨hend',?_,by assumption⟩,?_⟩ <;> scalar_tac
    · rw [if_neg hlt] at hnext
      rcases hnext with ⟨rfl,_⟩
      dsimp only
      simpa only [spec_ok] using hcanon
  · exact ⟨he,hs,hc⟩

/-- One external round, for any canonical round-constant array. -/
theorem external_round (constants state : State)
    (cc : CanonicalWords11 constants) (hc : CanonicalWords11 state) :
    (do
      let s ← aspis_statement.poseidon2.permute_optimized_untraced_loop0_loop0
        { start := 0#usize, «end» := 16#usize } state constants
      aspis_statement.poseidon2.external_linear_lazy s) ⦃ CanonicalWords11 ⦄ := by
  step*

#print axioms external_sboxes
#print axioms external_round
end AspisRefine.PoolHash1
end
