import AspisFinalMessageStep

set_option maxHeartbeats 600000
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_r1_cost_probe.fast_pairing
open aspis_r1_cost_probe.verifier.candidate.one_tx
open scoped BigOperators

/-- Arbitrary bounded initial state; the abstract initial value is read from
its raw sums, not assumed equal to a requested scalar product. -/
theorem final_message_loop_refines (bytes : Slice U8) (eq : FinalEqTable)
    (it : core.ops.range.Range Usize) (d : EbyKDot) (f : Nat → AspisWideTower.WideExact)
    (he : it.end = 64#usize) (hi : it.start.val ≤ 64)
    (bd : finalEDotBound d) (count : d.count.val = it.start.val)
    (ceq : ∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val))
    (hf : ∀ j, it.start.val ≤ j → j < 64 → AspisR1.FoldedLeafCodec.decodeWide
      (codecModelBytes (finalMessageCell bytes j)) = some (f j)) :
    ∃ z, final_message_at_loop it bytes eq d = Result.ok (.Ok z) ∧ CanonE z ∧
      absE z = finalAbsEDot d + ∑ j ∈ Finset.Ico it.start.val 64, f j *
        algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (finalEqAt eq j)) := by
  have aux (n : Nat) : ∀ (it : core.ops.range.Range Usize) (d : EbyKDot),
      it.end = 64#usize → it.start.val+n = 64 → finalEDotBound d → d.count.val = it.start.val →
      (∀ j, it.start.val ≤ j → j < 64 → AspisR1.FoldedLeafCodec.decodeWide
        (codecModelBytes (finalMessageCell bytes j)) = some (f j)) →
      ∃ z, final_message_at_loop it bytes eq d = Result.ok (.Ok z) ∧ CanonE z ∧
        absE z = finalAbsEDot d + ∑ j ∈ Finset.Ico it.start.val 64, f j *
          algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (finalEqAt eq j)) := by
    induction n with
    | zero =>
      intro it d he hn bd count hf
      obtain ⟨z,hz,cz,ez⟩ := final_eby_finish_refines d bd
      have hstart : it.start.val = 64 := by omega
      have hx := Final.range_next_none it (by simp [he]; omega)
      refine ⟨z,?_,cz,?_⟩
      · unfold final_message_at_loop
        rw [loop]
        simp [final_message_at_loop.body,hx,hz]
      · simpa [hstart] using ez
    | succ n ih =>
      intro it d he hn bd count hf
      have hj : it.start.val < 64 := by omega
      obtain ⟨it',d',hh,hs,he',bd',count',ed⟩ := final_message_step bytes eq it d (f it.start.val)
        he hj bd count ceq (hf _ (by omega) hj)
      obtain ⟨out,ho,co,eo⟩ := ih it' d' he' (by omega) bd' count'
        (by intro j h0 h1; exact hf j (by omega) h1)
      refine ⟨out,?_,co,?_⟩
      · unfold final_message_at_loop at ho ⊢
        rw [loop]
        simpa only [hh,bind_ok] using ho
      · rw [ed,hs] at eo
        rw [Finset.sum_eq_sum_Ico_succ_bot hj]
        simpa only [add_assoc] using eo
  exact aux (64-it.start.val) it d he (by omega) bd count hf

/-- Any invalid or missing cell aborts. Earlier invalid cells may abort first;
no clean Parse branch can occur with canonical scalars and a fresh 64-term budget. -/
theorem final_message_loop_invalid (bytes : Slice U8) (eq : FinalEqTable)
    (it : core.ops.range.Range Usize) (d : EbyKDot) (bad : Nat)
    (he : it.end = 64#usize) (hi : it.start.val ≤ bad) (hb : bad < 64)
    (bd : finalEDotBound d) (count : d.count.val = it.start.val)
    (ceq : ∀ k : Fin 64, CanonQM31 (finalEqAt eq k.val))
    (hbad : AspisR1.FoldedLeafCodec.decodeWide (codecModelBytes (finalMessageCell bytes bad)) = none) :
    final_message_at_loop it bytes eq d = Result.fail .panic := by
  have aux (n : Nat) : ∀ (it : core.ops.range.Range Usize) (d : EbyKDot),
      it.end = 64#usize → it.start.val+n = 64 → it.start.val ≤ bad →
      finalEDotBound d → d.count.val = it.start.val →
      final_message_at_loop it bytes eq d = Result.fail .panic := by
    induction n with
    | zero => intro it d he hn hi bd count; omega
    | succ n ih =>
      intro it d he hn hi bd count
      have hj : it.start.val < 64 := by omega
      obtain ⟨it',hx,hs,he'⟩ := Final.range_next_some it (by simpa [he] using hj)
      cases hv : AspisR1.FoldedLeafCodec.decodeWide
          (codecModelBytes (finalMessageCell bytes it.start.val)) with
      | none =>
        have hfield := final_message_field_invalid bytes it.start hj hv
        unfold final_message_at_loop
        rw [loop]
        simp [final_message_at_loop.body,hx,hfield]
      | some v =>
        have hne : it.start.val ≠ bad := by intro e; rw [e,hbad] at hv; contradiction
        obtain ⟨it1,d1,hh,hs1,he1,bd1,count1,ed⟩ := final_message_step bytes eq it d v he hj bd count ceq hv
        have ho := ih it1 d1 he1 (by omega) (by omega) bd1 count1
        unfold final_message_at_loop at ho ⊢
        rw [loop]
        simpa only [hh,bind_ok] using ho
  exact aux (64-it.start.val) it d he (by omega) hi bd count

#print axioms final_message_loop_refines
#print axioms final_message_loop_invalid
end AspisRefine
