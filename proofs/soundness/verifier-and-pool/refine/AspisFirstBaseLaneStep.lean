import AspisFirstBaseWords
import AspisFirstBaseKLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- One whole actual base_query lane. The scan derives the four canonical
word bounds; each of the sixteen product/addition sites uses the row proof. -/
theorem first_base_lane_step (q : Array U8 480#usize) (l : Array U64 16#usize)
    (acc : Array U64 416#usize) (lane e : Usize) (n : Nat)
    (hi : lane.val < e.val) (he : e.val ≤ 26) (hn : n < 3)
    (scan : FirstBaseScan q) (hl : ∀ b c : Fin 4, (firstBaseLimb l b c).val < P)
    (ha : ∀ b c : Fin 4, (firstBaseAt acc ⟨lane.val,by omega⟩ b c).val ≤
      10737418238+n*4611686018427387900) :
    ∃ next out, next.val = lane.val+1 ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1.body q l ⟨lane,e⟩ acc =
        Result.ok (.cont (⟨next,e⟩,out)) ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt acc a b c).val+
        if a.val = lane.val then firstBaseContribution l (firstBaseLaneSigned q a) b c else 0) ∧
      ∀ b c : Fin 4, (firstBaseAt out ⟨lane.val,by omega⟩ b c).val ≤
        10737418238+(n+1)*4611686018427387900 := by
  have h26 : lane.val < 26 := by omega
  let a : Fin 26 := ⟨lane.val,h26⟩
  let signed := firstBaseLaneSigned q a
  obtain ⟨out,hloop,changed,bounded⟩ := first_base_k_refines acc l signed lane n h26 hn hl
    (first_base_lane_signed_bound q scan a) ha
  obtain ⟨next,en,ht⟩ := usize_range_next_lt lane e hi
  obtain ⟨r0,r1,r2,r3⟩ := first_base_lane_reads q lane h26
  refine ⟨next,out,en,?_,?_,bounded⟩
  · dsimp only [signed,firstBaseLaneSigned,firstBaseSigned,a] at hloop
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1.body
    simp! only [ht,bind_ok,bind_lift,r0,r1,r2,r3,first_base_fold_call,hloop]
  · intro b c d
    have h := changed b c d
    by_cases hb : b.val = lane.val
    · have hba : b = a := Fin.ext hb
      subst b
      simpa only [signed,if_pos rfl,ite_true] using h
    · simpa only [if_neg hb] using h

#print axioms first_base_lane_step
end AspisRefine
