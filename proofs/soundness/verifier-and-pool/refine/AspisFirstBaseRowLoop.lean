import AspisFirstBaseIndex
import AspisFirstBaseUpdate

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstBaseRowPrefix (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane k : Usize) (j : Nat) : Prop :=
  ∀ a : Fin 26, ∀ b c : Fin 4, firstBaseAt acc a b c =
    if a.val = lane.val ∧ b.val = k.val ∧ c.val < j then
      firstBaseAdd l signed b c (firstBaseAt orig a b c) else firstBaseAt orig a b c

/-- Four scalar updates, with each not-yet-visited cell proved unchanged.
The count bound therefore applies to the original value at every update. -/
theorem first_base_row_loop (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane k j : Usize) (n : Nat)
    (hlane : lane.val < 26) (hk : k.val < 4) (hj : j.val ≤ 4) (hn : n < 3)
    (hl : ∀ c : Fin 4, (firstBaseLimb l ⟨k.val,hk⟩ c).val < P)
    (hs : (signed.val[k.val]'(by simpa using hk)).val ≤ 2147483650)
    (ha : ∀ c : Fin 4, (firstBaseAt orig ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c).val ≤
      10737418238+n*4611686018427387900)
    (pre : FirstBaseRowPrefix orig acc l signed lane k j.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0
      ⟨j,4#usize⟩ acc l signed (Usize.wrapping_mul 16#usize lane) k = Result.ok out ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, firstBaseAt out a b c =
        if a.val = lane.val ∧ b.val = k.val then
          firstBaseAdd l signed b c (firstBaseAt orig a b c) else firstBaseAt orig a b c := by
  generalize he : 4-j.val = r
  induction r generalizing acc j with
  | zero =>
    have ej : j.val = 4 := by omega
    refine ⟨acc,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0.body,
        usize_range_next_ge j 4#usize (by change 4 ≤ j.val; omega),bind_ok]
    · intro a b c
      simpa only [ej,show c.val < 4 from c.isLt,and_true] using pre a b c
  | succ r ih =>
    have hjl : j.val < 4 := by omega
    let aa : Fin 26 := ⟨lane.val,hlane⟩
    let bb : Fin 4 := ⟨k.val,hk⟩
    let cc : Fin 4 := ⟨j.val,hjl⟩
    have same : firstBaseAt acc aa bb cc = firstBaseAt orig aa bb cc := by
      simpa only [aa,bb,cc,Nat.lt_irrefl,and_false,ite_false] using pre aa bb cc
    have hb : (acc.val[16*lane.val+4*k.val+j.val]'(by simp; omega)).val ≤
        10737418238+n*4611686018427387900 := by
      change (firstBaseAt acc aa bb cc).val ≤ _
      rw [same]
      exact ha cc
    obtain ⟨next,en,hstep,haddr,hvalue,hbound⟩ := first_base_update l signed acc lane k j 4#usize n
      hlane hk hjl (by decide) hn (hl cc) hs hb
    let idx := Usize.wrapping_add (Usize.wrapping_add (Usize.wrapping_mul 16#usize lane)
      (Usize.wrapping_mul 4#usize k)) j
    let u := firstBaseAdd l signed bb cc (firstBaseAt acc aa bb cc)
    change idx.val = 16*lane.val+4*k.val+j.val at haddr
    change aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0.body
      l signed (Usize.wrapping_mul 16#usize lane) k ⟨j,4#usize⟩ acc =
      Result.ok (.cont (⟨next,4#usize⟩,Aeneas.Std.Array.set acc idx u)) at hstep
    have pre1 : FirstBaseRowPrefix orig (Aeneas.Std.Array.set acc idx u) l signed lane k next.val := by
      intro a b c
      rw [first_base_at_set,haddr]
      by_cases hit : 16*lane.val+4*k.val+j.val = firstBaseIndex a b c
      · rw [if_pos hit]
        have hh : firstBaseIndex aa bb cc = firstBaseIndex a b c := hit
        obtain ⟨ea,eb,ec⟩ := first_base_index_injective aa a bb cc b c hh
        subst a; subst b; subst c
        have hcond : aa.val = lane.val ∧ bb.val = k.val ∧ cc.val < next.val :=
          ⟨rfl,rfl,by dsimp only [cc]; omega⟩
        rw [if_pos hcond]
        change firstBaseAdd l signed bb cc (firstBaseAt acc aa bb cc) =
          firstBaseAdd l signed bb cc (firstBaseAt orig aa bb cc)
        rw [same]
      · rw [if_neg hit,pre a b c]
        have heq : (a.val = lane.val ∧ b.val = k.val ∧ c.val < next.val) ↔
            (a.val = lane.val ∧ b.val = k.val ∧ c.val < j.val) := by
          constructor
          · rintro ⟨ea,eb,ec⟩
            refine ⟨ea,eb,?_⟩
            by_contra hnot
            have ec' : c.val = j.val := by omega
            apply hit
            simp only [firstBaseIndex,ea,eb,ec']
          · rintro ⟨ea,eb,ec⟩
            exact ⟨ea,eb,by omega⟩
        simp only [heq]
    obtain ⟨out,ho,hout⟩ := ih (Aeneas.Std.Array.set acc idx u) next (by omega) pre1 (by omega)
    refine ⟨out,?_,hout⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

#print axioms first_base_row_loop
end AspisRefine
