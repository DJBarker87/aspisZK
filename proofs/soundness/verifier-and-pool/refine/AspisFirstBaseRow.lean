import AspisFirstBaseRowLoop

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def firstBaseContribution (l : Array U64 16#usize) (signed : Array U64 4#usize) (k j : Fin 4) : Nat :=
  (firstBaseLimb l k j).val*(signed.val[k.val]'(by simp)).val

/-- Complete inner four-limb update, from the empty visited prefix. The
only accumulator bounds concern the row actually read by this call. -/
theorem first_base_row_refines (orig : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane k : Usize) (n : Nat)
    (hlane : lane.val < 26) (hk : k.val < 4) (hn : n < 3)
    (hl : ∀ c : Fin 4, (firstBaseLimb l ⟨k.val,hk⟩ c).val < P)
    (hs : (signed.val[k.val]'(by simpa using hk)).val ≤ 2147483650)
    (ha : ∀ c : Fin 4, (firstBaseAt orig ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c).val ≤
      10737418238+n*4611686018427387900) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0_loop0
      ⟨0#usize,4#usize⟩ orig l signed (Usize.wrapping_mul 16#usize lane) k = Result.ok out ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt orig a b c).val+
        if a.val = lane.val ∧ b.val = k.val then firstBaseContribution l signed b c else 0) ∧
      ∀ c : Fin 4, (firstBaseAt out ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c).val ≤
        10737418238+(n+1)*4611686018427387900 := by
  obtain ⟨out,ho,he⟩ := first_base_row_loop orig orig l signed lane k 0#usize n hlane hk (by decide)
    hn hl hs ha (by intro a b c; simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,and_false,ite_false])
  refine ⟨out,ho,?_,?_⟩
  · intro a b c
    rw [he a b c]
    by_cases h : a.val = lane.val ∧ b.val = k.val
    · rw [if_pos h,if_pos h]
      have ea : a = ⟨lane.val,hlane⟩ := Fin.ext h.1
      have eb : b = ⟨k.val,hk⟩ := Fin.ext h.2
      subst a; subst b
      exact (first_base_add_refines l signed ⟨k.val,hk⟩ c
        (firstBaseAt orig ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c) n hn (hl c) hs (ha c)).1
    · rw [if_neg h,if_neg h,Nat.add_zero]
  · intro c
    rw [he ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c,if_pos ⟨rfl,rfl⟩]
    exact (first_base_add_refines l signed ⟨k.val,hk⟩ c
      (firstBaseAt orig ⟨lane.val,hlane⟩ ⟨k.val,hk⟩ c) n hn (hl c) hs (ha c)).2.1

#print axioms first_base_row_refines
end AspisRefine
