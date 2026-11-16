import AspisFirstBaseRow

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstBaseKPrefix (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane : Usize) (k : Nat) : Prop :=
  ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt acc a b c).val = (firstBaseAt orig a b c).val+
    if a.val = lane.val ∧ b.val < k then firstBaseContribution l signed b c else 0

theorem first_base_k_loop (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane k : Usize) (n : Nat)
    (hlane : lane.val < 26) (hk : k.val ≤ 4) (hn : n < 3)
    (hl : ∀ b c : Fin 4, (firstBaseLimb l b c).val < P)
    (hs : ∀ b : Fin 4, (signed.val[b.val]'(by simp)).val ≤ 2147483650)
    (ha : ∀ b c : Fin 4, (firstBaseAt orig ⟨lane.val,hlane⟩ b c).val ≤
      10737418238+n*4611686018427387900)
    (pre : FirstBaseKPrefix orig acc l signed lane k.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0
      ⟨k,4#usize⟩ acc l signed (Usize.wrapping_mul 16#usize lane) = Result.ok out ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt orig a b c).val+
        if a.val = lane.val then firstBaseContribution l signed b c else 0 := by
  generalize he : 4-k.val = r
  induction r generalizing acc k with
  | zero =>
    have ek : k.val = 4 := by omega
    refine ⟨acc,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0.body,
        usize_range_next_ge k 4#usize (by change 4 ≤ k.val; omega),bind_ok]
    · intro a b c
      simpa only [ek,show b.val < 4 from b.isLt,and_true] using pre a b c
  | succ r ih =>
    have hkl : k.val < 4 := by omega
    let aa : Fin 26 := ⟨lane.val,hlane⟩
    let bb : Fin 4 := ⟨k.val,hkl⟩
    have same (c : Fin 4) : (firstBaseAt acc aa bb c).val = (firstBaseAt orig aa bb c).val := by
      simpa only [aa,bb,Nat.lt_irrefl,and_false,ite_false,Nat.add_zero] using pre aa bb c
    obtain ⟨out,hrow,changed,bounded⟩ := first_base_row_refines acc l signed lane k n hlane hkl hn
      (hl bb) (hs bb) (by intro c; rw [same c]; exact ha bb c)
    obtain ⟨next,en,ht⟩ := usize_range_next_lt k 4#usize hkl
    have hstep : aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0.body
        l signed (Usize.wrapping_mul 16#usize lane) ⟨k,4#usize⟩ acc = Result.ok (.cont (⟨next,4#usize⟩,out)) := by
      unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0.body
      simp! only [ht,bind_ok,hrow]
    have pre1 : FirstBaseKPrefix orig out l signed lane next.val := by
      intro a b c
      rw [changed a b c,pre a b c]
      by_cases ea : a.val = lane.val
      · by_cases eb : b.val = k.val
        · have h0 : ¬(a.val = lane.val ∧ b.val < k.val) := by omega
          have h1 : a.val = lane.val ∧ b.val = k.val := ⟨ea,eb⟩
          have h2 : a.val = lane.val ∧ b.val < next.val := ⟨ea,by omega⟩
          simp only [if_neg h0,if_pos h1,if_pos h2,Nat.add_zero]
        · have h0 : ¬(a.val = lane.val ∧ b.val = k.val) := by omega
          have h1 : (a.val = lane.val ∧ b.val < next.val) ↔ (a.val = lane.val ∧ b.val < k.val) := by omega
          simp only [if_neg h0,h1,Nat.add_zero]
      · simp only [ea,false_and,ite_false,Nat.add_zero]
    obtain ⟨result,ho,hresult⟩ := ih out next (by omega) pre1 (by omega)
    refine ⟨result,?_,hresult⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete sixteen-product lane update, with no prefix invariant assumed. -/
theorem first_base_k_refines (orig : Array U64 416#usize) (l : Array U64 16#usize)
    (signed : Array U64 4#usize) (lane : Usize) (n : Nat)
    (hlane : lane.val < 26) (hn : n < 3)
    (hl : ∀ b c : Fin 4, (firstBaseLimb l b c).val < P)
    (hs : ∀ b : Fin 4, (signed.val[b.val]'(by simp)).val ≤ 2147483650)
    (ha : ∀ b c : Fin 4, (firstBaseAt orig ⟨lane.val,hlane⟩ b c).val ≤
      10737418238+n*4611686018427387900) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1_loop0
      ⟨0#usize,4#usize⟩ orig l signed (Usize.wrapping_mul 16#usize lane) = Result.ok out ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt orig a b c).val+
        if a.val = lane.val then firstBaseContribution l signed b c else 0) ∧
      ∀ b c : Fin 4, (firstBaseAt out ⟨lane.val,hlane⟩ b c).val ≤ 10737418238+(n+1)*4611686018427387900 := by
  obtain ⟨out,ho,he⟩ := first_base_k_loop orig orig l signed lane 0#usize n hlane (by decide) hn hl hs ha (by
    intro a b c
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,and_false,ite_false,Nat.add_zero])
  refine ⟨out,ho,he,?_⟩
  intro b c
  have hc : (firstBaseAt out ⟨lane.val,hlane⟩ b c).val = (firstBaseAt orig ⟨lane.val,hlane⟩ b c).val+
      firstBaseContribution l signed b c := by simpa only [if_pos rfl,ite_true] using he ⟨lane.val,hlane⟩ b c
  rw [hc]
  exact (first_lazy_three_bound (firstBaseLimb l b c).val (signed.val[b.val]'(by simp)).val
    (firstBaseAt orig ⟨lane.val,hlane⟩ b c).val n (hl b c) (hs b) hn (ha b c)).2.2

#print axioms first_base_k_loop
#print axioms first_base_k_refines
end AspisRefine
