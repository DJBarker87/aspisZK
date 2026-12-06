import AspisFirstBaseLaneStep

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

def FirstBaseLanePrefix (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (q : Array U8 480#usize) (i : Nat) : Prop :=
  ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt acc a b c).val = (firstBaseAt orig a b c).val+
    if a.val < i then firstBaseContribution l (firstBaseLaneSigned q a) b c else 0

theorem first_base_lane_loop (orig acc : Array U64 416#usize) (l : Array U64 16#usize)
    (q : Array U8 480#usize) (i : Usize) (n : Nat)
    (hi : i.val ≤ 26) (hn : n < 3) (scan : FirstBaseScan q)
    (hl : ∀ b c : Fin 4, (firstBaseLimb l b c).val < P)
    (ha : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt orig a b c).val ≤
      10737418238+n*4611686018427387900)
    (pre : FirstBaseLanePrefix orig acc l q i.val) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1
      ⟨i,26#usize⟩ acc q l = Result.ok out ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt orig a b c).val+
        firstBaseContribution l (firstBaseLaneSigned q a) b c := by
  generalize he : 26-i.val = r
  induction r generalizing acc i with
  | zero =>
    have ei : i.val = 26 := by omega
    refine ⟨acc,?_,?_⟩
    · unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1
      rw [loop]
      simp! only [aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1.body,
        usize_range_next_ge i 26#usize (by change 26 ≤ i.val; omega),bind_ok]
    · intro a b c
      simpa only [ei,show a.val < 26 from a.isLt,ite_true] using pre a b c
  | succ r ih =>
    have hil : i.val < 26 := by omega
    have same (b c : Fin 4) : (firstBaseAt acc ⟨i.val,hil⟩ b c).val =
        (firstBaseAt orig ⟨i.val,hil⟩ b c).val := by
      simpa only [Nat.lt_irrefl,ite_false,Nat.add_zero] using pre ⟨i.val,hil⟩ b c
    obtain ⟨next,out,en,hstep,changed,bounded⟩ := first_base_lane_step q l acc i 26#usize n
      hil (by decide) hn scan hl (by intro b c; rw [same b c]; exact ha ⟨i.val,hil⟩ b c)
    have pre1 : FirstBaseLanePrefix orig out l q next.val := by
      intro a b c
      rw [changed a b c,pre a b c]
      by_cases ea : a.val = i.val
      · have h0 : ¬a.val < i.val := by omega
        have h1 : a.val < next.val := by omega
        simp only [if_neg h0,if_pos ea,if_pos h1,Nat.add_zero]
      · have h1 : (a.val < next.val) ↔ (a.val < i.val) := by omega
        simp only [if_neg ea,h1,Nat.add_zero]
    obtain ⟨result,ho,hresult⟩ := ih out next (by omega) pre1 (by omega)
    refine ⟨result,?_,hresult⟩
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1 at ho ⊢
    rw [loop]
    simpa only [hstep,bind_ok] using ho

/-- Complete actual 26-lane loop. Every coordinate is updated once. -/
theorem first_base_lanes_refines (orig : Array U64 416#usize) (l : Array U64 16#usize)
    (q : Array U8 480#usize) (n : Nat) (hn : n < 3) (scan : FirstBaseScan q)
    (hl : ∀ b c : Fin 4, (firstBaseLimb l b c).val < P)
    (ha : ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt orig a b c).val ≤
      10737418238+n*4611686018427387900) :
    ∃ out, aspis_r1_cost_probe.verifier.candidate.one_tx.base_query_loop1
      ⟨0#usize,26#usize⟩ orig q l = Result.ok out ∧
      (∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val = (firstBaseAt orig a b c).val+
        firstBaseContribution l (firstBaseLaneSigned q a) b c) ∧
      ∀ a : Fin 26, ∀ b c : Fin 4, (firstBaseAt out a b c).val ≤
        10737418238+(n+1)*4611686018427387900 := by
  obtain ⟨out,ho,he⟩ := first_base_lane_loop orig orig l q 0#usize n (by decide) hn scan hl ha (by
    intro a b c
    simp only [UScalar.ofNatCore_val_eq,Nat.not_lt_zero,ite_false,Nat.add_zero])
  refine ⟨out,ho,he,?_⟩
  intro a b c
  rw [he a b c]
  exact (first_lazy_three_bound (firstBaseLimb l b c).val ((firstBaseLaneSigned q a).val[b.val]'(by simp)).val
    (firstBaseAt orig a b c).val n (hl b c) (first_base_lane_signed_bound q scan a b) hn (ha a b c)).2.2

#print axioms first_base_lane_loop
#print axioms first_base_lanes_refines
end AspisRefine
