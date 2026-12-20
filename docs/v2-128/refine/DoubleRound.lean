import InternalWeights
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem eval_double_refines (s : State24) (z l : Vector24) (a b c : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 6) (vb : absF b = l 7) (vc : absF c = l 8) :
    ∃ out, eval_double_24_f s (Array.make 3#usize [a,b,c]) = Result.ok out ∧
      Represents6 out (twoRounds (doubleRC l) z) := by
  obtain ⟨k,e0,c0,v0⟩ := double_weight a b c l ha hb hc va vb vc 0 (by decide)
  obtain ⟨m,e1,c1,v1⟩ := double_weight a b c l ha hb hc va vb vc 1 (by decide)
  obtain ⟨_,_,_,t,ea,eb,ec,ed,ht⟩ := internal_round s z _ k _ _ hs (hs.1 0) c0 (hs.2 0) v0
  obtain ⟨_,_,_,u,ef,eg,eh,ei,hu⟩ := internal_round t _ _ m _ _ ht (ht.1 0) c1 (ht.2 0) v1
  obtain ⟨out,run,ok⟩ := packing_groups u _ hu
  refine ⟨out,?_,ok⟩
  simp only [Nat.reduceAdd] at e0 e1
  simp only [eval_double_24_f,bind_lift,bind_ok,
      rc24_assert 16#usize (by decide),rc24_read 16#usize (by decide),
      rc24_assert 17#usize (by decide),rc24_read 17#usize (by decide),
      rc24_assert 18#usize (by decide),rc24_read 18#usize (by decide),
      rc24_assert 19#usize (by decide),rc24_read 19#usize (by decide),
      rc24_assert 20#usize (by decide),rc24_read 20#usize (by decide),
      rc24_assert 21#usize (by decide),rc24_read 21#usize (by decide),
      UScalar.ofNatCore_val_eq,e0,e1,read_first,ea,eb,ec,ed,ef,eg,eh,ei]
  exact run

#print axioms eval_double_refines
end
end V2.Refine
