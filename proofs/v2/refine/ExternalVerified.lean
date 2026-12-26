import MixFinish
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

open V2.Sound.IOP.Payment

theorem eval_full_refines
    (s : State24) (z l : Vector24) (a b c : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 1) (vb : absF b = l 9) (vc : absF c = l 10) :
    ∃ out, eval_full_24_f s (Array.make 3#usize [a,b,c]) = Result.ok out ∧
      Represents6 out (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)) :=
  full_rounds Mixing.linear packing_groups s z l a b c hs ha hb hc va vb vc

theorem eval_leading_refines
    (s u : State24) (z flipped : Vector24)
    (hs : Represents24 s z) (hu : Represents24 u flipped) :
    ∃ out, eval_leading_24_f s u = Result.ok out ∧
      Represents6 out (full 1 (full 0 (external fun i => if i < 14 then z i + flipped i else z i))) :=
  leading_rounds Mixing.linear packing_groups s u z flipped hs hu

#print axioms eval_full_refines
#print axioms eval_leading_refines
end
end V2.Refine
