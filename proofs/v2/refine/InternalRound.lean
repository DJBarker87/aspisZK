import InternalLinear
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


end
end V2.Refine

-- Uses internalRound, fourRounds, twoRounds from P8/Poseidon.lean.

namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem internal_round (s : State24) (z : Vector24) (q c : Quintic) (u k : F)
    (hs : Represents24 s z) (hq : CanonF q) (hc : CanonF c)
    (eq : absF q = u) (ec : absF c = k) :
    ∃ a b t y, Quintic.add q c = Result.ok a ∧ Quintic.pow5 a = Result.ok b ∧
      Array.update s 0#usize b = Result.ok t ∧ internal_linear_lazy_24_f t = Result.ok y ∧
      Represents24 y (internalRound k z u) := by
  obtain ⟨a,ea,ca,ra⟩ := f_add q c hq hc
  obtain ⟨b,eb,cb,rb⟩ := power_five a ca
  obtain ⟨t,et,rt⟩ := lane_write s 0#usize (by decide) b
  have ht : Represents24 t (fun i => if i = 0 then (u+k)^5 else z i) := by
    constructor
    · intro j
      rw [rt]
      split
      · exact cb
      exact hs.1 j
    intro j
    rw [rt]
    simp only [UScalar.ofNatCore_val_eq, apply_ite absF,rb,ra,eq,ec,hs.2]
  obtain ⟨y,ey,ry⟩ := internal_linear _ _ ht
  exact ⟨a,b,t,y,ea,eb,et,ey,ry⟩

theorem read_first (s : State24) :
    Array.index_usize s 0#usize = Result.ok (laneAt s 0) :=
  lane_read s _ (by decide)

#print axioms internal_round
#print axioms read_first
end
end V2.Refine
