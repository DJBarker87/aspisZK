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

namespace V2.Sound.IOP.Payment
noncomputable section
def internalRound (c : F) (z : State) (u : F) : State :=
  let y := fun i => if i = 0 then (u + c)^5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s-2*y 0 else s+2^(i-1)*y i

def fourRounds (c z : State) : State × State :=
  let u := internalRound (c 0) z (z 0)
  let v := internalRound (c 1) u (z 24)
  let w := internalRound (c 2) v (z 25)
  (internalRound (c 3) w (z 26),fun i => match i with
    | 0 => z 24-u 0
    | 1 => z 25-v 0
    | 2 => z 26-w 0
    | _ => 0)

def twoRounds (c : State) (z : State) : State :=
  let u := internalRound (c 0) z (z 0)
  internalRound (c 1) u (u 0)

end
end V2.Sound.IOP.Payment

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
