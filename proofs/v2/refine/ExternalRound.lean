import ExternalModel
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

open V2.Sound.IOP.Payment
abbrev Vector24 := V2.Sound.IOP.Payment.State

def Represents24 (s : State24) (v : Vector24) :=
  valid24 s ∧ ∀ j, absF (laneAt s j) = v j.val

def Represents6 (s : Array Quintic 6#usize) (v : Vector24) :=
  ∀ j : Fin 6, ∃ q, s.val[j.val]? = some q ∧ CanonF q ∧ absF q = pack v j.val

def Linear24 :=
  ∀ s v, Represents24 s v →
    ∃ u, external_linear_lazy_24_f s = Result.ok u ∧ Represents24 u (external v)

def Packing24 :=
  ∀ s v, Represents24 s v →
    ∃ a, core.array.from_fn 6#usize
      external_linear_packed_24_f.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQuintic s =
        Result.ok a ∧ Represents6 a v

theorem packed_linear (linear : Linear24) (packing : Packing24)
    {s v} (e : Represents24 s v) :
    ∃ a u, external_linear_packed_24_f s = Result.ok (a,u) ∧ Represents6 a (external v) ∧
      Represents24 u (external v) := by
  obtain ⟨u,eu,cu⟩ := linear _ _ e
  obtain ⟨a,ea,ca⟩ := packing _ _ cu
  exact ⟨a,u,by simp only [external_linear_packed_24_f,eu,ea,bind_ok],ca,cu⟩

theorem full_rounds (linear : Linear24) (packing : Packing24)
    (s : State24) (z l : Vector24) (a b c : Quintic)
    (hs : Represents24 s z) (ha : CanonF a) (hb : CanonF b) (hc : CanonF c)
    (va : absF a = l 1) (vb : absF b = l 9) (vc : absF c = l 10) :
    ∃ out, eval_full_24_f s (Array.make 3#usize [a,b,c]) = Result.ok out ∧
      Represents6 out (externalRound (fullRC l 1) (externalRound (fullRC l 0) z)) := by
  obtain ⟨u,eu,cu,ru⟩ := nonlinear_layer s a b c hs.1 ha hb hc
  obtain ⟨_,_,h2,h3⟩ := initial_table
  obtain ⟨h4,h5,h6,h7⟩ := final_table
  have first : Represents24 u (fun i => (z i + fullRC l 0 i)^5) := by
    refine ⟨cu,fun j => ?_⟩
    rw [ru,nonlinear24,shift24,hs.2,va,vb,vc,constant_value h2,constant_value h4,constant_value h6]
    simp only [fullRC,add_assoc]
  obtain ⟨v,ev,cv⟩ := linear _ _ first
  obtain ⟨w,ew,cw,rw'⟩ := full_second v a b c cv.1 ha hb hc
  have second : Represents24 w (fun i => (externalRound (fullRC l 0) z i + fullRC l 1 i)^5) := by
    refine ⟨cw,fun j => ?_⟩
    rw [rw',second24,shift24,cv.2,va,vb,vc,constant_value h3,constant_value h5,constant_value h7]
    simp only [fullRC,externalRound,add_assoc]
  obtain ⟨out,t,et,ct,_⟩ := packed_linear linear packing second
  exact ⟨out,by simp only [eval_full_24_f,eu,ev,ew,et,bind_ok,Aeneas.Std.uncurry],ct⟩

#print axioms packed_linear
#print axioms full_rounds
end
end V2.Refine
