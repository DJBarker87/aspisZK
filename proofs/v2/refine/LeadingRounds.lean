import ExternalRound
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

open V2.Sound.IOP.Payment

theorem leading_rounds (linear : Linear24) (packing : Packing24)
    (s u : State24) (z flipped : Vector24)
    (hs : Represents24 s z) (hu : Represents24 u flipped) :
    ∃ out, eval_leading_24_f s u = Result.ok out ∧
      Represents6 out (full 1 (full 0 (external fun i => if i < 14 then z i + flipped i else z i))) := by
  obtain ⟨a,ea,ca,ra⟩ := leading_rate s u hs.1 hu.1
  have rate : Represents24 a (fun i => if i < 14 then z i + flipped i else z i) :=
    ⟨ca,fun j => by rw [ra,hs.2,hu.2]⟩
  obtain ⟨b,eb,cb⟩ := linear _ _ rate
  obtain ⟨c,ec,cc,rc⟩ := leading_first b cb.1
  obtain ⟨h0,h1,_⟩ := initial_table
  let v := external fun i => if i < 14 then z i + flipped i else z i
  have first : Represents24 c (fun i => (v i + extRC 0 i)^5) := by
    refine ⟨cc,fun j => ?_⟩
    rw [rc,lead24,cb.2,constant_value h0]
  obtain ⟨d,ed,cd⟩ := linear _ _ first
  obtain ⟨e,ee,ce,re⟩ := leading_second d cd.1
  have second : Represents24 e (fun i => (full 0 v i + extRC 1 i)^5) := by
    refine ⟨ce,fun j => ?_⟩
    rw [re,lead24,cd.2,constant_value h1]
    rfl
  obtain ⟨out,t,et,ct,_⟩ := packed_linear linear packing second
  exact ⟨out,by simp only [eval_leading_24_f,ea,eb,ec,ed,ee,et,bind_ok,Aeneas.Std.uncurry],ct⟩

#print axioms leading_rounds
end
end V2.Refine
