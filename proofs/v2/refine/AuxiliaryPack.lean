import DoubleRound
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24
open V2.Sound.IOP.Payment Mixing


theorem pack_auxiliary (a b c : Quintic) (v : Vector24)
    (ca : CanonF a) (cb : CanonF b) (cc : CanonF c)
    (e0 : absF a = v 0) (e1 : absF b = v 1) (e2 : absF c = v 2) (e3 : v 3 = 0) :
    ∃ q, pack_base4 (Array.to_slice (Array.make 4#usize [a,b,c,Quintic.ZERO])) = Result.ok q ∧
      CanonF q ∧ absF q = pack v 0 := by
  have cz : CanonF Quintic.ZERO := by
    rw [Quintic.ZERO]
    unfold CanonF CanonM31
    decide
  let u := Array.to_slice (Array.make 4#usize [a,b,c,Quintic.ZERO])
  obtain ⟨q,eq,cq,rq⟩ := pack_four u a b c Quintic.ZERO rfl rfl rfl rfl ca cb cc cz
  refine ⟨q,eq,cq,?_⟩
  simp only [rq,abs_zero,e0,e1,e2,IOP.Payment.pack,Fin.sum_univ_four]
  simp [e3]

theorem subtract_first {s : State24} {z : Vector24} (hs : Represents24 s z)
    {x : Quintic} {u : F} (cx : CanonF x) (rx : absF x = u) :
    ∃ q, Quintic.sub x (laneAt s 0) = Result.ok q ∧ CanonF q ∧ absF q = u - z 0 := by
  obtain ⟨q,eq,cq,rq⟩ := f_sub _ _ cx (hs.1 0)
  exact ⟨q,eq,cq,by rw [rq,rx,hs.2]; rfl⟩

#print axioms pack_auxiliary
#print axioms subtract_first
end
end V2.Refine
