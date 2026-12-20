import FullSecond
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

open aspis_statement.pool_v1.f5w24_poseidon aspis_statement.poseidon24

theorem add_constant (x : Quintic) (a : U32) (hx : CanonF x) (ha : CanonM31 a) :
    ∃ z, Quintic.add_m31 x a = Result.ok z ∧ CanonF z ∧
      absF z = absF x + algebraMap M F (absM31 a) := by
  obtain ⟨x0,x1,x2,x3,x4⟩ := hx
  obtain ⟨c,e⟩ := plus_ok _ _ x0 ha
  refine ⟨five (plus (limb x 0) a) (limb x 1) (limb x 2) (limb x 3) (limb x 4),
    ?_,⟨c,x1,x2,x3,x4⟩,?_⟩
  · simp only [Quintic.add_m31,idx0,idx1,idx2,idx3,idx4,bind_ok,bind_lift,plus,five]
    split <;> simp only [bind_ok]
  · rw [abs_five,e,absF,eval5,eval5,map_add]
    ring

theorem leading_rate (s u : State24) (hs : valid24 s) (hu : valid24 u) :
    ∃ y, eval_leading_24_f_loop0 u s 0#usize = Result.ok y ∧ valid24 y ∧
      ∀ j, absF (laneAt y j) = if j.val < 14 then
        absF (laneAt s j) + absF (laneAt u j) else absF (laneAt s j) := by
  have h : applies24 (eval_leading_24_f_loop0.body u)
      (fun j x => x + absF (laneAt u j)) 14#usize := by
    constructor
    · intro t i ht hi
      have lt : i.val < 24 := lt_trans (show i.val < 14 from hi) (by decide)
      let k : Fin 24 := ⟨i.val,lt⟩
      obtain ⟨z,ez,cz,rz⟩ := f_add _ _ (ht k) (hu k)
      refine lane_update (f := fun j x => x + absF (laneAt u j)) ht lt z cz rz ?_
      intro y ey
      unfold k at ez
      simp only [eval_leading_24_f_loop0.body,POSEIDON24_RATE,hi,↓reduceIte,
        lane_read _ _ lt,ez,ey,bind_ok,bind_lift]
    · intro t i hi
      simp only [eval_leading_24_f_loop0.body,POSEIDON24_RATE,hi,↓reduceIte]
  obtain ⟨y,ey,cy,ry⟩ := lane_loop h s hs 0#usize
  refine ⟨y,ey,cy,?_⟩
  intro j
  specialize ry j
  simp only [UScalar.ofNatCore_val_eq,Nat.zero_le,true_and] at ry
  exact ry

#print axioms add_constant
#print axioms leading_rate
end
end V2.Refine
