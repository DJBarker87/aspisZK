import FoldPolynomial
import ReadDecic
import Quarter
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
noncomputable section
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange.Strict.Sequential

open Polynomial
local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩
open scoped Classical

theorem finish_fold (s : Slice U8) (ok : wordsOK (bytes s.val) 240)
    (t b : Decic) (ht : CanonG t) (hb : CanonG b) :
    ∃ z, finish_relation_round_g s t b = Result.ok (.Ok z) ∧ CanonG z ∧
      absG z = (foldRound (bytes s.val) (absG b)).val.eval (absG t) := by
  obtain ⟨a0,e0,c0,v0⟩ := read_decic s _ ok 0#usize (by decide)
  obtain ⟨a1,e1,c1,v1⟩ := read_decic s _ ok 1#usize (by decide)
  obtain ⟨a2,e2,c2,v2⟩ := read_decic s _ ok 2#usize (by decide)
  obtain ⟨a3,e3,c3,v3⟩ := read_decic s _ ok 3#usize (by decide)
  obtain ⟨a4,e4,c4,v4⟩ := read_decic s _ ok 4#usize (by decide)
  obtain ⟨a5,e5,c5,v5⟩ := read_decic s _ ok 5#usize (by decide)
  obtain ⟨q,eq,cq,vq⟩ := quarter_g b hb
  obtain ⟨d,ed,cd,vd⟩ := g_sub q a0 cq c0
  obtain ⟨u,eu,cu,vu⟩ := g_mul_add a5 t a4 c5 ht c4
  obtain ⟨v,ev,cv,vv⟩ := g_mul_add u t d cu ht cd
  obtain ⟨w,ew,cw,vw⟩ := g_mul_add v t a3 cv ht c3
  obtain ⟨x,ex,cx,vx⟩ := g_mul_add w t a2 cw ht c2
  obtain ⟨y,ey,cy,vy⟩ := g_mul_add x t a1 cx ht c1
  obtain ⟨z,ez,cz,vz⟩ := g_mul_add y t a0 cy ht c0
  refine ⟨z,?_,cz,?_⟩
  · simp only [finish_relation_round_g,bind_ok,e0,e1,e2,e3,eq,ed,e4,e5,eu,ev,ew,ex,ey,ez]
  · simp only [eval_fold_round,vz,vy,vx,vw,vv,vu,vd,vq,v0,v1,v2,v3,v4,v5,UScalar.ofNatCore_val_eq]

#print axioms finish_fold
end
end V2.Refine
