import LineHalf
namespace V2.Refine
open Aeneas Aeneas.Std AspisV2 V2.Sound V2.Sound.RO.Exchange
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format
open V2.Sound.RO V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
noncomputable section

def joinHalf (lo hi : LineHalf) (i : ℕ) : Decic := ⟨limb lo i,limb hi i⟩

local instance : Fact (Irreducible (quadratic F)) := ⟨field_tower.1⟩

theorem line_cubic {openings queries geo w line alpha joint lhs rhs}
    (ca : ∀ t ∈ (alpha : Array Decic 2#usize).val, CanonG t)
    (run : line_sums_and_cubic_g openings queries geo w line alpha joint =
      Result.ok (lhs,lhs,rhs)) :
    CanonG lhs ∧ CanonG rhs ∧
    ∃ x y lo hi, Array.index_usize alpha 0#usize = Result.ok x ∧
      Array.index_usize alpha 1#usize = Result.ok y ∧
      line_sums_half_g openings queries geo w line 0#usize = Result.ok lo ∧
      line_sums_half_g openings queries geo w line 1#usize = Result.ok hi ∧
      cubic_g x joint = Result.ok lhs ∧ lhs = joinHalf lo hi 4 ∧
      absG rhs = absG (joinHalf lo hi 0) + absG (joinHalf lo hi 1) * absG y +
        absG (joinHalf lo hi 2) * absG y ^ 2 + absG (joinHalf lo hi 3) * absG y ^ 3 := by
  unfold line_sums_and_cubic_g at run
  obtain ⟨x,ex,run⟩ := bind_result run
  obtain ⟨z,ez,run⟩ := bind_result run
  obtain ⟨l,el,run⟩ := bind_result run
  obtain ⟨u,eu,run⟩ := bind_result run
  obtain ⟨a,b,c,d,e⟩ := half_canonical el
  obtain ⟨f,g,h,i,j⟩ := half_canonical eu
  simp only [idx0,idx1,idx2,idx3,idx4,Decic.new,bind_ok] at run
  obtain ⟨y,ey,run⟩ := bind_result run
  have cy : CanonG y := by
    simp [Array.index_usize] at ey
    apply ca
    rw [← ey]
    exact List.getElem_mem _
  obtain ⟨v,ev,cv,eq⟩ := cubic y (joinHalf l u 0) (joinHalf l u 1) (joinHalf l u 2)
    (joinHalf l u 3) cy ⟨a,f⟩ ⟨b,g⟩ ⟨c,h⟩ ⟨d,i⟩
  unfold joinHalf at ev
  rw [ev,bind_ok,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at run
  exact ⟨run.2.1 ▸ (show CanonG (joinHalf l u 4) from ⟨e,j⟩),run.2.2 ▸ cv,x,y,l,u,ex,ey,
    el,eu,run.1 ▸ ez,run.2.1.symm,run.2.2 ▸ eq⟩

theorem relation_canonical {b p g msg claim rhs geo cert w root}
    (coins : PreparedCoins p g) (rel : Relations b p g msg claim rhs geo cert w root) :
    CanonG rhs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,_⟩ := rel
  exact (line_cubic coins.2.2.1 run).2.1

#print axioms line_cubic
#print axioms relation_canonical
end
end V2.Refine
