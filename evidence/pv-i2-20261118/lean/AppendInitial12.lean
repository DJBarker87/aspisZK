import AppendChildren12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem out_pair_children_digest12 w p left right current
    (hc : children w p 33#usize = ok (left,right))
    (h : out_pair_r w p = ok current) : node_digest_r left right = ok current := by
  have branch : children w p 33#usize =
      (if p.transfer then do
        let l ← recip_dr w p
        let r ← change_dr w p
        ok (l,r)
      else do
        let l ← change_dr w p
        ok (l,ZERO8)) := by simp [children]
  rw [branch] at hc
  cases transfer : p.transfer
  · simp only [transfer,Bool.false_eq_true,↓reduceIte] at hc
    obtain ⟨l,hl,hc⟩ := I1.bind_returns _ _ _ hc
    have pair := Result.ok_injective hc
    have le : l=left := congrArg Prod.fst pair
    have re : ZERO8=right := congrArg Prod.snd pair
    simp only [out_pair_r,transfer,Bool.false_eq_true,↓reduceIte] at h
    rw [hl] at h
    simp only [bind_ok] at h
    simpa only [le,re] using h
  · simp only [transfer,↓reduceIte] at hc
    obtain ⟨l,hl,hc⟩ := I1.bind_returns _ _ _ hc
    obtain ⟨r,hr,hc⟩ := I1.bind_returns _ _ _ hc
    have pair := Result.ok_injective hc
    have le : l=left := congrArg Prod.fst pair
    have re : r=right := congrArg Prod.snd pair
    simp only [out_pair_r,transfer,↓reduceIte] at h
    rw [hl] at h
    simp only [bind_ok] at h
    rw [hr] at h
    simp only [bind_ok] at h
    simpa only [le,re] using h

#print axioms out_pair_children_digest12
end I2
