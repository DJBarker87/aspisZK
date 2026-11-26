import GuardSufficiencyOwnLane

/-! The native common-own carrier is exactly112 base scalars: six quartic
values, then22x4 base openings. Native field limbs still need attachment to k. -/
noncomputable section
namespace PTOP.GuardSufficiencyOwnCoordinates
open PTOP.GuardSufficiencyOwnLane
variable {f K : Type} [Field f] [Field K] [Algebra f K]

def pack (k : K ≃ₗ[f] (Fin 4 → f)) (x : LaneOwn f K) (i : Fin 112) : f :=
  if h : i.val<24 then k (x.1 ⟨i.val/4,by omega⟩) ⟨i.val%4,by omega⟩
  else x.2 ⟨(i.val-24)/4,by omega⟩ ⟨(i.val-24)%4,by omega⟩

def unpack (k : K ≃ₗ[f] (Fin 4 → f)) (x : Fin 112 → f) : LaneOwn f K :=
  ((fun p => k.symm (fun h => x ⟨4*p.val+h.val,by omega⟩)),
    fun q s => x ⟨24+4*q.val+s.val,by omega⟩)

theorem unpack_pack (k : K ≃ₗ[f] (Fin 4 → f)) (x : LaneOwn f K) :
    unpack k (pack k x)=x := by
  apply Prod.ext
  · funext p
    change k.symm (fun h => pack k x ⟨4*p.val+h.val,by omega⟩)=x.1 p
    have he : (fun h : Fin 4 => pack k x ⟨4*p.val+h.val,by omega⟩)=k (x.1 p) := by
      funext h
      have ht : 4*p.val+h.val<24 := by omega
      have hd : (4*p.val+h.val)/4=p.val := by omega
      have hm : (4*p.val+h.val)%4=h.val := by omega
      simp [pack,ht,hd,hm]
    rw [he,k.symm_apply_apply]
  · funext q s
    change pack k x ⟨24+4*q.val+s.val,by omega⟩=x.2 q s
    have ht : ¬24+4*q.val+s.val<24 := by omega
    have hd : (24+4*q.val+s.val-24)/4=q.val := by omega
    have hm : (24+4*q.val+s.val-24)%4=s.val := by omega
    simp [pack,ht,hd,hm]

theorem pack_unpack (k : K ≃ₗ[f] (Fin 4 → f)) (x : Fin 112 → f) :
    pack k (unpack k x)=x := by
  funext i
  by_cases h : i.val<24
  · simp only [pack,dif_pos h,unpack,k.apply_symm_apply]
    congr 1
    apply Fin.ext
    change 4*(i.val/4)+i.val%4=i.val
    have hm := Nat.mod_add_div i.val 4
    omega
  · simp only [pack,dif_neg h,unpack]
    congr 1
    apply Fin.ext
    change 24+4*((i.val-24)/4)+(i.val-24)%4=i.val
    have hm := Nat.mod_add_div (i.val-24) 4
    omega

/-- Explicit common-own coordinate equivalence. -/
def coordinates (k : K ≃ₗ[f] (Fin 4 → f)) : LaneOwn f K ≃ₗ[f] (Fin 112 → f) where
  toFun := pack k
  invFun := unpack k
  left_inv := unpack_pack k
  right_inv := pack_unpack k
  map_add' x y := by
    funext i
    by_cases h : i.val<24 <;> simp [pack,h,map_add]
  map_smul' a x := by
    funext i
    by_cases h : i.val<24 <;> simp [pack,h,map_smul]

#print axioms unpack_pack
#print axioms pack_unpack
#print axioms coordinates
end PTOP.GuardSufficiencyOwnCoordinates
