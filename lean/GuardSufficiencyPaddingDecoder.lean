import GuardSufficiencyTypedDecoder

/-! Decode exactly the retained physical H1 rows back to the94 K cells.
Only the explicit K4/E8 field-limb dictionaries remain; no rank is assumed. -/
noncomputable section
namespace PTOP.GuardSufficiencyPaddingDecoder
open PTOP.EndLink PTOP.GuardSufficiencyPhysicalDecoder
open PTOP.GuardSufficiencyTypedDecoder PTOP.GuardSufficiencyOwnEquations
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

def claimIndex (p : Fin 6) (h : Fin 4) : Fin 376 :=
  if hp : p.val<4 then ⟨4*p.val+h.val,by omega⟩
  else if hp4 : p.val=4 then ⟨16+h.val,by omega⟩
  else ⟨20+h.val,by omega⟩

def queryIndex (q : Fin 22) (s h : Fin 4) : Fin 376 :=
  ⟨24+16*q.val+4*s.val+h.val,by omega⟩

theorem claim_address (p : Fin 6) (h : Fin 4) :
    physicalH1Index (claimIndex p h) = claimAddress p 10 h := by
  unfold claimIndex
  split_ifs <;>
    apply Fin.ext <;>
    dsimp only [physicalH1Index,claimAddress] <;>
    split_ifs <;> (try dsimp only) <;> omega

theorem query_block_recombine (q s h : ℕ) (hs : s<4) (hh : h<4) :
    (24+16*q+4*s+h-24)/16=q ∧ (24+16*q+4*s+h-24)%16=4*s+h := by
  omega

theorem query_address (q : Fin 22) (s h : Fin 4) :
    physicalH1Index (queryIndex q s h) =
      ⟨944+120*q.val+40+4*s.val+h.val,by omega⟩ := by
  have h0 : ¬ (queryIndex q s h).val<16 := by dsimp [queryIndex]; omega
  have h1 : ¬ (queryIndex q s h).val<20 := by dsimp [queryIndex]; omega
  have h2 : ¬ (queryIndex q s h).val<24 := by dsimp [queryIndex]; omega
  unfold physicalH1Index
  rw [dif_neg h0,dif_neg h1,dif_neg h2]
  apply Fin.ext
  dsimp only [queryIndex]
  have hr := query_block_recombine q.val s.val h.val s.isLt h.isLt
  rw [hr.1,hr.2]
  omega

def paddingDecode (k : K ≃ₗ[f] (Fin 4 → f)) : (Fin 376 → f) →ₗ[f] Padding K where
  toFun y := ((fun p => k.symm (fun h => y (claimIndex p h))),
    fun q s => k.symm (fun h => y (queryIndex q s h)))
  map_add' x y := by
    apply Prod.ext
    · funext p
      exact map_add k.symm (fun h => x (claimIndex p h)) (fun h => y (claimIndex p h))
    · funext q s
      exact map_add k.symm (fun h => x (queryIndex q s h)) (fun h => y (queryIndex q s h))
  map_smul' a x := by
    apply Prod.ext
    · funext p
      exact map_smul k.symm a (fun h => x (claimIndex p h))
    · funext q s
      exact map_smul k.symm a (fun h => x (queryIndex q s h))

/-- H1 row extraction followed by cell decoding is exactly the typed padding
projection. No inverse to a full residual or early-state projection is used. -/
theorem padding_decode_h1 (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K) (y : Physical f) :
    paddingDecode k (physicalH1 y) =
      (terminalPadding mask (typedCoordinates k e y).1.1).2 := by
  apply Prod.ext
  · funext p
    apply k.injective
    funext h
    change k (k.symm (fun h => (physicalH1 y) (claimIndex p h))) h =
      k ((typedCoordinates k e y).1.1.1 p 10) h
    rw [k.apply_symm_apply,typed_claim]
    change y (physicalH1Index (claimIndex p h))=y (claimAddress p 10 h)
    rw [claim_address]
  · funext q s
    apply k.injective
    funext h
    change k (k.symm (fun h => (physicalH1 y) (queryIndex q s h))) h =
      k (((typedCoordinates k e y).1.1.2 q s).2 0) h
    rw [k.apply_symm_apply,typed_auxiliary]
    change y (physicalH1Index (queryIndex q s h))=
      y ⟨944+120*q.val+40+16*(0:Fin 3).val+4*s.val+h.val,by omega⟩
    rw [query_address]
    rfl

#print axioms claim_address
#print axioms query_block_recombine
#print axioms query_address
#print axioms padding_decode_h1
end PTOP.GuardSufficiencyPaddingDecoder
