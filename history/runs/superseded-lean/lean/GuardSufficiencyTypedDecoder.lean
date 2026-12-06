import GuardSufficiencyPhysicalDecoder
import GuardSufficiencyH1Residual

/-! Typed decoding of the literal physical limbs. The two field-limb
linear equivalences remain explicit source dictionaries. No native producer,
field representation, source factorization or Vd is identified here. -/
noncomputable section
namespace PTOP.GuardSufficiencyTypedDecoder
open PTOP.EndLink PTOP.GuardSufficiencyPhysicalDecoder
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencySharedEquations
open PTOP.GuardSufficiencyPhysicalEquations
variable {f K E : Type*} [Field f] [Field K] [Field E]
  [Algebra f K] [Algebra f E]

def unpack (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (x : Limbs f) : Record f K E :=
  let own : Own f K := ((fun p j => k.symm (x.1.1.1 p j)),
    fun q s => ((x.1.1.2 q s).1,fun j => k.symm ((x.1.1.2 q s).2 j)))
  let shared : Shared E := (e.symm x.1.2.1,(fun i => e.symm (x.1.2.2.1 i)),
    (fun i => e.symm (x.1.2.2.2.1 i)),(fun i => e.symm (x.1.2.2.2.2.1 i)),
    fun q s => e.symm (x.1.2.2.2.2.2 q s))
  ((own,shared),x.2)

def pack (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (x : Record f K E) : Limbs f :=
  let own : OwnLimbs f := ((fun p j => k (x.1.1.1 p j)),
    fun q s => ((x.1.1.2 q s).1,fun j => k ((x.1.1.2 q s).2 j)))
  let shared : SharedLimbs f := (e x.1.2.1,(fun i => e (x.1.2.2.1 i)),
    (fun i => e (x.1.2.2.2.1 i)),(fun i => e (x.1.2.2.2.2.1 i)),
    fun q s => e (x.1.2.2.2.2.2 q s))
  ((own,shared),x.2)

def fields (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f)) :
    Limbs f ≃ₗ[f] Record f K E where
  toFun := unpack k e
  invFun := pack k e
  left_inv x := by
    simp only [unpack,pack,LinearEquiv.apply_symm_apply]
  right_inv x := by
    simp only [unpack,pack,LinearEquiv.symm_apply_apply]
  map_add' x y := by
    ext <;> simp only [unpack,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
  map_smul' a x := by
    change unpack k e (a • x) = a • unpack k e x
    ext <;> simp [unpack]

def typedCoordinates (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f)) :
    Physical f ≃ₗ[f] Record f K E := coordinates.trans (fields k e)

theorem typed_claim (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (y : Physical f) (p : Fin 6) (j : Fin 13) (h : Fin 4) :
    k ((typedCoordinates k e y).1.1.1 p j) h = y (claimAddress p j h) := by
  change k (k.symm (fun h => y (claimAddress p j h))) h = _
  rw [k.apply_symm_apply]

theorem typed_auxiliary (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (y : Physical f) (q : Fin 22) (s : Fin 4) (j : Fin 3) (h : Fin 4) :
    k (((typedCoordinates k e y).1.1.2 q s).2 j) h =
      y ⟨944+120*q.val+40+16*j.val+4*s.val+h.val,by omega⟩ := by
  change k (k.symm (fun h => y ⟨944+120*q.val+40+16*j.val+4*s.val+h.val,by omega⟩)) h = _
  rw [k.apply_symm_apply]

theorem typed_final (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (y : Physical f) (i : Fin 64) (h : Fin 8) :
    e ((typedCoordinates k e y).1.2.2.2.2.1 i) h =
      y ⟨432+8*i.val+h.val,by omega⟩ := by
  change e (e.symm (fun h => y ⟨432+8*i.val+h.val,by omega⟩)) h = _
  rw [e.apply_symm_apply]

theorem typed_certificate (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (y : Physical f) (i : Fin 96) :
    (typedCoordinates k e y).2 i = y ⟨3584+i.val,by omega⟩ := rfl

/-- The packed94 K H1 cells use exactly the physical selector order. -/
def paddingEncode (k : K ≃ₗ[f] (Fin 4 → f)) (p : Padding K) (j : Fin 376) : f :=
  if h0 : j.val<16 then k (p.1 ⟨j.val/4,by omega⟩) ⟨j.val%4,by omega⟩
  else if h1 : j.val<20 then k (p.1 4) ⟨j.val-16,by omega⟩
  else if h2 : j.val<24 then k (p.1 5) ⟨j.val-20,by omega⟩
  else k (p.2 ⟨(j.val-24)/16,by omega⟩ ⟨(j.val-24)%16/4,by omega⟩)
    ⟨(j.val-24)%4,by omega⟩

theorem typed_h1 (k : K ≃ₗ[f] (Fin 4 → f)) (e : E ≃ₗ[f] (Fin 8 → f))
    (mask : (Fin 3 → Fin 10 → K) →ₗ[f] K) (y : Physical f) :
    paddingEncode k (terminalPadding mask (typedCoordinates k e y).1.1).2 = physicalH1 y := by
  funext j
  unfold paddingEncode
  split_ifs with h0 h1 h2
  · change k ((typedCoordinates k e y).1.1.1 _ 10) _ = _
    rw [typed_claim]
    congr 1
    apply Fin.ext
    dsimp only [claimAddress,physicalH1Index]
    split_ifs <;> dsimp only <;> omega
  · change k ((typedCoordinates k e y).1.1.1 4 10) _ = _
    rw [typed_claim]
    congr 1
    apply Fin.ext
    dsimp only [claimAddress,physicalH1Index]
    split_ifs <;> dsimp only <;> omega
  · change k ((typedCoordinates k e y).1.1.1 5 10) _ = _
    rw [typed_claim]
    congr 1
    apply Fin.ext
    dsimp only [claimAddress,physicalH1Index]
    split_ifs <;> dsimp only <;> omega
  · change k (((typedCoordinates k e y).1.1.2 _ _).2 0) _ = _
    rw [typed_auxiliary]
    congr 1
    apply Fin.ext
    dsimp only [physicalH1Index]
    split_ifs <;> dsimp only <;> omega

#print axioms typed_claim
#print axioms typed_auxiliary
#print axioms typed_final
#print axioms typed_certificate
#print axioms typed_h1
end PTOP.GuardSufficiencyTypedDecoder
