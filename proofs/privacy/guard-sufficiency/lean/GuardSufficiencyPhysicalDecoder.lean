import GuardSufficiencyPhysicalEquations

/-! Literal limb layout from the physical design: row25 is lane-major,
endpoints point-major, and query blocks have M40, auxiliary48, folded32.
This coordinate calculation does not attach the native producer or Vd. -/
noncomputable section
namespace PTOP.GuardSufficiencyPhysicalDecoder
open PTOP.EndLink
open PTOP.GuardSufficiencyOwnEquations PTOP.GuardSufficiencySharedEquations
open PTOP.GuardSufficiencyPhysicalEquations
variable {f : Type*} [Field f]

abbrev OwnLimbs (f : Type*) := (Fin 6 → Fin 13 → Fin 4 → f) ×
  (Fin 22 → Fin 4 → ((Fin 10 → f) × (Fin 3 → Fin 4 → f)))
abbrev SharedLimbs (f : Type*) := (Fin 8 → f) × ((Fin 7 → Fin 8 → f) ×
  ((Fin 7 → Fin 8 → f) × ((Fin 64 → Fin 8 → f) × (Fin 22 → Fin 4 → Fin 8 → f))))
abbrev Limbs (f : Type*) := (OwnLimbs f × SharedLimbs f) × (Fin 96 → f)

def claimAddress (p : Fin 6) (j : Fin 13) (h : Fin 4) : Fin 3680 :=
  if hp : p.val<4 then ⟨16*j.val+4*p.val+h.val,by omega⟩
  else ⟨208+52*(p.val-4)+4*j.val+h.val,by omega⟩

def decode : Physical f →ₗ[f] Limbs f where
  toFun y :=
    let own : OwnLimbs f := ((fun p j h => y (claimAddress p j h)),
      fun q s => ((fun j => y ⟨944+120*q.val+10*s.val+j.val,by omega⟩),
        fun j h => y ⟨944+120*q.val+40+16*j.val+4*s.val+h.val,by omega⟩))
    let shared : SharedLimbs f := ((fun h => y ⟨312+h.val,by omega⟩),
      (fun i h => y ⟨320+8*i.val+h.val,by omega⟩),
      (fun i h => y ⟨376+8*i.val+h.val,by omega⟩),
      (fun i h => y ⟨432+8*i.val+h.val,by omega⟩),
      (fun q s h => y ⟨944+120*q.val+88+8*s.val+h.val,by omega⟩))
    ((own,shared),fun i => y ⟨3584+i.val,by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem row25_recombine (i : ℕ) : 16*(i/16)+4*(i%16/4)+i%4=i := by
  omega

theorem endpoint_recombine (i : ℕ) : 52*(i/52)+4*(i%52/4)+i%4=i := by
  omega

/-- Read each index from its literal family, with no nested encoder term.
Every branch is symbolic in i; the finite dimension supplies the inverse. -/
theorem decode_injective : Function.Injective (decode (f:=f)) := by
  intro x y h
  funext i
  by_cases h0 : i.val<208
  · have hh := congrArg (fun z : Limbs f => z.1.1.1 ⟨i.val%16/4,by omega⟩ ⟨i.val/16,by omega⟩ ⟨i.val%4,by omega⟩) h
    let j : Fin 3680 := claimAddress ⟨i.val%16/4,by omega⟩ ⟨i.val/16,by omega⟩ ⟨i.val%4,by omega⟩
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j,claimAddress]
      split_ifs <;> dsimp only <;> omega
    simpa only [hj] using hh
  by_cases h1 : i.val<312
  · have hh := congrArg (fun z : Limbs f => z.1.1.1 ⟨4+(i.val-208)/52,by omega⟩ ⟨(i.val-208)%52/4,by omega⟩ ⟨(i.val-208)%4,by omega⟩) h
    let j : Fin 3680 := claimAddress ⟨4+(i.val-208)/52,by omega⟩ ⟨(i.val-208)%52/4,by omega⟩ ⟨(i.val-208)%4,by omega⟩
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j,claimAddress]
      split_ifs <;> dsimp only <;> omega
    simpa only [hj] using hh
  by_cases h2 : i.val<320
  · have hh := congrArg (fun z : Limbs f => z.1.2.1 ⟨i.val-312,by omega⟩) h
    let j : Fin 3680 := (⟨312+(i.val-312),by omega⟩ : Fin 3680)
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [hj] using hh
  by_cases h3 : i.val<376
  · have hh := congrArg (fun z : Limbs f => z.1.2.2.1 ⟨(i.val-320)/8,by omega⟩ ⟨(i.val-320)%8,by omega⟩) h
    let j : Fin 3680 := (⟨320+8*((i.val-320)/8)+(i.val-320)%8,by omega⟩ : Fin 3680)
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [hj] using hh
  by_cases h4 : i.val<432
  · have hh := congrArg (fun z : Limbs f => z.1.2.2.2.1 ⟨(i.val-376)/8,by omega⟩ ⟨(i.val-376)%8,by omega⟩) h
    let j : Fin 3680 := (⟨376+8*((i.val-376)/8)+(i.val-376)%8,by omega⟩ : Fin 3680)
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [hj] using hh
  by_cases h5 : i.val<944
  · have hh := congrArg (fun z : Limbs f => z.1.2.2.2.2.1 ⟨(i.val-432)/8,by omega⟩ ⟨(i.val-432)%8,by omega⟩) h
    let j : Fin 3680 := (⟨432+8*((i.val-432)/8)+(i.val-432)%8,by omega⟩ : Fin 3680)
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    simpa only [hj] using hh
  by_cases h6 : i.val<3584
  · let q : Fin 22 := ⟨(i.val-944)/120,by omega⟩
    let t := (i.val-944)%120
    by_cases ht0 : t<40
    · have hh := congrArg (fun z : Limbs f => (z.1.1.2 q ⟨t/10,by omega⟩).1 ⟨t%10,by omega⟩) h
      let j : Fin 3680 := ⟨944+120*q.val+10*(t/10)+t%10,by dsimp [q,t] at *; omega⟩
      change x j=y j at hh
      have hj : j=i := by
        apply Fin.ext
        dsimp only [j,q,t] at *
        omega
      simpa only [hj] using hh
    by_cases ht1 : t<88
    · have hh := congrArg (fun z : Limbs f => (z.1.1.2 q ⟨(t-40)%16/4,by omega⟩).2 ⟨(t-40)/16,by omega⟩ ⟨(t-40)%4,by omega⟩) h
      let j : Fin 3680 := ⟨944+120*q.val+40+16*((t-40)/16)+4*((t-40)%16/4)+(t-40)%4,by dsimp [q,t] at *; omega⟩
      change x j=y j at hh
      have hj : j=i := by
        apply Fin.ext
        dsimp only [j,q,t] at *
        omega
      simpa only [hj] using hh
    have hh := congrArg (fun z : Limbs f => z.1.2.2.2.2.2 q ⟨(t-88)/8,by omega⟩ ⟨(t-88)%8,by omega⟩) h
    let j : Fin 3680 := ⟨944+120*q.val+88+8*((t-88)/8)+(t-88)%8,by dsimp [q,t] at *; omega⟩
    change x j=y j at hh
    have hj : j=i := by
      apply Fin.ext
      dsimp only [j,q,t] at *
      omega
    simpa only [hj] using hh
  have hh := congrArg (fun z : Limbs f => z.2 ⟨i.val-3584,by omega⟩) h
  let j : Fin 3680 := ⟨3584+(i.val-3584),by omega⟩
  change x j=y j at hh
  have hj : j=i := by apply Fin.ext; dsimp only [j]; omega
  simpa only [hj] using hh

theorem limbs_dimension : Module.finrank f (Limbs f)=3680 := by
  simp [Limbs,OwnLimbs,SharedLimbs,Module.finrank_pi_fintype]

def coordinates : Physical f ≃ₗ[f] Limbs f :=
  LinearEquiv.ofBijective decode ⟨decode_injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa [Physical] using (limbs_dimension (f:=f)).symm)).mp decode_injective⟩

theorem coordinates_apply (y : Physical f) : coordinates y=decode y := rfl

#print axioms row25_recombine
#print axioms endpoint_recombine
#print axioms decode_injective
#print axioms limbs_dimension
#print axioms coordinates_apply
end PTOP.GuardSufficiencyPhysicalDecoder
