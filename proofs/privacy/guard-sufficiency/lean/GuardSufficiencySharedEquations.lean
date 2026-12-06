import GuardSufficiencyFoldPivots

/-! Forty-eight independent extension-field equations on the shared physical
slots. Repeated-address equations are not needed for this lower bound.
Exact projection from the full physical/native equation map remains ADDED.
No source refinement or residual independence is asserted. -/
noncomputable section
namespace PTOP.GuardSufficiencySharedEquations
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyFoldPivots Module
variable {E : Type*} [Field E]

abbrev Shared (E : Type*) := E × ((Vec E 7) × ((Vec E 7) × ((Vec E 64) × Opening E 22)))
abbrev Selected (E : Type*) := E × (E × (E × ((Fin 22 → E) × (Fin 22 → E))))
abbrev Rows (E : Type*) := Selected E × E

/-- Drop only the repeated-address outputs of the actual openingV map. -/
def queryRows (a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E) :
    Opening E 22 →ₗ[E] ((Fin 22 → E) × (Fin 22 → E)) where
  toFun v := ((openingV queries a1 lx ly v).1,(openingV queries a1 lx ly v).2.1)
  map_add' u v := by simp only [map_add]; rfl
  map_smul' a v := by simp only [map_smul]; rfl

/-- Final-dot and line-evaluation functionals remain explicit input maps.
With own inputs zero, preparedClaim is precisely the inactive coordinate. -/
def equations (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E)) :
    Shared E →ₗ[E] Rows E :=
  let e : Shared E →ₗ[E] E := LinearMap.fst _ _ _
  let tail : Shared E →ₗ[E] ((Vec E 7) × ((Vec E 7) × ((Vec E 64) × Opening E 22))) :=
    LinearMap.snd _ _ _
  let r0 := (LinearMap.fst E (Vec E 7) _).comp tail
  let t1 := (LinearMap.snd E (Vec E 7) _).comp tail
  let r1 := (LinearMap.fst E (Vec E 7) _).comp t1
  let t2 := (LinearMap.snd E (Vec E 7) _).comp t1
  let p := (LinearMap.fst E (Vec E 64) _).comp t2
  let v := (LinearMap.snd E (Vec E 64) _).comp t2
  let q := (queryRows a1 queries lx ly).comp v
  let q0 := (LinearMap.fst E (Fin 22 → E) _).comp q
  let q1 := (LinearMap.snd E (Fin 22 → E) _).comp q
  ((boundaryV.comp r0 - (4:E)⁻¹ • e).prod
    ((boundaryV.comp r1 - (4:E)⁻¹ • (evalV a0).comp r0).prod
      ((finalDot.comp p - (evalV a1).comp r1).prod
        (q0.prod (q1-lineDots.comp p))))).prod e

/-- Independent query equations, before joining them with the round rows. -/
theorem queryRows_onto (a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    Function.Surjective (queryRows a1 queries lx ly) := by
  rintro ⟨q0,q1⟩
  choose v hv using fun i : Fin 22 => query_pair (lx i) (ly i) a1
    ⟨queries i%4,Nat.mod_lt _ (by omega)⟩ (AddedCircle i) (AddedLineX i)
    (AddedLineY i) (AddedLineZ i) AddedTwo (q0 i) (q1 i)
  exact ⟨v,Prod.ext (funext fun i => (hv i).1) (funext fun i => (hv i).2)⟩

/-- Sparse right inverse: choose inactive, two round polynomials, and query
blocks independently. All final64 coefficients may be zero in this seed. -/
theorem equations_onto (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E))
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    Function.Surjective (equations a0 a1 queries lx ly finalDot lineDots) := by
  rintro ⟨⟨b0,b1,b2,q0,q1⟩,e⟩
  obtain ⟨r0,hb0,he0⟩ := boundary_eval a0 (b0+(4:E)⁻¹*e) 0
  obtain ⟨r1,hb1,he1⟩ := boundary_eval a1 b1 (-b2)
  obtain ⟨v,hv⟩ := queryRows_onto a1 queries lx ly AddedCircle AddedLineX
    AddedLineY AddedLineZ AddedTwo (q0,q1)
  refine ⟨(e,r0,r1,0,v),?_⟩
  change ((boundaryV r0-(4:E)⁻¹*e,
    boundaryV r1-(4:E)⁻¹*evalV a0 r0,
    finalDot 0-evalV a1 r1,(queryRows a1 queries lx ly v).1,
    (queryRows a1 queries lx ly v).2-lineDots 0),e) = _
  rw [hb0,hb1,he0,he1,hv,map_zero,map_zero]
  simp only [mul_zero,sub_zero,zero_sub,neg_neg]
  have hc : b0+(4:E)⁻¹*e-(4:E)⁻¹*e=b0 := by ring
  rw [hc]

theorem equations_rank48 (a0 a1 : E) (queries : Fin 22 → ℕ) (lx ly : Fin 22 → E)
    (finalDot : Vec E 64 →ₗ[E] E) (lineDots : Vec E 64 →ₗ[E] (Fin 22 → E))
    (AddedCircle : ∀ i, lx i*lx i+ly i*ly i=1)
    (AddedLineX : ∀ i, lx i ≠ 0) (AddedLineY : ∀ i, ly i ≠ 0)
    (AddedLineZ : ∀ i, cheb (lx i) ≠ 0) (AddedTwo : (2:E) ≠ 0) :
    finrank E (equations a0 a1 queries lx ly finalDot lineDots).range = 48 := by
  rw [LinearMap.range_eq_top.mpr (equations_onto a0 a1 queries lx ly finalDot lineDots
    AddedCircle AddedLineX AddedLineY AddedLineZ AddedTwo),finrank_top]
  simp [Rows,Selected,finrank_pi_fintype]

#print axioms queryRows_onto
#print axioms equations_onto
#print axioms equations_rank48
end PTOP.GuardSufficiencySharedEquations
