import AspisSemanticCopyTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open scoped BigOperators
variable {K L : Type} [Field K] [Field L]

/-- Scalar application distributes over a finite vector constructor; neither
the field constants nor a permutation is evaluated. -/
theorem map_vecCons (f : K →+* L) {n : Nat} (a : K) (tail : Fin n → K) (i : Fin (n+1)) :
    f (Matrix.vecCons a tail i)=Matrix.vecCons (f a) (fun j => f (tail j)) i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem map_vecEmpty (f : K →+* L) : (fun j : Fin 0 => f (![] j))=(![] : Fin 0 → L) := by
  funext j
  exact Fin.elim0 j

theorem map_poseidonExternalInitial (f : K →+* L) (r : Fin 4) (j : Fin 16) :
    f (R0P.poseidonExternalInitial r j)=R0P.poseidonExternalInitial r j := by
  fin_cases r <;> fin_cases j <;> simp [R0P.poseidonExternalInitial,map_ofNat]

theorem map_poseidonExternalFinal (f : K →+* L) (r : Fin 4) (j : Fin 16) :
    f (R0P.poseidonExternalFinal r j)=R0P.poseidonExternalFinal r j := by
  fin_cases r <;> fin_cases j <;> simp [R0P.poseidonExternalFinal,map_ofNat]

theorem map_poseidonInternalConstants (f : K →+* L) (j : Fin 14) :
    f (R0P.poseidonInternalConstants j)=R0P.poseidonInternalConstants j := by
  simp only [R0P.poseidonInternalConstants,map_vecCons,map_vecEmpty,map_ofNat]

theorem map_poseidonPow5 (f : K →+* L) (x : K) :
    f (R0P.poseidonPow5 x)=R0P.poseidonPow5 (f x) := by
  simp [R0P.poseidonPow5,map_mul]

theorem map_poseidonMat4 (f : K →+* L) (xs : Fin 4 → K) (j : Fin 4) :
    f (R0P.poseidonMat4 xs j)=R0P.poseidonMat4 (fun j => f (xs j)) j := by
  simp only [R0P.poseidonMat4,map_vecCons,map_vecEmpty,map_add]

theorem map_poseidonExternalLinear (f : K →+* L) (xs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonExternalLinear xs j)=R0P.poseidonExternalLinear (fun j => f (xs j)) j := by
  simp [R0P.poseidonExternalLinear,map_add,map_poseidonMat4]

theorem map_poseidonInternalLinear (f : K →+* L) (xs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInternalLinear xs j)=R0P.poseidonInternalLinear (fun j => f (xs j)) j := by
  unfold R0P.poseidonInternalLinear
  by_cases hj : j.val=0 <;>
    simp only [hj,↓reduceDIte,map_add_foldl,List.map_ofFn,Function.comp_def,
      map_zero,map_add,map_sub,map_mul,map_natCast]

theorem map_poseidonFullRound (f : K →+* L) (xs cs : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonFullRound xs cs j)=
      R0P.poseidonFullRound (fun j => f (xs j)) (fun j => f (cs j)) j := by
  simp [R0P.poseidonFullRound,map_poseidonExternalLinear,map_poseidonPow5,map_add]

theorem map_poseidonInternalRound (f : K →+* L) (xs : Fin 16 → K) (c : K) (j : Fin 16) :
    f (R0P.poseidonInternalRound xs c j)=R0P.poseidonInternalRound (fun j => f (xs j)) (f c) j := by
  simp [R0P.poseidonInternalRound,map_poseidonInternalLinear,map_poseidonPow5,map_add,apply_ite]

theorem map_poseidonLeadingPair (f : K →+* L) (xs absorption : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonLeadingPair xs absorption j)=
      R0P.poseidonLeadingPair (fun j => f (xs j)) (fun j => f (absorption j)) j := by
  simp [R0P.poseidonLeadingPair,map_poseidonFullRound,map_poseidonExternalLinear,
    map_poseidonExternalInitial,map_add,apply_ite]

theorem map_poseidonInterpolatedFullPair (f : K →+* L) (xs low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInterpolatedFullPair xs low j)=
      R0P.poseidonInterpolatedFullPair (fun j => f (xs j)) (fun j => f (low j)) j := by
  simp [R0P.poseidonInterpolatedFullPair,map_poseidonFullRound,map_poseidonExternalInitial,
    map_poseidonExternalFinal,map_mul,map_add]

theorem map_poseidonInterpolatedInternalPair (f : K →+* L) (xs low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonInterpolatedInternalPair xs low j)=
      R0P.poseidonInterpolatedInternalPair (fun j => f (xs j)) (fun j => f (low j)) j := by
  simp [R0P.poseidonInterpolatedInternalPair,map_poseidonInternalRound,map_add_foldl,List.map_ofFn,
    map_poseidonInternalConstants,map_mul]

theorem map_poseidonScalarResidual (f : K →+* L) (o : R0P.Openings K) (block : K)
    (low : Fin 16 → K) (j : Fin 16) :
    f (R0P.poseidonScalarResidual o block low j)=
      R0P.poseidonScalarResidual (mapSemanticOpenings f o) (f block) (fun j => f (low j)) j := by
  have full : f (([1,9,10] : List (Fin 16)).foldl (fun sum row => sum+low row) 0)=
      ([1,9,10] : List (Fin 16)).foldl (fun sum row => sum+f (low row)) 0 := by
    simp [List.foldl,map_add]
  simp [R0P.poseidonScalarResidual,mapSemanticOpenings,map_add_foldl,List.map_ofFn,
    map_poseidonLeadingPair,map_poseidonInterpolatedFullPair,map_poseidonInterpolatedInternalPair,
    map_sub,map_mul,map_add,full]

#print axioms map_vecEmpty
#print axioms map_vecCons
#print axioms map_poseidonExternalInitial
#print axioms map_poseidonExternalFinal
#print axioms map_poseidonInternalConstants
#print axioms map_poseidonPow5
#print axioms map_poseidonMat4
#print axioms map_poseidonExternalLinear
#print axioms map_poseidonInternalLinear
#print axioms map_poseidonFullRound
#print axioms map_poseidonInternalRound
#print axioms map_poseidonLeadingPair
#print axioms map_poseidonInterpolatedFullPair
#print axioms map_poseidonInterpolatedInternalPair
#print axioms map_poseidonScalarResidual
end AspisRefine.Semantic
