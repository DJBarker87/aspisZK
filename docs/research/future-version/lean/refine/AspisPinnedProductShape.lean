import AspisPinnedProductChunk00
/-! Structural identities only: evaluate no concrete tower arithmetic. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisR1 AspisWideTower AspisV8R15.ExactTowerBase
open AspisFuture.StageD AspisWeightsModel AspisWeightsFactors
open scoped BigOperators

theorem product_word_zero : word 0 0 0 0 0 0 0 0 = (0:WideExact) := by rfl
 theorem product_word_one : word 1 0 0 0 0 0 0 0 = (1:WideExact) := by rfl
 theorem product_word_two : word 2 0 0 0 0 0 0 0 = (2:WideExact) := by rfl

def ProductSemantic : List WideExact := List.ofFn TerminalChallenges

def ProductRoundList : List WideExact :=
  [LiteralOpeningView.eK Final00Point,LiteralOpeningView.eK Final01Point,
   LiteralOpeningView.eK Final02Point,LiteralOpeningView.eK Final03Point,
   LiteralOpeningView.eK Final04Point,LiteralOpeningView.eK Final05Point]

theorem product_round_list : (FinalRounds.map Prod.fst).map LiteralOpeningView.eK =
    ProductRoundList := by rfl

-- The seven model parts use exactly ten semantic coordinates.
theorem product_parts_context {E : Type} [Field E] [Fintype E] [DecidableEq E]
    [Algebra (ZMod AspisCircleGroupOrder.P) E] (cs ds : List E)
    (z : Fin 2 → AspisR0.ChordGeometry.Point E)
    (h : ∀ j : Fin 10, cs.getD (15+j.val) 0 = ds.getD (15+j.val) 0)
    (k a0 a1 r0 r1 r2 r3 r4 r5 : E) :
    optimizedRelWMle cs z k a0 a1 r0 r1 r2 r3 r4 r5 =
      optimizedRelWMle ds z k a0 a1 r0 r1 r2 r3 r4 r5 := by
  have ha : SelectedOpeningFunctionals.alpha cs = SelectedOpeningFunctionals.alpha ds := by
    funext j; exact h j
  unfold optimizedRelWMle
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  fin_cases j <;> simp [optimizedParts,mleParts,ha]

theorem product_map_circle {K E : Type} [Field K] [Field E] (e : K →+* E) (t : K) :
    (e (AspisV8R15.CircleChord.px t),e (AspisV8R15.CircleChord.py t)) =
      ((1-(e t)^2)/(1+(e t)^2),2*e t/(1+(e t)^2)) := by
  simp only [AspisV8R15.CircleChord.px,AspisV8R15.CircleChord.py,
    map_div₀,map_sub,map_add,map_pow,map_one,map_mul,map_ofNat]

theorem product_circle_coordinates
    (fallback : AspisR0.ChordGeometry.Point WideExact) (t : QM31Exact) (ht : t.im ≠ 0) :
    (R0P.SemSource.circleSampleParameterWith fallback t).val =
      ((1 - (LiteralOpeningView.eK t)^2) / (1 + (LiteralOpeningView.eK t)^2),
       2 * LiteralOpeningView.eK t / (1 + (LiteralOpeningView.eK t)^2)) := by
  rw [R0P.SemSource.circleSampleParameterWith,dif_pos ht]
  change (algebraMap QM31Exact WideExact (AspisV8R15.CircleChord.px t),
    algebraMap QM31Exact WideExact (AspisV8R15.CircleChord.py t)) = _
  rw [show (algebraMap QM31Exact WideExact) = LiteralOpeningView.eK from rfl]
  have h := product_map_circle (K := QM31Exact) (E := WideExact) LiteralOpeningView.eK t
  trace_state
  exact h

theorem product_geometry (q : Fin 262144) :
    AspisRefine.modelGeometry q ⟨4,by omega⟩ =
      AspisV5FriReleasedLineGeometry.storedLine17X
        ⟨2*(q.val/4),by have := q.isLt; omega⟩ := by
  change algebraMap (ZMod AspisCircleGroupOrder.P) M31Exact _ = _
  exact AspisRefine.geometry_base_map _

theorem product_doubled_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (x : K) (n : Nat) :
    e (AspisCircleTensorBinding.doubledFactor x n) =
      AspisCircleTensorBinding.doubledFactor (e x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AspisCircleTensorBinding.doubledFactor,map_sub,map_mul,map_pow,map_ofNat,map_one,ih]

theorem product_factors_map {K E : Type} [Field K] [Field E]
    (e : K →+* E) (x : K) : (AspisRefine.finalQueryFactors x).map e =
      AspisRefine.finalQueryFactors (e x) := by
  simp only [AspisRefine.finalQueryFactors,List.map_cons,List.map_nil,product_doubled_map]

theorem product_map_node {K E : Type} [Field K] [Field E] (e : K →+* E) (x : K) :
    e (2*x^2-1) = 2*(e x)^2-1 := by simp only [map_sub,map_mul,map_ofNat,map_pow,map_one]

#print axioms product_map_node
#print axioms product_factors_map
#print axioms product_doubled_map
#print axioms product_geometry
#print axioms product_word_zero
#print axioms product_word_one
#print axioms product_word_two
#print axioms product_map_circle
#print axioms product_circle_coordinates
#print axioms product_round_list
#print axioms product_parts_context
end AspisRefine.PinnedArithmetic
