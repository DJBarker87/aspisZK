import ComposeCheckZeroUnbalanced
import ComposeCheckZeroToy

noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.ComposeCheckZero
open ProtocolRecords EarlyRows TypedSpecPivot ComposeArithmetic23P ComposeArithmetic22P
open PVSim PVSim.Causal PVSim.Prelude
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
attribute [local instance] Classical.propDecidable Classical.decEq
variable {F : Type} [Field F]

theorem rep_zero_of_add (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b) : rep Semantic.zero = 0 := by
  have h := addLaw_added Semantic.zero Semantic.zero
  change rep Semantic.zero = rep Semantic.zero + rep Semantic.zero at h
  linear_combination -h

theorem rep_sum (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b) (xs : List Q4) :
    rep (Semantic.sum xs) = (xs.map rep).sum := by
  have fold (xs : List Q4) (q : Q4) :
      rep (xs.foldl Semantic.add q) = rep q + (xs.map rep).sum := by
    induction xs generalizing q with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, addLaw_added, List.map_cons, List.sum_cons]
      ring
  simpa only [Semantic.sum,rep_zero_of_add rep addLaw_added,zero_add] using fold xs Semantic.zero

 theorem helper_raw_sum (rep : _root_.Equiv Q4 F)
    (addLaw_added : ∀ a b, rep (Semantic.add a b) = rep a + rep b)
    (phys : _root_.Equiv (Fin 1024) (Fin 10 → Bool)) (h : (Fin 10 → Bool) → F) :
    rep (Semantic.sum (List.ofFn (fun k => rep.symm (h (phys k))))) = ∑ r, h r := by
  rw [rep_sum rep addLaw_added]
  simp only [List.map_ofFn, Equiv.apply_symm_apply, List.sum_ofFn]
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using Equiv.sum_comp phys h

/-- Actual helper23, canonical representation, no poles, typed pre, NONZERO
native helper sum. No extra representation law is retained here. -/
theorem exists_helper23_clear_nonzero {E : Type} [Field E] [Fintype F]
    (pivot : Fin 10 → Bool)
    (g : SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (words : ComposeArithmetic18P.CanonicalWords18 base) (tower : LinkModel.TowerBasis base)
    (index : Nat) (variant : R0P.Variant) :
    let rep := canonicalRep22 base words tower
    ∃ pre : Columns F 10, pre ∈ typedColumns base ∧ ∃ chi : F,
      helperClear23 pre index variant 1 chi ∧ ∃ raw : List Q4,
      helper23 pivot g layout rep pre index variant (rep.symm 1) (rep.symm chi) = .ok raw ∧
      raw.length = 1024 ∧ Semantic.sum raw ≠ Semantic.zero := by
  intro rep
  obtain ⟨pre,typed,chi,clear,nz⟩ := exists_typed_clear_unbalanced base rep index variant
  let raw := List.ofFn (fun k => rep.symm (TraceValidityP.helperR pre index variant 1 chi (layout.phys k)))
  refine ⟨pre,typed,chi,clear,raw,?_,?_,?_⟩
  · simp only [helper23,Equiv.apply_symm_apply,if_pos clear]
    rfl
  · exact List.length_ofFn
  · intro hz
    have hs := helper_raw_sum rep (ComposeFinal52P.addLaw52 base words tower) layout.phys
      (TraceValidityP.helperR pre index variant 1 chi)
    change rep (Semantic.sum raw) = _ at hs
    rw [hz,rep_zero_of_add rep (ComposeFinal52P.addLaw52 base words tower)] at hs
    exact nz hs.symm

#print axioms rep_sum
#print axioms helper_raw_sum
#print axioms exists_helper23_clear_nonzero
end PTOP.ComposeCheckZero
end
