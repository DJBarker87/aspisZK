import ProgrammedKeyCounting

/-! Finite weight functions attached to the interface's list-based law.
No event conditioning; all zero-weight points and duplicate images are allowed. -/
set_option autoImplicit false
noncomputable section
open Classical
open scoped BigOperators
namespace ManySpend.FiniteLaw
open HonestCall
variable {T Z : Type} [Fintype T]

def ofWeights (w : T → ℚ) (nonneg : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1) : Law T where
  weights := Finset.univ.toList.map (fun t => (t,w t))
  nonnegative := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
    exact nonneg t
  normalized := by
    simpa only [List.map_map,Function.comp_def,Finset.sum_map_toList] using total

theorem mass_ofWeights (w : T → ℚ) (nonneg : ∀ t, 0 ≤ w t) (total : ∑ t, w t = 1)
    (event : T → Prop) :
    (ofWeights w nonneg total).mass event = ∑ t, if event t then w t else 0 := by
  simp only [Law.mass,ofWeights,List.map_map,Function.comp_def,Finset.sum_map_toList]

def push (L : Law T) (f : T → Z) : Law Z where
  weights := L.weights.map (fun z => (f z.1,z.2))
  nonnegative := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact L.nonnegative t ht
  normalized := by simpa only [List.map_map,Function.comp_def] using L.normalized

theorem mass_push (L : Law T) (f : T → Z) (event : Z → Prop) :
    (push L f).mass event = L.mass (fun t => event (f t)) := by
  simp only [Law.mass,push,List.map_map,Function.comp_def]

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.mass_ofWeights
#print axioms ManySpend.FiniteLaw.mass_push
