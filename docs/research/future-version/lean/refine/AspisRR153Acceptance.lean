import AspisRR153Fixture
import AspisRR153Recovery
import AspisRR153Obstruction
import AspisRR153Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round153.Bare
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147 Round151
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- The complete corrected premise conjunction holds in one finite experiment. -/
theorem joint_satisfier :
Round151.PathCertificate S (0:A) 1 1 pre honest post det e id
    (fun _ _ => ()) (fun _ _ => Finset.univ) (fun _ _ _ => Finset.univ)
    coins slots windows (widths 1 1) ∧
    (∀ (x : X) (u : U),
    E (freshView S x (ti x u) pre (honest (ci x u)) post) →
    ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
      ∃ j ∈ (Finset.univ : Finset (Unit ⊕ Unit)), u j ∈ windows j i) ∧
    (∀ (x : X) (u : U), leftCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1 ∧
      rightCount (Finset.univ : Finset (Unit ⊕ Unit)) ≤ 1) ∧
    (1 < Fintype.card A ∧ 1 < Fintype.card A) ∧
    Round149.Addressing S (0:A) pre honest emptyAnswers emptyAnswers emptyCoins emptyCoins := by
  exact ⟨certificate,event_cover,(fun (_ : X) (_ : U) => ⟨by decide,by decide⟩),⟨by decide,by decide⟩,addressing⟩

theorem actual_no_hidden (H : I → A) (c : Unit → A) :
    ¬HiddenEvent S det (Round146.actual H pre (honest c) post) := by
  rw [Round146.actual_plain]
  simp [HiddenEvent,Round143.actual,Round146.erase,honest,pre,post,eval,
    Round139.Hidden,Round139.freshCache,Round139.cache,put,S,source,bare,det]

theorem all_masses :
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score E (Round146.actual H pre (honest c) post))) = 1/8 ∧
    mean (fun c : Unit → A => mean (fun H : I → A =>
      Round146.score (HiddenEvent S det) (Round146.actual H pre (honest c) post))) = 0 ∧
    Round149.mass (fun q : Round149.Space I A Unit A 1 =>
      Round146.Bad S q.2.1 (Round141.extend 0 q.2.2) pre (honest q.1)) = 0 ∧
    (1:ℚ)*(1*1/(8-1)+1*1/(8-1)) + (0+0)/8 + (0+0)/8 = 2/7 := by
  refine ⟨actual_mass,?_,?_,by norm_num⟩
  · simp only [Round146.score,Round146.Core.score,actual_no_hidden,ite_false,mean_const]
  · unfold Round149.mass
    simp only [safe,ite_false,mean_const]

/-- An event with no selected-coordinate window cannot pass the event-cover
clause even when all the producer's structural premises for another event hold. -/
theorem uncovered_event :
    ¬(∀ x u, (True : Prop) →
      ∃ i a, (i,a) ∈ (freshView S x (ti x u) pre (honest (ci x u)) post).2.2.1 ∧
        ∃ j ∈ (∅ : Finset (Unit ⊕ Unit)), u j ∈ windows j i) := by
  intro h
  obtain ⟨i,a,_,j,hj,_⟩ := h (fun _ => 0) (fun j => by cases j <;> exact 0) trivial
  simpa using hj

#print axioms joint_satisfier
#print axioms actual_no_hidden
#print axioms all_masses
#print axioms uncovered_event
end AspisRR.Round153.Bare
