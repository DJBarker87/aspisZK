import SpecAttemptPivot
import LateRowsPivotSpecial

/-! The pivot-parametric specification at the all-false pivot is the existing specification
(`PTOP.SpecAttempt`): equalities of every pivot-dependent definition and the existing
completeness statement recovered from the pivot one. Source helper statements only. -/
noncomputable section
open scoped BigOperators
namespace PTOP.SpecAttemptPivot
open ProtocolRecords FoldCoset EndRecord EarlyRows
open PTOP.SpecAttempt (Public)
open PTOP.LateRowsPivot (URecord)
attribute [local instance] Classical.propDecidable Classical.decEq

variable {F E A B Ch : Type*} [Field F] [Field E]
  [AddCommGroup A] [AddCommGroup B] {n m nq : ℕ}
variable (aSource : A →+ Columns F n) (bSource : B →+ Columns F n)
variable (terminal : (Fin 3 → Fin 17 → F) → List F → Ch → F)
variable (c : Public F E Ch n m nq)

theorem sU_false : sU (fun _ => false) c = PTOP.SpecAttempt.sU c := by
  unfold sU PTOP.SpecAttempt.sU
  exact PTOP.LateRowsPivot.fullU_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma
    c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w

theorem sE_false : sE (fun _ => false) aSource c = PTOP.SpecAttempt.sE aSource c := by
  unfold sE PTOP.SpecAttempt.sE
  exact PTOP.LateRowsPivot.fullE_false c.order c.first c.inactive c.alpha c.nodes c.w aSource

theorem sL_false : sL (fun _ => false) aSource c = PTOP.SpecAttempt.sL aSource c := by
  unfold sL PTOP.SpecAttempt.sL
  exact PTOP.LateRowsPivot.fullL_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma
    c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w aSource

theorem sM_val_false (b : B) :
    (sM (fun _ => false) bSource c b).val = (PTOP.SpecAttempt.sM bSource c b).val := by
  unfold sM PTOP.SpecAttempt.sM
  exact PTOP.LateRowsPivot.fullM_val_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma
    c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w bSource b

theorem sOffset_val_false (T : Columns F n) :
    (sOffset (fun _ => false) c T).val = (PTOP.SpecAttempt.sOffset c T).val := by
  unfold sOffset PTOP.SpecAttempt.sOffset
  exact PTOP.LateRowsPivot.fullOffset_val_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding
    c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w T

theorem sN_false (T : Columns F n) (b : B) :
    sN (fun _ => false) bSource terminal c T b = PTOP.SpecAttempt.sN bSource terminal c T b := by
  unfold sN PTOP.SpecAttempt.sN
  exact PTOP.LateRowsPivot.fullN_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding c.gamma
    c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w terminal c.challenge c.eta bSource T b

theorem weights_false : weights (fun _ => false) c = PTOP.SpecAttempt.weights c := by
  funext j
  unfold weights PTOP.SpecAttempt.weights
  rw [PTOP.LateRowsPivot.functionals_false]
  rfl

theorem sVP_false : sVP (fun _ => false) c = PTOP.SpecAttempt.sVP c := by
  unfold sVP PTOP.SpecAttempt.sVP
  rw [weights_false]
  rfl

theorem sRhs_val_false (u : (sU (fun _ => false) c).range) (u' : (PTOP.SpecAttempt.sU c).range)
    (hu : u.val = u'.val) :
    sRhs (fun _ => false) terminal c u = PTOP.SpecAttempt.sRhs terminal c u' := by
  unfold sRhs PTOP.SpecAttempt.sRhs
  rw [weights_false, hu]
  rfl

theorem geo_false_iff : geo (fun _ => false) c ↔ PTOP.SpecAttempt.geo c := Iff.rfl

theorem specPass_false_iff :
    specPass (fun _ => false) aSource bSource c ↔ PTOP.SpecAttempt.specPass aSource bSource c := by
  unfold specPass PTOP.SpecAttempt.specPass
  rw [sE_false, sL_false, sVP_false]
  have hM : Function.Surjective (sM (fun _ => false) bSource c) ↔
      Function.Surjective (PTOP.SpecAttempt.sM bSource c) :=
    PTOP.LateRowsPivot.fullM_surjective_false c.order c.first c.inactive c.alpha c.shift c.zx c.zy c.embedding
      c.gamma c.kappa c.alpha0 c.alpha1 c.node c.queries c.cx c.cy c.nodes c.w bSource
  rw [hM]
  rfl

theorem boundaryValid_false_iff (T : Columns F n) :
    boundaryValid (fun _ => false) aSource bSource terminal c T ↔
      PTOP.SpecAttempt.boundaryValid aSource bSource terminal c T := by
  unfold boundaryValid PTOP.SpecAttempt.boundaryValid
  simp only [PTOP.LateRowsPivot.sourceColumns_false]
  rfl

theorem value_fst_val_false (T : Columns F n) (p : A × B) :
    (value (fun _ => false) aSource bSource terminal c T p).1.val =
      (PTOP.SpecAttempt.value aSource bSource terminal c T p).1.val := by
  unfold value PTOP.SpecAttempt.value
  simp only [AddSubgroup.coe_add]
  rw [sM_val_false, sOffset_val_false]

theorem value_snd_false (T : Columns F n) (p : A × B) :
    (value (fun _ => false) aSource bSource terminal c T p).2 =
      (PTOP.SpecAttempt.value aSource bSource terminal c T p).2 := by
  unfold value PTOP.SpecAttempt.value
  simp only
  rw [sE_false, sL_false, sN_false]

/-- The existing `PTOP.SpecAttempt.spec_complete`, derived from the pivot theorem at the all-false
pivot. Hypotheses are the existing ones (`geo` carries the existing all-false non-membership). -/
theorem spec_complete_of_pivot (degree : PTOP.SpecAttempt.terminalDegree terminal c)
    (T : Columns F n) (valid : PTOP.SpecAttempt.boundaryValid aSource bSource terminal c T)
    (pass : PTOP.SpecAttempt.specPass aSource bSource c) (a : A) (b : B) :
    PTOP.SpecAttempt.sVP c ((PTOP.SpecAttempt.value aSource bSource terminal c T (a,b)).2) =
      PTOP.SpecAttempt.sRhs terminal c ((PTOP.SpecAttempt.value aSource bSource terminal c T (a,b)).1) := by
  have key := spec_complete (fun _ => false) aSource bSource terminal c degree T
    ((boundaryValid_false_iff aSource bSource terminal c T).mpr valid)
    ((specPass_false_iff aSource bSource c).mpr pass) a b
  rw [sVP_false, value_snd_false] at key
  exact key.trans (sRhs_val_false terminal c _ _ (value_fst_val_false aSource bSource terminal c T (a,b)))

section Laws
variable [Fintype F] [Fintype E] [Fintype A] [Fintype B]

theorem range_mem_false (u : URecord F nq) :
    u ∈ (sU (fun _ => false) c).range ↔ u ∈ (PTOP.SpecAttempt.sU c).range := by
  rw [sU_false]

/-- Support finsets correspond under the identity on values. -/
theorem sum_support_false (g : URecord F nq × V F E n m nq → ℚ) :
    ∑ y ∈ support (fun _ => false) terminal c, g (y.1.val, y.2) =
      ∑ y ∈ PTOP.SpecAttempt.support terminal c, g (y.1.val, y.2) := by
  refine Finset.sum_bij (fun y _ => (⟨⟨y.1.val, (range_mem_false c y.1.val).mp y.1.property⟩, y.2⟩ :
    (PTOP.SpecAttempt.sU c).range × V F E n m nq)) ?_ ?_ ?_ ?_
  · intro y hy
    rw [PTOP.SpecAttempt.mem_support]
    rw [mem_support] at hy
    rw [← sVP_false]
    refine hy.trans ?_
    exact sRhs_val_false terminal c _ _ rfl
  · intro y _ y' _ h
    have h1 := congrArg (fun z => z.1.val) h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1) h2
  · intro y hy
    refine ⟨(⟨⟨y.1.val, (range_mem_false c y.1.val).mpr y.1.property⟩, y.2⟩ :
      (sU (fun _ => false) c).range × V F E n m nq), ?_, rfl⟩
    rw [mem_support]
    rw [PTOP.SpecAttempt.mem_support] at hy
    rw [sVP_false]
    refine hy.trans ?_
    exact (sRhs_val_false terminal c _ _ rfl).symm
  · intro y _
    rfl

theorem card_support_false :
    (support (fun _ => false) terminal c).card = (PTOP.SpecAttempt.support terminal c).card := by
  have := sum_support_false terminal c (fun _ => 1)
  simpa using this

variable {C : Type*} [Fintype C] (issued : C → Public F E Ch n m nq)

theorem specValid_false_iff (T : Columns F n) :
    specValid (fun _ => false) aSource bSource terminal issued T ↔
      PTOP.SpecAttempt.specValid aSource bSource terminal issued T := by
  unfold specValid PTOP.SpecAttempt.specValid
  exact forall_congr' fun i => boundaryValid_false_iff aSource bSource terminal (issued i) T

theorem obs_false (T : Columns F n) (i : C) (a : A) (b : B) :
    obs (fun _ => false) aSource bSource terminal issued T i a b =
      PTOP.SpecAttempt.obs aSource bSource terminal issued T i a b := by
  unfold obs PTOP.SpecAttempt.obs
  by_cases hp : specPass (fun _ => false) aSource bSource (issued i)
  · have hp' := (specPass_false_iff aSource bSource (issued i)).mp hp
    rw [if_pos hp, if_pos hp']
    unfold publish PTOP.SpecAttempt.publish
    rw [value_fst_val_false, value_snd_false]
  · have hp' : ¬ PTOP.SpecAttempt.specPass aSource bSource (issued i) :=
      fun h => hp ((specPass_false_iff aSource bSource (issued i)).mpr h)
    rw [if_neg hp, if_neg hp']

theorem law_false (joint : Columns F n → C → A × B → ℚ) (T : Columns F n) :
    law (fun _ => false) aSource bSource terminal issued joint T =
      PTOP.SpecAttempt.law aSource bSource terminal issued joint T := by
  funext o
  unfold law PTOP.SpecAttempt.law
  simp only [obs_false]

theorem pubLaw_false :
    pubLaw (fun _ => false) aSource bSource terminal issued =
      PTOP.SpecAttempt.pubLaw aSource bSource terminal issued := by
  funext o
  unfold pubLaw PTOP.SpecAttempt.pubLaw
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : specPass (fun _ => false) aSource bSource (issued i)
  · have hp' := (specPass_false_iff aSource bSource (issued i)).mp hp
    rw [if_pos hp, if_pos hp']
    have hs := sum_support_false terminal (issued i)
      (fun y => if (some (i, y) : Output (F:=F) (E:=E) (n:=n) (m:=m) (nq:=nq) (C:=C)) = o then (1:ℚ) else 0)
    rw [card_support_false]
    unfold publish PTOP.SpecAttempt.publish
    rw [hs]
  · have hp' : ¬ PTOP.SpecAttempt.specPass aSource bSource (issued i) :=
      fun h => hp ((specPass_false_iff aSource bSource (issued i)).mpr h)
    rw [if_neg hp, if_neg hp']

/-- The existing `PTOP.SpecAttempt.spec_public_sampler`, derived from the pivot theorem. -/
theorem spec_public_sampler_of_pivot
    (degree : ∀ i, PTOP.SpecAttempt.terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, PTOP.SpecAttempt.specValid aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T : Columns F n) (valid : PTOP.SpecAttempt.specValid aSource bSource terminal issued T) :
    PTOP.SpecAttempt.law aSource bSource terminal issued joint T =
      PTOP.SpecAttempt.pubLaw aSource bSource terminal issued := by
  have key := spec_public_sampler (fun _ => false) aSource bSource terminal issued degree joint
    (fun T' hT' => productLaw T' ((specValid_false_iff aSource bSource terminal issued T').mp hT')) T
    ((specValid_false_iff aSource bSource terminal issued T).mpr valid)
  rw [law_false, pubLaw_false] at key
  exact key

/-- The existing `PTOP.SpecAttempt.spec_field_privacy`, derived from the pivot theorem. -/
theorem spec_field_privacy_of_pivot
    (degree : ∀ i, PTOP.SpecAttempt.terminalDegree terminal (issued i))
    (joint : Columns F n → C → A × B → ℚ)
    (productLaw : ∀ T, PTOP.SpecAttempt.specValid aSource bSource terminal issued T →
      ∀ i p, joint T i p = (1/(Fintype.card C:ℚ)) *
        (1/(Fintype.card A:ℚ)) * (1/(Fintype.card B:ℚ)))
    (T T' : Columns F n)
    (valid : PTOP.SpecAttempt.specValid aSource bSource terminal issued T)
    (valid' : PTOP.SpecAttempt.specValid aSource bSource terminal issued T') :
    PTOP.SpecAttempt.law aSource bSource terminal issued joint T =
      PTOP.SpecAttempt.law aSource bSource terminal issued joint T' :=
  (spec_public_sampler_of_pivot aSource bSource terminal issued degree joint productLaw T valid).trans
    (spec_public_sampler_of_pivot aSource bSource terminal issued degree joint productLaw T' valid').symm

end Laws

end PTOP.SpecAttemptPivot
#print axioms PTOP.SpecAttemptPivot.sU_false
#print axioms PTOP.SpecAttemptPivot.sE_false
#print axioms PTOP.SpecAttemptPivot.sL_false
#print axioms PTOP.SpecAttemptPivot.sM_val_false
#print axioms PTOP.SpecAttemptPivot.sOffset_val_false
#print axioms PTOP.SpecAttemptPivot.sN_false
#print axioms PTOP.SpecAttemptPivot.weights_false
#print axioms PTOP.SpecAttemptPivot.sVP_false
#print axioms PTOP.SpecAttemptPivot.sRhs_val_false
#print axioms PTOP.SpecAttemptPivot.specPass_false_iff

#print axioms PTOP.SpecAttemptPivot.boundaryValid_false_iff
#print axioms PTOP.SpecAttemptPivot.value_fst_val_false
#print axioms PTOP.SpecAttemptPivot.value_snd_false
#print axioms PTOP.SpecAttemptPivot.spec_complete_of_pivot
#print axioms PTOP.SpecAttemptPivot.sum_support_false
#print axioms PTOP.SpecAttemptPivot.card_support_false
#print axioms PTOP.SpecAttemptPivot.specValid_false_iff
#print axioms PTOP.SpecAttemptPivot.obs_false
#print axioms PTOP.SpecAttemptPivot.law_false
#print axioms PTOP.SpecAttemptPivot.pubLaw_false
#print axioms PTOP.SpecAttemptPivot.spec_public_sampler_of_pivot
#print axioms PTOP.SpecAttemptPivot.spec_field_privacy_of_pivot
