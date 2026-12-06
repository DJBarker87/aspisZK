import AspisWeightsNew
import AspisWeightsFactoredLibra
import AspisWeightsLibraAt
import AspisWeightsKappaSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisV8R15.ExactTowerBase AspisWideTower AspisRefine.Relation
open scoped BigOperators
attribute [local irreducible] absE absQM31
noncomputable section

def weightsRowContraction (self : weights.Weights) (a0 a1 : WideExact)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) (k : Fin 5) : WideExact :=
  AspisWeightsFactors.scalarFactor a0 (fun m => algebraMap QM31Exact WideExact (weightsFactorAbs self.factors k 0 m)) *
  AspisWeightsFactors.scalarFactor a1 (fun m => algebraMap QM31Exact WideExact (weightsFactorAbs self.factors k 1 m)) *
  algebraMap QM31Exact WideExact (∏ d : Fin 3, ∑ m : Fin 4,
    absQM31 (arrayAt (arrayAt digits d) m) * weightsFactorAbs self.factors k ⟨d.val+2,by omega⟩ m)

def weightsLibraSum (extra : Array aspis_core.field.QM31 2#usize)
    (a0 a1 : WideExact) (eq : Array aspis_core.field.QM31 64#usize) : WideExact :=
  ∑ j : Fin 4, algebraMap QM31Exact WideExact (absQM31 (arrayAt eq ⟨j.val,by scalar_tac⟩)) *
    AspisWeightsLibra.factored a0 a1
      (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨0,by scalar_tac⟩)))
      (algebraMap QM31Exact WideExact (absQM31 (arrayAt extra ⟨1,by scalar_tac⟩))) j

def weightsComputedParts (self : weights.Weights) (a0 a1 : WideExact)
    (eq : Array aspis_core.field.QM31 64#usize)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) : Fin 7 → WideExact :=
  Function.update (Function.update
    (weightsRowsTail (weightsRowContraction self a0 a1 digits) 5 0 (fun _ => 0)) 0
    (AspisWeightsInactive.groupedInactiveTensor a0 a1
      (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j))))) 4
    (weightsLibraSum self.extra a0 a1 eq)

theorem weights_row_value_powers
    (self : weights.Weights) (ap0 ap1 : Array aspis_core.field.wide_exact.WideExact 4#usize)
    (a0 a1 : WideExact)
    (e0 : ∀ j : Fin 4, absE (arrayAt ap0 j) = a0^j.val)
    (e1 : ∀ j : Fin 4, absE (arrayAt ap1 j) = a1^j.val)
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize) (k : Fin 5) :
    weightsRowValue self ap0 ap1 digits k = weightsRowContraction self a0 a1 digits k := by
  unfold weightsRowValue weightsRowContraction weightsFactorAbs
  rw [weights_scalar_value_powers _ ap0 a0 e0,weights_scalar_value_powers _ ap1 a1 e1]

/-- Complete canonical S2 mle_at execution; no success of any dot, constructor
identity, powers identity or component output is assumed. -/
theorem weights_mle_at_refines
    (self : weights.Weights) (hv : self.variant = transport.Variant.S2)
    (hf : weightsFactorCanon self.factors) (hx : ∀ j, CanonQM31 (arrayAt self.extra j))
    (a0 a1 kappa : aspis_core.field.wide_exact.WideExact)
    (h0 : CanonE a0) (h1 : CanonE a1) (hk : CanonE kappa)
    (eq : Array aspis_core.field.QM31 64#usize) (he : ∀ j, CanonQM31 (arrayAt eq j))
    (digits : Array (Array aspis_core.field.QM31 4#usize) 3#usize)
    (hd : ∀ d m, CanonQM31 (arrayAt (arrayAt digits d) m)) :
    ∃ z, weights.Weights.mle_at self (Array.to_slice (Array.make 2#usize [a0,a1])) kappa eq digits =
      .ok (.Ok z) ∧ CanonE z ∧ absE z =
      ∑ j : Fin 7, absE kappa^j.val * weightsComputedParts self (absE a0) (absE a1) eq digits j := by
  obtain ⟨p0,hp0,cp0⟩ := powers_refines 4#usize (by scalar_tac) a0 h0
  obtain ⟨p1,hp1,cp1⟩ := powers_refines 4#usize (by scalar_tac) a1 h1
  let parts := Array.repeat 7#usize aspis_core.field.wide_exact.WideExact.ZERO
  have cparts : ∀ j, CanonE (arrayAt parts j) := by
    intro j
    simp only [parts,weights_array_repeat_at]
    exact e_zero_canon
  obtain ⟨rows,hrows,crows,erows⟩ := weights_product_rows_refines self hf p0 p1
    (fun j => (cp0 j).1) (fun j => (cp1 j).1) digits hd parts cparts
  obtain ⟨groups,hgroups,cgroups,egroups⟩ := weights_inactive_groups_refines eq he
  obtain ⟨inactive,hinactive,cinactive,einactive⟩ := weights_inactive_tensor_refines p0 p1
    (fun j => (cp0 j).1) (fun j => (cp1 j).1) groups cgroups
  have einactive' : absE inactive = AspisWeightsInactive.groupedInactiveTensor (absE a0) (absE a1)
      (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j))) := by
    rw [einactive,weights_inactive_value_powers p0 p1 (absE a0) (absE a1)
      (fun j => (cp0 j).2) (fun j => (cp1 j).2)]
    have hgroups' : (fun g => algebraMap QM31Exact WideExact (absQM31 (arrayAt groups g))) =
        AspisWeightsInactive.groupSum (fun j => algebraMap QM31Exact WideExact (absQM31 (arrayAt eq j))) := by
      funext g
      rw [egroups,weights_group_sum_embed]
    unfold AspisWeightsInactive.groupedInactiveTensor
    apply congrArg (AspisWeightsComponents.inactiveTensor (absE a0) (absE a1))
    funext b a
    apply congrArg (fun g => AspisWeightsInactive.maskColumn g ⟨4*b.val+a.val,by omega⟩)
    exact hgroups' 
  obtain ⟨w,hw,cw,ew⟩ := weights_factored_s2_libra_refines p0 p1
    (fun j => (cp0 j).1) (fun j => (cp1 j).1) (absE a0) (absE a1)
    (fun j => (cp0 j).2) (fun j => (cp1 j).2) self.extra hx
  obtain ⟨libra,hlibra,clibra,elibra⟩ := weights_libra_at_refines w eq cw he
  have elibra' : absE libra = weightsLibraSum self.extra (absE a0) (absE a1) eq := by
    rw [elibra]
    unfold weightsLibraSum
    apply Finset.sum_congr rfl
    intro j _
    rw [ew]
    exact mul_comm _ _
  let final := Aeneas.Std.Array.set (Aeneas.Std.Array.set rows 0#usize inactive) 4#usize libra
  have cfinal : ∀ j, CanonE (arrayAt final j) := by
    intro j
    simp only [final,arrayAt_set]
    split
    · exact clibra
    · split <;> first | exact cinactive | exact crows j
  obtain ⟨z,hz,cz,ez⟩ := weights_kappa_sum_refines kappa hk final cfinal
  refine ⟨z,?_,cz,?_⟩
  · have hlen : Slice.len (Array.to_slice (Array.make 2#usize [a0,a1])) = 2#usize := by
      apply UScalar.val_eq_imp
      simp [Slice.len,Array.to_slice]
    simp only [weights.Weights.mle_at,hv,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      transport.Variant.Insts.CoreCmpPartialEqVariant,
      transport.Variant.Insts.CoreCmpPartialEqVariant.eq,transport.Variant.read_discriminant]
    dsimp only [parts] at hrows
    dsimp only [final] at hz
    simp [hlen,Slice.index_usize,Array.to_slice,hp0,hp1,hrows,hgroups,hinactive,
      core.result.Result.Insts.CoreOpsTry.branch,array_mut_at rows 0#usize (by scalar_tac),
      hw,hlibra,weights_array_update (Aeneas.Std.Array.set rows 0#usize inactive) 4#usize (by scalar_tac) libra,
      hz,Bind.bind]
  · rw [ez]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have erows' : (fun j : Fin 7 => absE (arrayAt rows j)) =
        weightsRowsTail (weightsRowContraction self (absE a0) (absE a1) digits) 5 0 (fun _ => 0) := by
      rw [erows]
      have hr : weightsRowValue self p0 p1 digits = weightsRowContraction self (absE a0) (absE a1) digits := by
        funext k
        exact weights_row_value_powers self p0 p1 _ _ (fun j => (cp0 j).2) (fun j => (cp1 j).2) digits k
      rw [hr]
      congr 1
      funext j
      simp only [parts,weights_array_repeat_at,absE_zero]
    simp only [final,arrayAt_set,show (4#usize).val = 4 from by scalar_tac,
      show (0#usize).val = 0 from by scalar_tac]
    unfold weightsComputedParts
    by_cases hj4 : j = 4
    · subst j
      simp [elibra']
    · have hj4' : j.val ≠ 4 := fun h => hj4 (Fin.ext h)
      by_cases hj0 : j = 0
      · subst j
        simp [einactive']
      · have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        simp [hj4,hj4',hj0,hj0',← erows']

#print axioms weights_row_value_powers
#print axioms weights_mle_at_refines
end
end AspisRefine
