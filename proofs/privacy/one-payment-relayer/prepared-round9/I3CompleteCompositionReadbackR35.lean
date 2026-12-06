import CompilerRowEmptyRootR35
import CompilerRowMapRows35b
import I3CompositionCalls
import I3PoseidonSelectorsReadback
import I3MapInternalSpecialization
import I3SelectedOpening0
import I3SelectedOpening1
import I3SelectedOpening2
import I3SelectedOpening3
import I3CompleteCompositionModel
import I3SemanticPackedTotal
import I3ProjectedOracleReadback
import I3SelectorsTotal
import I3SemanticPackedTotalR35
import I3FeeBundlesS7
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem complete_composition_polynomial_r35 (platform : I1.PlatformWord64)
    (mapRow : MapRows35S7) (cloneRow : StdRangeCloneUsize19)
    (sp : DigestPublic) (cpub : DigestPublicCanonicalS7 sp)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta comp g h1 active : aspis_core.field.QM31)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (cc : ∀ q ∈ claims.val, CanonQM31 q) (cpoint : ∀ q ∈ point.val, CanonQM31 q)
    (clambda : CanonQM31 lambda) (cchi : CanonQM31 chi) (ctheta : CanonQM31 theta)
    (ca : CanonM31 sp.asset_id) (cw : CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32))
    (p coord : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ep : ∀ j, j < 84 → (p j).eval x=absQM31 claims[j]!)
    (ecoord : ∀ j, j < 10 → (coord j).eval x=absQM31 point[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts sp claims point lambda chi theta=
      ok (.Ok (comp,c1,mask,g,h1,active))) :
    CanonQM31 comp ∧ CanonQM31 h1 ∧ CanonQM31 active ∧
      absQM31 comp=(completeCompositionPolynomial sp lambda (absQM31 chi) (absQM31 theta) p coord).eval x ∧
      absQM31 h1=(p 26).eval x ∧
      absQM31 active=(activePrefixPolynomial (pointHighPolynomial coord) (pointLowPolynomial coord) 64).eval x := by
  obtain ⟨a,a1,a2,maskOnly,selectors,sops,poseidon,semantic,helper,variant,copy,prepared,middle,final,gg,
    ha,ha1,ha2,hm,hs,hso,hposeidon,hsem,hh,hv,hcopy,hprep,hmid,hfin,hg,heq⟩ :=
      composition_parts_calls sp claims point lambda chi theta comp g h1 active c1 mask success
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨ecomp,ec1,emask,eg,eh1,eact⟩
  obtain ⟨c0,e0⟩ := selected_opening_0_polynomial platform claims cc p x ep a ha
  obtain ⟨c1,e1⟩ := selected_opening_1_polynomial platform claims cc p x ep a1 ha1
  obtain ⟨c2,e2⟩ := selected_opening_2_polynomial platform claims cc p x ep a2 ha2
  have ez0 : ∀ j, (selectedOpeningPolynomial p 0 j).eval x=absQM31 a[j]! :=
    guarded_polynomial_readback a (fun j => p (0*28+j)) x (by intro j hj; simpa using (e0 j hj).symm)
  have ez1 : ∀ j, (selectedOpeningPolynomial p 1 j).eval x=absQM31 a1[j]! :=
    guarded_polynomial_readback a1 (fun j => p (1*28+j)) x (by intro j hj; simpa using (e1 j hj).symm)
  have ez2 : ∀ j, (selectedOpeningPolynomial p 2 j).eval x=absQM31 a2[j]! :=
    guarded_polynomial_readback a2 (fun j => p (2*28+j)) x (by intro j hj; simpa using (e2 j hj).symm)
  obtain ⟨ch,cl,eh,el⟩ := selectors_polynomial_total platform point selectors cpoint coord x
    (by intro j hj; simpa only [Array.getElem!_Nat_eq] using ecoord j hj) (by simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point] using hs)
  have eh' := fun j => (eh j).symm
  have el' := fun j => (el j).symm
  obtain ⟨elocal,cb,eb⟩ := poseidon_selectors_polynomial cloneRow selectors sops ch (pointHighPolynomial coord) x
    (fun j _ => eh' j) hso
  obtain ⟨cp,eposeidon⟩ := projected_poseidon_oracle_polynomial platform
    (mapRow.extensionLimbs) (mapRow.addSum) (mapRow.internal)
    (mapRow.prepareThree) {z:=a,succ_z:=a1,xor12_z:=a2} sops poseidon c0 c1 c2
    (by rw [elocal]; exact cl) cb (selectedOpeningPolynomial p 0) (selectedOpeningPolynomial p 1) (selectedOpeningPolynomial p 2)
    (pointLowPolynomial coord) (highRangePolynomial (pointHighPolynomial coord) 0 57) x
    (fun j _ => ez0 j) (fun j _ => ez1 j) (fun j _ => ez2 j)
    (by intro j hj; rw [elocal]; exact el' j) eb.symm hposeidon
  obtain ⟨csem,esem⟩ := semantic_packed_polynomial_r35 platform cloneRow mapRow mapRow.partialScale sp cpub.fee cpub {z:=a,succ_z:=a1,xor12_z:=a2}
    selectors semantic ca cw ch cl c0 c1 c2 (pointHighPolynomial coord) (pointLowPolynomial coord)
    (selectedOpeningPolynomial p 0) (selectedOpeningPolynomial p 1) (selectedOpeningPolynomial p 2)
    x eh' el' (fun j _ => ez0 j) (fun j _ => ez1 j) (fun j _ => ez2 j) hsem
  obtain ⟨chelper,ehelper⟩ := selected_claim_polynomial platform claims cc 0#usize 26#usize (by decide) (by decide) p x ep helper hh
  have ev := copy_variant_readback sp.variant variant hv
  obtain ⟨ccopy,cactive,ecopy,eactive⟩ := copy_oracle_polynomial platform a helper lambda chi selectors
    sp.transition.live_snapshot.next_pair_index variant copy c0 chelper clambda cchi ch cl
    (pointHighPolynomial coord) (pointLowPolynomial coord) (selectedOpeningPolynomial p 0) (p 26) x
    ez0 (by simpa using ehelper.symm) eh' el' hcopy
  have prep := returned_total (prepare_qm31 theta ctheta) hprep
  obtain ⟨co,eo⟩ := composition_folds_polynomial platform semantic poseidon prepared (absQM31 theta) copy.residual middle final
    csem cp prep ccopy _ _ _ x ecopy.symm esem (fun i hi => (eposeidon ⟨i,hi⟩).symm) hmid hfin
  rw [ecomp,eh1,eact]
  refine ⟨co,chelper,cactive,?_,by simpa using ehelper,eactive⟩
  simpa only [completeCompositionPolynomial,assembledCompositionPolynomial,ev] using eo

#print axioms complete_composition_polynomial_r35
end I3
