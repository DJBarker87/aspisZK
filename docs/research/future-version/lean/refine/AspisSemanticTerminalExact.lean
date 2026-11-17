import AspisSemanticTerminalSelection
import AspisSemanticCompositionLanes
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] absQM31 arrayAt semanticPublic semanticOpenings
  R0P.SemSource.laneAt R0P.SemSource.eqValue R0P.SemSource.activeAt
  R0P.copyActiveLiteral R0P.copySelectors
/-- Native wrapper at its actual three physical 29-column claim rows. -/
theorem terminal_qm31_model_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic) (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (point : Array aspis_core.field.QM31 10#usize) (c : aspis_core.state_only_prefix.r0.Challenges)
    (cc : ∀ r j, CanonQM31 (arrayAt (arrayAt claims r) j)) (cp : ∀ j, CanonQM31 (arrayAt point j))
    (ct : CanonQM31 c.theta) (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed p o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)
    (SemBFact_evaluate_with_selectors : ∀ (a : Array aspis_core.field.QM31 16#usize) (h1 : aspis_core.field.QM31) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt a j)) → CanonQM31 h1 →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ copy, compositionCopySource p a h1 c.lambda c.chi s=.ok copy ∧
        CanonQM31 copy.residual ∧ CanonQM31 copy.active ∧
        absQM31 copy.residual = (R0P.copyEvaluateWithSelectors (fun j => absQM31 (arrayAt a j))
          (absQM31 h1) (absSelectors s) (absQM31 c.lambda) (absQM31 c.chi)
          p.transition.live_snapshot.next_pair_index.val (absVariant p.variant)).1 ∧
        absQM31 copy.active=R0P.copyActiveLiteral (absSelectors s))
    (pub : r0.Public) (hp : r0.Public.semantic pub=.ok p)
    (czc : ∀ j, CanonQM31 (arrayAt c.zc j)) (cmu : CanonQM31 c.mu)
    (out : aspis_core.field.QM31)
    (h : r0.Public.terminal_qm31 pub claims point c=.ok (.Ok out)) :
    CanonQM31 out ∧ absQM31 out =
      R0P.SemSource.terminalValue (semanticPublic p) (absQM31 c.lambda) (absQM31 c.chi)
        (absQM31 c.theta) (absQM31 c.mu) (fun j => absQM31 (arrayAt c.zc j)) exactPackingBasis
        (fun r j => absQM31 (arrayAt (arrayAt claims r) j))
        (fun j => absQM31 (arrayAt point j)) := by
  obtain ⟨selected,hs,es⟩ := terminal_selected_read claims
  obtain ⟨selected',p',a,m,g,hs',hp',ht⟩ := terminal_qm31_source pub claims point c out h
  have ep : p'=p := Result.ok_injective (hp'.symm.trans hp)
  have ese : selected'=selected := Result.ok_injective (hs'.symm.trans hs)
  subst p' selected'
  have cs : ∀ j, CanonQM31 (arrayAt selected j) := by
    intro j
    have hj : j.val<84 := j.isLt
    have ed := es ⟨j.val/28,by omega⟩ ⟨j.val%28,by omega⟩
    have ei : (⟨28*(j.val/28)+j.val%28,by scalar_tac⟩ : Fin 84#usize.val)=j := by
      apply Fin.ext
      dsimp only
      omega
    rw [ei] at ed
    rw [ed]
    exact cc _ _
  obtain ⟨o,s,hs,_,_,_,_,eo,eu,ev,_,_,co,eqn⟩ := terminal_parts_rows_refines
    ContractMap ContractClone p selected point c.lambda c.chi c.theta cs cp ct ca cw
    SemBFact_public_digest_packed SemBFact_evaluate_with_selectors c.zc c.mu czc cmu out a m g ht
  rw [compositionModelValue_lanes p o s point cp hs] at eqn
  have ez (j : Fin 16) : arrayAt o.z j=arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
    rw [eo]
    simpa only [Fin.mk_val,Nat.mul_zero,Nat.zero_add] using
      es ⟨0,by omega⟩ ⟨j.val,by have := j.isLt; omega⟩
  have eu' (j : Fin 16) : arrayAt o.succ_z j=arrayAt (arrayAt claims ⟨1,by scalar_tac⟩) ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
    rw [eu]
    exact es ⟨1,by omega⟩ ⟨j.val,by have := j.isLt; omega⟩
  have ev' (j : Fin 16) : arrayAt o.xor12_z j=arrayAt (arrayAt claims ⟨2,by scalar_tac⟩) ⟨j.val,by have := j.isLt; scalar_tac⟩ := by
    rw [ev]
    exact es ⟨2,by omega⟩ ⟨j.val,by have := j.isLt; omega⟩
  have eh1 : arrayAt selected ⟨26,by scalar_tac⟩=
      arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨26,by scalar_tac⟩ :=
    es ⟨0,by omega⟩ ⟨26,by omega⟩
  obtain ⟨s',hs',_,_,et,_⟩ := point_selectors_model point cp
  have esi : s'=s := Result.ok_injective (hs'.symm.trans hs)
  subst s'
  let y : Fin 3 → Fin 29 → QM31Exact := fun r j => absQM31 (arrayAt (arrayAt claims r) j)
  have eo' : semanticOpenings o =
      (⟨fun j => y 0 (Fin.castLE (by omega) j),
        fun j => y 1 (Fin.castLE (by omega) j),
        fun j => y 2 (Fin.castLE (by omega) j)⟩ : R0P.Openings QM31Exact) := by
    simp only [semanticOpenings]
    congr 1 <;> funext j
    · rw [ez]
      change absQM31 (arrayAt (arrayAt claims ⟨0,by scalar_tac⟩) ⟨j.val,by have := j.isLt; scalar_tac⟩) = y 0 _
      unfold y
      congr 2 <;> apply Fin.ext <;> rfl
    · rw [eu']
      unfold y
      congr 2 <;> apply Fin.ext <;> rfl
    · rw [ev']
      unfold y
      congr 2 <;> apply Fin.ext <;> rfl
  have eh1' : absQM31 (arrayAt selected ⟨26,by scalar_tac⟩)=y 0 26 := by
    rw [eh1]
    unfold y
    congr 2 <;> apply Fin.ext <;> rfl
  refine ⟨co,?_⟩
  rw [eo',eh1',et] at eqn
  change absQM31 out = R0P.SemSource.terminalValue (semanticPublic p)
    (absQM31 c.lambda) (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
    (fun j => absQM31 (arrayAt c.zc j)) exactPackingBasis y (fun j => absQM31 (arrayAt point j))
  unfold R0P.SemSource.terminalValue R0P.SemSource.activeAt
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact eqn

#print axioms terminal_qm31_model_refines
end AspisRefine.Semantic
