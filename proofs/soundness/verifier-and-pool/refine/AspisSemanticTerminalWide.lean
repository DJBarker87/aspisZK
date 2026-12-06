import AspisSemanticTerminalExact
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal
/-- The native terminal wrapper in the existing wide carrier and concrete basis. -/
theorem terminal_qm31_wide_refines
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
    CanonQM31 out ∧ maskEmbed (absQM31 out) =
      R0P.SemSource.terminalValue (AspisR1.SpendDataMap.mapPublic maskEmbed (semanticPublic p))
        (maskEmbed (absQM31 c.lambda)) (maskEmbed (absQM31 c.chi))
        (maskEmbed (absQM31 c.theta)) (maskEmbed (absQM31 c.mu))
        (fun j => maskEmbed (absQM31 (arrayAt c.zc j))) AspisR1.ConcretePackBasis.basis
        (fun r j => maskEmbed (absQM31 (arrayAt (arrayAt claims r) j)))
        (fun j => maskEmbed (absQM31 (arrayAt point j))) := by
  obtain ⟨co,eo⟩ := terminal_qm31_model_refines ContractMap ContractClone p claims point c
    cc cp ct ca cw SemBFact_public_digest_packed SemBFact_evaluate_with_selectors pub hp czc cmu out h
  refine ⟨co,?_⟩
  exact (congrArg maskEmbed eo).trans (terminalValue_wide (semanticPublic p)
    (absQM31 c.lambda) (absQM31 c.chi) (absQM31 c.theta) (absQM31 c.mu)
    (fun j => absQM31 (arrayAt c.zc j)) (fun r j => absQM31 (arrayAt (arrayAt claims r) j))
    (fun j => absQM31 (arrayAt point j)))

#print axioms terminal_qm31_wide_refines
end AspisRefine.Semantic
