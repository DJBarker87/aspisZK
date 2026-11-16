import AspisSemanticExactPacking
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Full native packing into the existing model's semantic branch of laneAt.
semanticPackedLane_scalar identifies its Boolean-row specialization. -/
theorem semantic_packed_laneAt_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (point : Array aspis_core.field.QM31 10#usize)
    (cp : ∀ j, CanonQM31 (arrayAt point j))
    (hs : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=.ok s)
    (cz : ∀ j, CanonQM31 (arrayAt o.z j)) (cu : ∀ j, CanonQM31 (arrayAt o.succ_z j))
    (cv : ∀ j, CanonQM31 (arrayAt o.xor12_z j))
    (ca : CanonM31 p.asset_id)
    (cw : CanonM31 (core.option.Option.unwrap_or p.withdrawal_amount 0#u32))
    (SemBFact_public_digest_packed : ∃ digests : Array aspis_core.field.QM31 2#usize,
      public_digest_packed p o s = .ok digests ∧
      (∀ j, CanonQM31 (arrayAt digests j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)) :
    ∃ out, semantic_packed p o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=
        R0P.SemSource.laneAt (semanticPublic p) 0 0 exactPackingBasis (semanticOpenings o) 0
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) ⟨4+j.val,by have := j.isLt; scalar_tac⟩) := by
  obtain ⟨out,ho,co,eo⟩ := semantic_packed_model_refines ContractMap ContractClone p o s point cp hs
    cz cu cv ca cw SemBFact_public_digest_packed
  refine ⟨out,ho,co,?_⟩
  intro j
  rw [semantic_laneAt_scalar]
  exact eo j

#print axioms semantic_packed_laneAt_refines
end AspisRefine.Semantic
