import AspisSemanticPackedModel
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Complete source-to-model packing at the actual point, consuming the
separately owned public-digest kernel fact. -/
theorem semantic_packed_model_refines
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
    (hfee : p.fee_amount.val < 2 ^ 30)
    (SemBFact_public_digest_packed : ∃ digests : Array aspis_core.field.QM31 2#usize,
      public_digest_packed p o s = .ok digests ∧
      (∀ j, CanonQM31 (arrayAt digests j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup p o s j)) :
    ∃ out, semantic_packed p o s = .ok out ∧
      (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j, absQM31 (arrayAt out j)=R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
        (fun k => R0P.SemSource.scalarLaneAt (semanticPublic p) (semanticOpenings o)
          (R0P.SemSource.selAt (fun j => absQM31 (arrayAt point j))) (4*j.val+k.val))) := by
  obtain ⟨s1,h1,ch,cl,_,_⟩ := point_selectors_model point cp
  have es : s1=s := Result.ok_injective (h1.symm.trans hs)
  subst s1
  obtain ⟨out,ho,co,eo⟩ := semantic_packed_refines ContractMap ContractClone p o s
    ch cl cz cu cv ca cw hfee SemBFact_public_digest_packed
  refine ⟨out,ho,co,?_⟩
  intro j
  exact (eo j).trans (semanticPackedValue_model p o point s cp hs j.val)

#print axioms semantic_packed_model_refines
end AspisRefine.Semantic
