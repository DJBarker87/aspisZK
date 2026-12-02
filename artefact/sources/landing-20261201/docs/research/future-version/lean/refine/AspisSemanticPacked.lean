import AspisSemanticScalarFinish
import AspisSemanticDigestInsert
import AspisSemanticModelInputs
import AspisSemanticScheduleAccumulate
import AspisSemanticPathAccumulate
import AspisSemanticValueAccumulate
import AspisSemanticOccupancyAccumulate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal
attribute [local irreducible] packedWindow scheduleInitialValues scheduleAbsorptionValues
  R0P.pathLanes R0P.valueRange R0P.occupancyLanesLiteral R0P.assetScalarLanes
  semanticDigestGroup

/-- Literal source factoring, including the unchanged opaque map calls. -/
noncomputable def semanticPackedSource (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    Result (Array aspis_core.field.QM31 24#usize) := do
  let a ← add_schedule_lanes (Array.repeat 24#usize aspis_core.field.QM31.ZERO) p o s
  let b ← add_path_lanes a o s
  let c ← add_value_lanes p.fee_amount b o s
  let d ← add_occupancy_lanes c p o s
  let digests ← public_digest_packed p o s
  let e ← digestInsertSource d digests
  scalarFinishSource e p o s

theorem semantic_packed_factor (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors) :
    semantic_packed p o s=semanticPackedSource p o s := by
  simp only [semantic_packed,semanticPackedSource,digestInsertSource,scalarFinishSource,bind_tc_eq,Aeneas.Std.bind_assoc,lift,bind_ok]

/-- The exact tensor expression proved by the native accumulation consumers.
The schedule uses its named source tensor formula; identification with the
model marginals is a separate point-selector obligation. -/
def semanticPackedValue (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (j : Nat) : QM31Exact :=
  let row := R0P.copySelectorRow (absSelectors s)
  let model := semanticOpenings o
  let weight := ((0+row 1008)+row 1010)+row 1012
  let path := highSum s 57 6 *
    (((absQM31 (arrayAt s.low ⟨1,by scalar_tac⟩)+absQM31 (arrayAt s.low ⟨5,by scalar_tac⟩))+
      absQM31 (arrayAt s.low ⟨9,by scalar_tac⟩))+absQM31 (arrayAt s.low ⟨13,by scalar_tac⟩))
  let asset := model.z 1-semanticBase p.asset_id
  let withdrawal := model.z 10-semanticBase (core.option.Option.unwrap_or p.withdrawal_amount 0#u32)
  (((((((((packedWindow (List.ofFn (scheduleInitialValues p.variant o s)) 0 j+
    packedWindow (List.ofFn (scheduleAbsorptionValues p.variant o s)) 16 j)+
    packedWindow (R0P.pathLanes path model) 32 j)+
    weight*packedWindow (R0P.valueRange model) 49 j)+
    row 1014*packedWindow (R0P.feePartialRange model) 49 j)+
    packedWindow [row 1014*((model.z 0-model.z 1)-model.z 2),
      row 1014*((model.succ 0-model.succ 1)-(p.fee_amount.val : QM31Exact))] 82 j)+
    packedWindow (R0P.occupancyLanesLiteral (row 1017) (row 1018)
      (R0P.occupancyExpected (absVariant p.variant)) model.z) 0 j)+
    (if j=21 then semanticDigestGroup p o s 0 else 0))+
    (if j=22 then semanticDigestGroup p o s 1 else 0))+
    packedWindow (R0P.assetScalarLanes (absVariant p.variant) (core.option.Option.is_some p.withdrawal_amount)
      (row 44*asset) (row 508*asset) (row 460*asset) (row 1010*withdrawal)) 92 j)

/-- Complete native semantic_packed, conditional only on the separately owned
digest kernel and the actual arithmetic/library input domains. -/
theorem semantic_packed_refines
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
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
      (∀ j, absQM31 (arrayAt out j)=semanticPackedValue p o s j.val) := by
  let zero := Array.repeat 24#usize aspis_core.field.QM31.ZERO
  have cp : ∀ j, CanonQM31 (arrayAt zero j) := by
    intro j
    simp only [zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate]
    exact qm31_zero_canon
  obtain ⟨a,ha,cca,ea⟩ := add_schedule_refines ContractClone p o s zero ch cl cz cp
  obtain ⟨b,hb,ccb,eb⟩ := add_path_refines ContractClone o s a ch cl cz cu cca
  have cfee : CanonM31 p.fee_amount := by
    have hlt := hfee
    rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hlt
    change p.fee_amount.val < 2147483647
    omega
  obtain ⟨c,hc,ccc,ec⟩ := add_value_refines ContractMap p.fee_amount cfee o s b ch cl cz cu cv ccb
  obtain ⟨d,hd,ccd,ed⟩ := add_occupancy_refines p o s c ch cl cz ccc
  obtain ⟨digests,hdig,cdig,edig⟩ := SemBFact_public_digest_packed
  obtain ⟨e,he,cce,ee⟩ := digest_insert_refines d digests ccd cdig
  obtain ⟨out,ho,co,eo⟩ := scalar_finish_refines p o s e ch cl cz cce ca cw
  refine ⟨out,?_,co,?_⟩
  · rw [semantic_packed_factor]
    dsimp only [zero] at ha
    simp only [semanticPackedSource,ha,hb,hc,hd,hdig,he,ho,bind_tc_eq,bind_ok]
  · intro j
    rw [eo,ee,ed,ec,eb,ea,feePartialRange_model]
    have ez : absQM31 (arrayAt zero j)=0 := by
      simp only [zero,arrayAt,Array.repeat,Array.from_val,List.getElem_replicate,absQM31_zero]
    rw [ez,zero_add,edig ⟨0,by omega⟩,edig ⟨1,by omega⟩]
    dsimp only [semanticPackedValue,semanticOpenings,semanticBase]
    rfl

#print axioms semantic_packed_factor
#print axioms semanticPackedValue
#print axioms semantic_packed_refines
end AspisRefine.Semantic
