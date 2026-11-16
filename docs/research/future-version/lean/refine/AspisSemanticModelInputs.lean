import AspisSemanticScalarKernel
import AspisSemanticSelectors
import R0P.Digest
import R0P.Poseidon
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Coordinate abstraction of the native semantic input; no validity is asserted. -/
def semanticBase (x : aspis_core.field.M31) : QM31Exact := ⟨⟨absM31 x,0⟩,0⟩

def semanticDigest (a : Array aspis_core.field.M31 8#usize) : R0P.Digest QM31Exact :=
  fun j => semanticBase (arrayAt a j)

def semanticPublic (p : SemanticPublic) : R0P.Public QM31Exact := {
  pool := p.pool.val.map (fun b => ⟨b.val,by scalar_tac⟩)
  deploymentDomain := p.deployment_domain.val.map (fun b => ⟨b.val,by scalar_tac⟩)
  destination := p.destination.map (fun a => a.val.map (fun b => ⟨b.val,by scalar_tac⟩))
  variant := absVariant p.variant
  anchor := semanticDigest p.anchor
  nullifier := semanticDigest p.nullifier
  assetId := semanticBase p.asset_id
  recipient := p.recipient.map semanticDigest
  change := semanticDigest p.change
  withdrawalAmount := p.withdrawal_amount.map semanticBase
  nextPairIndex := p.transition.live_snapshot.next_pair_index.val
  snapshotFrontier := fun j => semanticDigest (arrayAt p.transition.live_snapshot.frontier j)
  nextRoot := semanticDigest p.transition.candidate_afterstate.next_root
  nextFrontier := fun j => semanticDigest (arrayAt p.transition.candidate_afterstate.next_frontier j) }

def semanticOpenings (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) :
    R0P.Openings QM31Exact :=
  ⟨fun j => absQM31 (arrayAt o.z j),fun j => absQM31 (arrayAt o.succ_z j),
    fun j => absQM31 (arrayAt o.xor12_z j)⟩

/-- Existing model digest family evaluated at the native tensor row selector. -/
def semanticDigestGroup (p : SemanticPublic)
    (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (g : Fin 2) : QM31Exact :=
  R0P.poseidonPackingFormula (⟨AspisWideTower.cm31I,0⟩ : QM31Exact) AspisWideTower.wideU
    (fun k : Fin 4 => R0P.publicDigestLanes (semanticPublic p) (semanticOpenings o)
      (R0P.copySelectorRow (absSelectors s)) ⟨4*g.val+k.val,by have := g.isLt; have := k.isLt; omega⟩)

#print axioms semanticBase
#print axioms semanticDigest
#print axioms semanticPublic
#print axioms semanticOpenings
#print axioms semanticDigestGroup
end AspisRefine.Semantic
