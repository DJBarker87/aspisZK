import ArithMaskStream
import Rows11
noncomputable section
namespace V2.Coupling.Fifteen.Arith
open Aeneas Aeneas.Std AspisV2Prover V2.Sound V2.Sound.RO V2.Sound.RO.Exchange
open V2.ProverRefine2 V2.ProverRefine3 V2.ProverRefine4 V2.ProverRefine5
open V2.ZK3 V2.ZK3.Hybrid.Lazy V2.ZK3.Campaign.Seeded.Online V2.MultiRho3 V2.Coupling.R3.FieldOrder
open aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-- Discharge `LegacyGeometry` from the payment-independent `Prover11.PinnedAt11` library contracts. -/
theorem legacyGeometry_of_pinned11 {O : Bytes → Block} (lib : V2.Prover11.PinnedAt11 O) :
    LegacyGeometry :=
  V2.Prover9.Fill.legacyGeometry_of_counts (V2.Prover11.counts lib)

/-- Unconditional generic mask-material refinement under `R3.FieldOrder.layout` and `PinnedAt11`:
for EVERY canonical input whose private draws pass `permSeed.ok`, the translated mask-material
builder succeeds and consumes the pre-reserved nonce. -/
theorem build_mask_material_unconditional
    (H : MultiRho3.Hash) (p : Forest.Derivation.Public) (s : Digest) (i : Fin 8)
    (e : Fin orderF ≃ F)
    (lib : V2.Prover11.PinnedAt11 (block ∘ H))
    (fp : p.fingerprints = pinnedFingerprints)
    (ok : (MultiRho3.permSeed layout e p (H (List.ofFn p.bytes)) H s).ok i = true) :
    let D := H (List.ofFn p.bytes)
    let stmt_digest := block D
    let mask_nonce := block (MultiRho3.row H p D s i 1)
    let field_entropy := block (MultiRho3.row H p D s i 2)
    let binding := block (MultiRho3.row H p D s i 4)
    ∃ m, build_pool_v1_pair_forest_mask_material_v1_from_entropy_ref
      (pureDigest32 (block ∘ H))
      PreReservedNonce.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore
      () binding (attemptContext stmt_digest mask_nonce) field_entropy
      { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := false } =
      Result.ok (.Ok m, { statement_digest := stmt_digest, mask_nonce := mask_nonce, consumed := true }) :=
  build_mask_material_of_ok H p s i e (legacyGeometry_of_pinned11 lib) fp ok

#print axioms legacyGeometry_of_pinned11
#print axioms build_mask_material_unconditional
end V2.Coupling.Fifteen.Arith
