import AspisSemBPublicNative
import AspisSemBPublicEquality
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Exact producer of the existential digest fact consumed by P2-SEM round 8.
All domains are canonical input coordinates; the library contract is HM-D. -/
theorem SemBFact_public_digest_packed (contract : AspisContracts.CoreArraySliceOps.arrayMap)
    (p : SemanticPublic) (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors)
    (ch : ∀ j, CanonQM31 (arrayAt s.high j)) (cl : ∀ j, CanonQM31 (arrayAt s.low j))
    (co : ∀ j, CanonQM31 (arrayAt o.z j))
    (ca : ∀ j, CanonM31 (arrayAt p.anchor j)) (cn : ∀ j, CanonM31 (arrayAt p.nullifier j))
    (cr : ∀ r, p.recipient=some r → ∀ j, CanonM31 (arrayAt r j))
    (cc : ∀ j, CanonM31 (arrayAt p.change j))
    (cf : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.live_snapshot.frontier k) j))
    (ct : ∀ j, CanonM31 (arrayAt p.transition.candidate_afterstate.next_root j))
    (cu : ∀ k j, CanonM31 (arrayAt (arrayAt p.transition.candidate_afterstate.next_frontier k) j)) :
    ∃ out, public_digest_packed p o s=.ok out ∧ (∀ j, CanonQM31 (arrayAt out j)) ∧
      (∀ j : Fin 2, absQM31 (arrayAt out j)=semanticDigestGroup p o s j) := by
  obtain ⟨out,ho,cout,eout⟩ := semB_public_native contract p o s ch cl co ca cn cr cc cf ct cu
  exact ⟨out,ho,cout,fun j => (eout j).trans (semB_public_model p o s j)⟩

#check SemBFact_public_digest_packed
#print axioms SemBFact_public_digest_packed
end AspisRefine.Semantic
