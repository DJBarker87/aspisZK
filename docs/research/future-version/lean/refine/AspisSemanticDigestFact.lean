import AspisSemBPublicDigest
import AspisSemanticHsem
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Messages
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe AspisR1
open AspisRefine.Semantic
open aspis_statement.pool_v1.pair_forest_semantic_terminal

/-- Adapt the landed digest theorem's indexed canonicality to the consumer's
list-membership domain. The unused succ_z/xor12_z domains are retained exactly. -/
theorem semantic_digest_fact
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (pub : Join.Public) : ∀ (sp : SemanticPublic), r0.Public.semantic pub=.ok sp →
      (∀ x ∈ sp.anchor.val, CanonM31 x) →
      (∀ x ∈ sp.nullifier.val, CanonM31 x) →
      (∀ a ∈ sp.recipient, ∀ x ∈ a.val, CanonM31 x) →
      (∀ x ∈ sp.change.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.live_snapshot.frontier j).val, CanonM31 x) →
      (∀ x ∈ sp.transition.candidate_afterstate.next_root.val, CanonM31 x) →
      (∀ j, ∀ x ∈ (arrayAt sp.transition.candidate_afterstate.next_frontier j).val, CanonM31 x) →
      ∀ (o : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings) (s : Selectors),
      (∀ j, CanonQM31 (arrayAt o.z j)) → (∀ j, CanonQM31 (arrayAt o.succ_z j)) →
      (∀ j, CanonQM31 (arrayAt o.xor12_z j)) →
      (∀ j, CanonQM31 (arrayAt s.high j)) → (∀ j, CanonQM31 (arrayAt s.low j)) →
      ∃ digests : Array aspis_core.field.QM31 2#usize,
        public_digest_packed sp o s=.ok digests ∧ (∀ j, CanonQM31 (arrayAt digests j)) ∧
        ∀ j : Fin 2, absQM31 (arrayAt digests j)=semanticDigestGroup sp o s j := by
  intro sp hsp ca cn cr cc cf ct cu o s co cs cx ch cl
  have memAt {N : Usize} (a : Array aspis_core.field.M31 N) (j : Fin N.val) :
      arrayAt a j ∈ a.val := List.getElem_mem _
  exact Semantic.SemBFact_public_digest_packed ContractMap sp o s ch cl co
    (fun j => ca _ (memAt _ j)) (fun j => cn _ (memAt _ j))
    (fun a ha j => cr a (by simp only [Option.mem_def]; exact ha) _ (memAt _ j))
    (fun j => cc _ (memAt _ j)) (fun k j => cf k _ (memAt _ j))
    (fun j => ct _ (memAt _ j)) (fun k j => cu k _ (memAt _ j))

#print axioms semantic_digest_fact
end AspisRefine.Messages
end
