import CompilerRowFactsEntry28
import CompilerRowEmptySteps28
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
open aspis_statement.pool_v1 pair_forest_copy_builder pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

/-- The carry binding: the statement-side tree's `next_frontier[carry]` is the digest the writer computed at level
`carry` (block `33 + carry`, row 11).  NOT proved: it needs the two node-hash implementations to agree
and an analysis of `IncrementalMerkleTreeV1.append_one_with_empty_roots` (see the result record). -/
def CarryAgreement28 (c : I1.Compilation) (sp : DigestPublic) : Prop :=
  ∀ k, (digestCarryWord sp.transition.live_snapshot.next_pair_index).val = k → k < 20 →
    BankDigest27 c ((33 + k) * 16 + 11) 0 (sp.transition.candidate_afterstate.next_frontier[k]!) false

theorem digest_cells_of_forest28 (std : I2.StdRangeInclusiveContains) (mapRow : I2.StdArrayMapIdentityM31)
    (platform : I1.PlatformWord64) (lit : I2.PairEmptyRootsLiteral28) input out rec chg pub anchor snapshot c
    (h : compile_forest_from_copies input out rec chg pub anchor snapshot = ok (.Ok c))
    (hrec : core.option.Option.is_some rec = core.option.Option.is_some pub.recipient_commitment)
    (sp : DigestPublic)
    (hanc : sp.anchor = pub.anchor) (hnul : sp.nullifier = pub.nullifier) (hrcp : sp.recipient = pub.recipient_commitment)
    (hchg : sp.change = pub.change_commitment) (htr : sp.transition = c.public_statement)
    (carry : CarryAgreement28 c sp) : DigestCells27 c sp := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := digest_cells_five27 mapRow std platform input out rec chg pub anchor snapshot c h hrec sp
    hanc hnul hrcp hchg htr
  exact ⟨a1, a2, a3, a4, I2.walk_empty28 std platform lit input out rec chg pub anchor snapshot c h sp htr,
    I2.walk_frontier28 std platform input out rec chg pub anchor snapshot c h sp htr, a5, carry⟩

#print axioms digest_cells_of_forest28
end I3
