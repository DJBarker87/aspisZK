import I3PublicDigestPrefixNative
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

def nativePublicDigestTail (sp : DigestPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (before : Array aspis_core.field.QM31 8#usize) := do
  let (d5,source) ← aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes_loop
    {start:=0#usize,«end»:=20#usize} openings.z selectors before sp.transition.live_snapshot 0#u32
  let q3 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors (digestPublicRow 53#usize 11#usize)
  let d6 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding
    d5 q3 openings.z 0#usize sp.transition.candidate_afterstate.next_root false
  let carry ← aspis_statement.pool_v1.pair_forest_semantic_terminal.bounded_append_carry source.next_pair_index
  if carry < 20#usize then
    let q4 ← aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors
      (digestPublicRow (Usize.wrapping_add 33#usize carry) 11#usize)
    let expected ← Array.index_usize sp.transition.candidate_afterstate.next_frontier carry
    aspis_statement.pool_v1.pair_forest_semantic_terminal.add_digest_binding d6 q4 openings.z 0#usize expected false
  else ok d6

theorem public_digest_decompose (sp : DigestPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes sp openings selectors=
      (do let before ← nativePublicDigestPrefix sp openings.z selectors
          nativePublicDigestTail sp openings selectors before) := by
  cases er : sp.recipient <;>
    simp only [aspis_statement.pool_v1.pair_forest_semantic_terminal.public_digest_lanes,
      nativePublicDigestPrefix,nativePublicDigestTail,nativePublicDigestBinding,digestPublicRow,
      er,lift,bind_tc_eq,bind_ok,Std.bind_assoc,Aeneas.Std.uncurry]
  all_goals
    repeat' first
      | rfl
      | (apply congrArg (Std.bind _); funext v)
      | (rename_i pair; rcases pair with ⟨a,b⟩; rfl)

#print axioms public_digest_decompose
end I3
