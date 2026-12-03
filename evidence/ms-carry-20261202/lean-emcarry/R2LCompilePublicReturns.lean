import R2LCompileChunksReturns
import R2LCompilePublic

namespace PTOP.R2L.Compile
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_semantic_terminal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

def publicSuffixBytes (p : SemanticPublic) : List U8 :=
  (core.num.U64.to_le_bytes p.transition.live_snapshot.next_pair_index).val ++
  encodeChunks (frontierWords p.transition.live_snapshot.frontier) ++
  encodeWords p.transition.candidate_afterstate.next_root.val ++
  encodeChunks (frontierWords p.transition.candidate_afterstate.next_frontier) ++
  p.pool.val ++ p.deployment_domain.val ++
  [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.destination)] ++
  (match p.destination with | none => [] | some d => d.val) ++
  (core.num.U32.to_le_bytes p.fee_amount).val ++
  p.fee_payout_token_account.val ++
  p.delivery_digest.val ++
  (core.num.U64.to_le_bytes p.anchor_sequence).val

/-- Successful serialization of the common suffix appends precisely these
bytes. It does not imply that the suffix computation always succeeds. -/
theorem public_suffix_returns (p : SemanticPublic) (out result : alloc.vec.Vec U8)
    (h : publicSuffix p out = ok (.Ok result)) :
    result.val = out.val ++ publicSuffixBytes p := by
  unfold publicSuffix at h
  obtain ⟨o1, h1, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o2, h2, h⟩ := pass_public_returns _ _ _ h
  obtain ⟨o3, h3, h⟩ := pass_public_returns _ _ _ h
  obtain ⟨o4, h4, h⟩ := pass_public_returns _ _ _ h
  obtain ⟨o5, h5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o6, h6, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o7, h7, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o8, h8, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o9, h9, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o10, h10, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o11, h11, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o12, h12, h⟩ := I1.bind_returns _ _ _ h
  have e1 := append_bytes_returns _ _ _ h1
  have e2 := chunks_run_returns _ _ _ h2
  have e3 := fields_run_returns _ _ _ h3
  have e4 := chunks_run_returns _ _ _ h4
  have e5 := append_bytes_returns _ _ _ h5
  have e6 := append_bytes_returns _ _ _ h6
  have e7 := push_byte_returns _ _ _ h7
  have e9 := append_bytes_returns _ _ _ h9
  have e10 := append_bytes_returns _ _ _ h10
  have e11 := append_bytes_returns _ _ _ h11
  have e12 := append_bytes_returns _ _ _ h12
  have he : o12 = result := by simpa using Result.ok_injective h
  cases hd : p.destination with
  | none =>
    simp only [hd] at h8
    have e8 : o8 = o7 := (Result.ok_injective h8).symm
    rw [← he, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp only [publicSuffixBytes, hd, List.append_nil, List.append_assoc]
  | some dest =>
    simp only [hd] at h8
    have e8 := append_bytes_returns _ _ _ h8
    rw [← he, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    simp only [publicSuffixBytes, hd, List.append_assoc]

/-- The complete byte list, before conversion to the privacy model's Fin 256
carrier. Presence flags occur even when the corresponding value is absent. -/
def publicBytesList (p : SemanticPublic) : List U8 :=
  [match p.variant with | .PrivateTransfer => 0#u8 | .Withdrawal => 1#u8] ++
  encodeWords p.anchor.val ++ encodeWords p.nullifier.val ++ encodeWords [p.asset_id] ++
  [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.recipient)] ++
  (match p.recipient with | none => [] | some r => encodeWords r.val) ++
  encodeWords p.change.val ++
  [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.withdrawal_amount)] ++
  (match p.withdrawal_amount with | none => [] | some v => encodeWords [v]) ++
  publicSuffixBytes p

/-- Exact successful bytes, for every semantic record and both option values. -/
theorem public_run_returns (p : SemanticPublic) (result : alloc.vec.Vec U8)
    (h : publicRun p = ok (.Ok result)) : result.val = publicBytesList p := by
  unfold publicRun at h
  obtain ⟨rfee, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨rfee1, _, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨cffee, _, h⟩ := I1.bind_returns _ _ _ h
  rcases cffee with _ | residual
  swap
  · rcases residual with x | e
    · cases x
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok] at h
    cases Result.ok_injective h
  obtain ⟨o0, h0, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨o1, h1, h⟩ := pass_public_returns _ _ _ h
  obtain ⟨o2, h2, h⟩ := pass_public_returns _ _ _ h
  obtain ⟨o3, h3, h⟩ := pass_public_returns _ _ _ h
  unfold optionalDigest at h
  obtain ⟨o4, h4, h⟩ := I1.bind_returns _ _ _ h
  have e0 := push_byte_returns _ _ _ h0
  have e1 := fields_run_returns _ _ _ h1
  have e2 := fields_run_returns _ _ _ h2
  have e3 := fields_run_returns _ _ _ h3
  have e4 := push_byte_returns _ _ _ h4
  have rest : ∀ out,
      (passPublic (fieldsRun p.change.val out) fun out1 =>
        optionalWord p.withdrawal_amount out1 (publicSuffix p)) = ok (.Ok result) →
      result.val = out.val ++ encodeWords p.change.val ++
        [core.convert.num.FromU8Bool.from (core.option.Option.is_some p.withdrawal_amount)] ++
        (match p.withdrawal_amount with | none => [] | some v => encodeWords [v]) ++
        publicSuffixBytes p := by
    intro out h
    obtain ⟨o5, h5, h⟩ := pass_public_returns _ _ _ h
    unfold optionalWord at h
    obtain ⟨o6, h6, h⟩ := I1.bind_returns _ _ _ h
    have e5 := fields_run_returns _ _ _ h5
    have e6 := push_byte_returns _ _ _ h6
    cases hw : p.withdrawal_amount with
    | none =>
      simp only [hw] at h
      rw [public_suffix_returns _ _ _ h, e6, e5]
      simp only [hw, List.append_nil, List.append_assoc]
    | some word =>
      simp only [hw] at h
      obtain ⟨o7, h7, h⟩ := pass_public_returns _ _ _ h
      rw [public_suffix_returns _ _ _ h, fields_run_returns _ _ _ h7, e6, e5]
      simp only [hw, List.append_assoc]
  cases hr : p.recipient with
  | none =>
    simp only [hr] at h
    rw [rest _ h, e4, e3, e2, e1, e0]
    simp only [publicBytesList, hr, alloc.vec.Vec.from_val, List.nil_append,
      List.append_nil, List.append_assoc]
    rfl
  | some recipient =>
    simp only [hr] at h
    obtain ⟨o4a, h4a, h⟩ := pass_public_returns _ _ _ h
    rw [rest _ h, fields_run_returns _ _ _ h4a, e4, e3, e2, e1, e0]
    simp only [publicBytesList, hr, alloc.vec.Vec.from_val, List.nil_append, List.append_assoc]
    rfl

theorem public_bytes_returns (pub : r0.Public) (result : alloc.vec.Vec U8)
    (h : r0.Public.public_bytes pub = ok (.Ok result)) :
    result.val = publicBytesList (semanticView pub) := by
  rw [public_bytes_spec] at h
  exact public_run_returns _ _ h

#print axioms public_suffix_returns
#print axioms public_run_returns
#print axioms public_bytes_returns
end PTOP.R2L.Compile
