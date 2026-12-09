import AspisAdapterEntry

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal

/-- Native AccountInfo snapshotting feeds the same emitted owned entry. -/
theorem stage2_success_owned (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned slot, r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes) := by
  unfold r1_pool_adapter.owned.stage2 at h
  simp only [] at h
  split at h
  · have he := Result.ok_injective h; cases he
  · obtain ⟨header,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · have he := Result.ok_injective h; cases he
    · rw [afterstate_bytes] at h
      simp only [bind_ok] at h
      rw [proof_bytes] at h
      have hw := Parser.usize_wrapping_add_eq 688#usize 55815#usize 56503#usize (by decide)
      simp only [lift,bind_ok,hw] at h
      obtain ⟨ai0,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa0,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai1,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa1,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai2,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa2,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai3,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨laneSize,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa3,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai4,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa4,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai5,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa5,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai6,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa6,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨clockResult,_,h⟩ := bind_ok_inv _ _ _ h
      cases clockResult with
      | Ok clock =>
        simp only [lift,bind_ok] at h
        exact ⟨_,_,h⟩
      | Err e =>
        simp only [lift,bind_ok] at h
        exact ⟨_,_,h⟩

/-- Source dispatch can return some bytes only from the stage2 result path. -/
theorem process_some_stage2 (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes))) :
    r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes) := by
  unfold r1_pool_adapter.process at h
  simp only [] at h
  split at h
  · obtain ⟨i1,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    · obtain ⟨s,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨b,_,h⟩ := bind_ok_inv _ _ _ h
      split at h
      · obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      · obtain ⟨s1,_,h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨b1,_,h⟩ := bind_ok_inv _ _ _ h
        split at h
        · obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
          cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        · obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
          cases r with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
          | Ok value =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
            have he := core.result.Result.Ok.inj (Result.ok_injective h)
            have heq := Option.some.inj he
            cases heq
            exact hr
  · obtain ⟨s,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨b,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
      cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    · obtain ⟨s1,_,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨b1,_,h⟩ := bind_ok_inv _ _ _ h
      split at h
      · obtain ⟨r,_,h⟩ := bind_ok_inv _ _ _ h
        cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
      · obtain ⟨r,hr,h⟩ := bind_ok_inv _ _ _ h
        cases r with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          have he := core.result.Result.Ok.inj (Result.ok_injective h)
          have heq := Option.some.inj he
          cases heq
          exact hr

/-- On the return-buffer route, successful instruction execution calls the
pinned runtime boundary with precisely the adapter's returned bytes. -/
theorem instruction_emits_buffer (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    pool_route.admitted data = .ok true ∧ set_return_data_v1 (Array.to_slice bytes) = .ok () := by
  unfold process_r1_cost_probe_instruction at h
  obtain ⟨admitted,ha,h⟩ := bind_ok_inv _ _ _ h
  cases admitted with
  | false => simp at h
  | true =>
    simp only [ite_true,hp,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at h
    obtain ⟨u,hu,_⟩ := bind_ok_inv _ _ _ h
    cases u
    exact ⟨ha,hu⟩

/-- The runtime return-data boundary receives the encoding of the result of
the very decoded statement checked by verify_unobserved. No runtime state law
or Pool-side theorem is asserted by this source-call refinement. -/
theorem returned_statement_result (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (hp : r1_pool_adapter.process program accounts data = .ok (.Ok (some bytes)))
    (h : process_r1_cost_probe_instruction program accounts data = .ok (.Ok ())) :
    ∃ owned slot request validated pub proofData proofSlice,
      r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes) ∧
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      r1_pool_adapter.owned.validate_asq8 program owned data slot = .ok (.Ok validated) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public validated.statement = .ok pub ∧
      semanticPayout pub = requestStatement request ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        proofData {start := 688#usize, «end» := 56503#usize} = .ok proofSlice ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      encode_pool_v1_pair_forest_terminal_result_v1 (statementResult validated.statement) = .ok (.Ok bytes) ∧
      set_return_data_v1 (Array.to_slice bytes) = .ok () ∧ bytes.val.length = 792 := by
  obtain ⟨owned,slot,ho⟩ := stage2_success_owned program accounts data bytes
    (process_some_stage2 program accounts data bytes hp)
  obtain ⟨request,validated,pub,proofData,proofSlice,hd,hv,hpub,hpayout,hs,hverify,he⟩ :=
    stage2_e1 program owned data slot bytes ho
  exact ⟨owned,slot,request,validated,pub,proofData,proofSlice,ho,hd,hv,hpub,hpayout,
    hs,hverify,he,(instruction_emits_buffer program accounts data bytes hp h).2,bytes.property⟩

#print axioms stage2_success_owned
#print axioms process_some_stage2
#print axioms instruction_emits_buffer
#print axioms returned_statement_result
end AspisRefine.Adapter
