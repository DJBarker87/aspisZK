import AspisAdapterReturn

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisX1 AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts
abbrev SlotResult := core.result.Result U64 solana_program_error.ProgramError

/-- Literal snapshot/Clock continuation of the pinned stage2 entry. -/
def paymentOwnedEntry (accounts : Slice solana_account_info.AccountInfo) :
    Result (Slice r1_pool_adapter.owned.OwnedAccount × SlotResult) := do
  let proofBytes ← aspis_statement.pool_v1.pair_terminal.POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES
  let proofLen ← aspis_r1_cost_probe.verifier.candidate.one_tx.format.PROOF_BYTES
  let bufferLen ← lift (Usize.wrapping_add proofBytes proofLen)
  let a0 ← Slice.index_usize accounts 0#usize
  let o0 ← r1_pool_adapter.owned.snapshot a0 bufferLen bufferLen
  let a1 ← Slice.index_usize accounts 1#usize
  let o1 ← r1_pool_adapter.owned.snapshot a1
    POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES POOL_V1_PAIR_FOREST_MASTER_ACCOUNT_BYTES
  let a2 ← Slice.index_usize accounts 2#usize
  let o2 ← r1_pool_adapter.owned.snapshot a2
    POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES POOL_V1_PAIR_FOREST_CHECKPOINT_ACCOUNT_BYTES
  let a3 ← Slice.index_usize accounts 3#usize
  let laneLen ← POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES
  let o3 ← r1_pool_adapter.owned.snapshot a3 laneLen laneLen
  let a4 ← Slice.index_usize accounts 4#usize
  let o4 ← r1_pool_adapter.owned.snapshot a4
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_BYTES
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_REGISTRY_V2_BYTES
  let a5 ← Slice.index_usize accounts 5#usize
  let o5 ← r1_pool_adapter.owned.snapshot a5
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_BYTES
    aspis_statement.pool_v1.verifier_registry.POOL_V1_VERIFIER_ENTRY_V2_BYTES
  let a6 ← Slice.index_usize accounts 6#usize
  let o6 ← r1_pool_adapter.owned.snapshot a6
    r1_pool_adapter.CHECKPOINT_TAIL_BYTES r1_pool_adapter.CHECKPOINT_TAIL_BYTES
  let clock ← solana_clock.Clock.Insts.Solana_sysvarSysvar.get
  let slot := match clock with
    | .Ok c => core.result.Result.Ok c.slot
    | .Err e => core.result.Result.Err e
  .ok (Array.to_slice (Array.make 7#usize [o0,o1,o2,o3,o4,o5,o6]), slot)


/-- Identifies the owned witness with the actual ordered entry snapshot. -/
theorem stage2_snapshot (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned slot, paymentOwnedEntry accounts = .ok (owned,slot) ∧
      r1_pool_adapter.owned.stage2_owned program owned data slot = .ok (.Ok bytes) := by
  unfold r1_pool_adapter.owned.stage2 at h
  simp only [] at h
  split at h
  · have he := Result.ok_injective h; cases he
  · obtain ⟨header,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨magic,_,h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨ne,_,h⟩ := bind_ok_inv _ _ _ h
    split at h
    · have he := Result.ok_injective h; cases he
    · rw [AspisRefine.Adapter.afterstate_bytes] at h
      simp only [bind_ok] at h
      rw [AspisRefine.Adapter.proof_bytes] at h
      have hw := AspisRefine.Parser.usize_wrapping_add_eq 688#usize 55815#usize 56503#usize (by decide)
      simp only [lift,bind_ok,hw] at h
      obtain ⟨ai0,h_ai0,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa0,h_oa0,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai1,h_ai1,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa1,h_oa1,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai2,h_ai2,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa2,h_oa2,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai3,h_ai3,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨laneSize,h_laneSize,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa3,h_oa3,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai4,h_ai4,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa4,h_oa4,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai5,h_ai5,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa5,h_oa5,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨ai6,h_ai6,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨oa6,h_oa6,h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨clockResult,h_clockResult,h⟩ := bind_ok_inv _ _ _ h
      cases clockResult with
      | Ok clock =>
        simp only [lift,bind_ok] at h
        refine ⟨_,_,?_,h⟩
        simp only [paymentOwnedEntry, AspisRefine.Adapter.afterstate_bytes,
          AspisRefine.Adapter.proof_bytes, lift, bind_ok, hw,
          h_ai0, h_oa0, h_ai1, h_oa1, h_ai2, h_oa2, h_ai3, h_laneSize, h_oa3, h_ai4, h_oa4, h_ai5, h_oa5, h_ai6, h_oa6, h_clockResult]
      | Err error =>
        simp only [lift,bind_ok] at h
        refine ⟨_,_,?_,h⟩
        simp only [paymentOwnedEntry, AspisRefine.Adapter.afterstate_bytes,
          AspisRefine.Adapter.proof_bytes, lift, bind_ok, hw,
          h_ai0, h_oa0, h_ai1, h_oa1, h_ai2, h_oa2, h_ai3, h_laneSize, h_oa3, h_ai4, h_oa4, h_ai5, h_oa5, h_ai6, h_oa6, h_clockResult]

set_option pp.fullNames true
set_option pp.universes true
set_option pp.deepTerms true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
#check @stage2_snapshot
#print axioms stage2_snapshot
end AspisRefine.Payment
