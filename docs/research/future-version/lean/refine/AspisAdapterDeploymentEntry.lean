import AspisAdapterDeployment
import AspisAdapterDecodeAccounts

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_terminal

theorem source_map_err_try_unit_ok {ε δ F : Type}
    (p : Result (core.result.Result Unit ε)) (r : core.result.Result Unit ε)
    (f : core.ops.function.FnOnce F ε δ) (c : F)
    (r' : core.result.Result Unit δ) (v : Unit)
    (hp : p = .ok r) (hm : core.result.Result.map_err f r c = .ok r')
    (hb : core.result.Result.Insts.CoreOpsTry.branch r' = .ok (.Continue v)) :
    p = .ok (.Ok ()) := by
  cases v
  exact source_map_err_try_ok p r f c r' () hp hm hb

/-- The actual statement validation call in the accepted owned entry. -/
theorem stage2_owned_checked_statement (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ v, r1_pool_adapter.owned.validate_asq8 program accounts data slot = .ok (.Ok v) ∧
      validate_pool_v1_pair_forest_terminal_statement_v1 v.statement = .ok (.Ok ()) := by
  unfold r1_pool_adapter.owned.stage2_owned at h
  accepted_steps h
  all_goals
    exact ⟨_, source_try_ok _ _ _ (by assumption) (by assumption),
      source_map_err_try_unit_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption)⟩

/-- Validation retains the exact successful account authentication and reconstruction. -/
theorem validated_authentication (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (current : core.result.Result U64 solana_program_error.ProgramError)
    (v : r1_pool_adapter.ValidatedAsqa)
    (h : r1_pool_adapter.owned.validate_asq8 program accounts data current = .ok (.Ok v)) :
    ∃ request a pool lane slot candidate,
      decode_pool_v1_pair_forest_terminal_request_v1 data = .ok (.Ok request) ∧
      solana_pubkey.Pubkey.new_from_array request.pool_program = .ok pool ∧
      current = .Ok slot ∧
      r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a) ∧
      r1_pool_adapter.reconstruct_asq8_statement request a candidate = .ok (.Ok v.statement) := by
  unfold r1_pool_adapter.owned.validate_asq8 at h
  accepted_steps h
  all_goals
    have hout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hout
    exact ⟨_,_,_,_,_,_,
      source_map_err_try_ok _ _ _ _ _ _ (by assumption) (by assumption) (by assumption),
      (by assumption), try_branch_continue _ _ (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption)⟩

#print axioms stage2_owned_checked_statement
#print axioms validated_authentication
end AspisRefine.Adapter
