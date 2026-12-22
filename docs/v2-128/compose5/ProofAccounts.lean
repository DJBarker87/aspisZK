import compose5.Read
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample V2.Compose.Step3.Pool

open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_accounts
open V2.Refine.Iff.Fixture
open AspisV2Pool.aspis_statement.pool_v1.pair_forest_terminal
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h


def version := POOL_V1_PAIR_FOREST_TERMINAL_VERSION
def selected (slot generation : U64) : AspisV2Pool.registry.AuthenticatedVerifierSelectionV1 :=
  ⟨master.verifier_policy,pk_master,address 9,profile,release,version,generation,some (owner 9),slot⟩

def selection (slot : U64) :=
  ∃ generation, AspisV2Pool.registry.authenticate_verifier_selection_v1 (a 0).key master.verifier_policy
    (registry s h) ⟨address 9,profile,release,version⟩ slot = .ok (.Ok (selected slot generation))

theorem checksLoader (eq : PoolPubkeyEqRow)
    (loader : AspisV2Pool.solana_sdk_ids.bpf_loader_upgradeable.id = .ok (a 9).owner)
    {other} (available : solana_sdk_ids.bpf_loader.id = .ok other) :
    supported_verifier_loader_24 (a 9).owner = .ok true := by
  obtain ⟨b,t,_⟩ := eq (a 9).owner other
  obtain ⟨_,q,i⟩ := eq (a 9).owner (a 9).owner
  rw [i.mpr rfl] at q
  unfold supported_verifier_loader_24
  rw [available,bind_ok,t,bind_ok]
  cases b
  · rw [ite_eq_right (by decide),loader,bind_ok,q,bind_ok,ite_eq_left rfl]
  · rw [ite_eq_left rfl]

theorem matchOwner (slot g : U64) :
    AspisV2Pool.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner (selected slot g)
      (a 9).owner = .ok true := by
  have o : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 9).owner = .ok (owner 9) := view s _
  unfold AspisV2Pool.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner
  simp only [selected,core.option.Option.map,
    AspisV2Pool.registry.AuthenticatedVerifierSelectionV1.matches_verifier_owner.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU832Bool.call_once,
    o,bind_ok,partialEqArray_u8_eq,decide_true,core.option.Option.unwrap_or,bind_tc_ok]

theorem matchSelection (slot g : U64) :
    AspisV2Pool.registry.AuthenticatedVerifierSelectionV1.matches (selected slot g) pk_master
      (address 9) profile release version = .ok true := by
  unfold AspisV2Pool.registry.AuthenticatedVerifierSelectionV1.matches
  simp only [selected,partialEqArray_u8_eq,decide_true,bind_ok,↓reduceIte]

theorem proofAccounts (eq : PoolPubkeyEqRow)
    (loader : AspisV2Pool.solana_sdk_ids.bpf_loader_upgradeable.id = .ok (a 9).owner)
    {other} (available : solana_sdk_ids.bpf_loader.id = .ok other)
    (length : solana_account_info.AccountInfo.data_len (a 17) = .ok 1768#usize)
    {slot} (auth : selection s h slot) :
    validate_verifier_and_proof_accounts_w24 (a 0) master (registry s h) (a 9) (a 10) (a 17)
      terminal slot = .ok (.Ok ()) := by
  obtain ⟨g,ok⟩ := auth
  have k : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 0).key = .ok pk_master := view s _
  have p : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (a 9).key = .ok (address 9) := view s _
  have shared : core.cmp.PartialEq.ne.trait_default
      AspisV2Pool.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey (a 17).owner (a 9).key = .ok false :=
    same eq (a 9).key
  unfold validate_verifier_and_proof_accounts_w24
  unfold version at ok
  have sel := matchSelection slot g
  unfold version at sel
  simp only [terminal,p,bind_ok,ok,try_branch_ok,
    show (a 9).is_signer = false from rfl,
    show (a 9).is_writable = false from rfl,
    show (a 9).executable = true from rfl,
    show (a 10).is_signer = false from rfl,
    show (a 10).is_writable = false from rfl,
    show (a 10).executable = false from rfl,
    show (a 17).is_signer = false from rfl,
    show (a 17).is_writable = false from rfl,
    show (a 17).executable = false from rfl,
    Bool.false_eq_true,↓reduceIte,checksLoader s h eq loader available,matchOwner s h slot g,
    k,sel,shared,length,VERIFIER_CHECKPOINT_BYTES,bne_self_eq_false]

theorem checkReturn (d : Decodes) (hash : digestRow) :
    verify_return_data_w24 terminal (keyAt s 0) lane response.to_slice =
      .ok (.Ok (laneImage,Pool.next_root,2#u64)) := by
  have inc : U64.checked_add 1#u64 1#u64 = some 2#u64 := by rfl
  have e : core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqU64)
    (some 2#u64) (some 2#u64) = .ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      AspisV2Pool.core.option.Option.Insts.CoreCmpPartialEqOption.eq,Bind.bind]
  have k : AspisV2Pool.solana_pubkey.Pubkey.to_bytes (keyAt s 0) = .ok pk_master := view s _
  unfold digestRow at hash
  unfold verify_return_data_w24
  simp only [d.returned,d.pay,bind_ok,core.result.Result.map_err,try_branch_ok,
    show PaymentPublic24.deployment_domain terminal.payment = .ok domain from rfl,lift,
    show terminal.verifier_profile = profile from rfl,show terminal.verifier_release = release from rfl,
    show terminal.pool = program from rfl,show terminal.output_lane = 3#u8 from rfl,
    show terminal.checkpoint_sequence = 1#u64 from rfl,show lane.tree.next_leaf_index = 1#u64 from rfl,
    hash,answer,equal32,Bool.false_eq_true,↓reduceIte,inc,e,k]
  nextCall d.next
  rfl

#print axioms proofAccounts
#print axioms checkReturn
end V2.Compose.Step3.Capture
