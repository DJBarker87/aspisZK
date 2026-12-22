import compose5.Parse
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault
def recipientOwner := (Array.make 32#usize [110#u8,224#u8,145#u8,253#u8,40#u8,10#u8,155#u8,104#u8,85#u8,79#u8,167#u8,60#u8,88#u8,129#u8,37#u8,212#u8,125#u8,52#u8,37#u8,198#u8,138#u8,38#u8,186#u8,35#u8,107#u8,77#u8,173#u8,144#u8,249#u8,10#u8,143#u8,146#u8])

def pk (s : PoolPubkeyBytesRow) (x : B32) : PK := (s.2 x).choose
theorem mk (s : PoolPubkeyBytesRow) (x : B32) :
    AspisV2Pool.solana_pubkey.Pubkey.new_from_array x = .ok (pk s x) :=
  (s.2 x).choose_spec.1
theorem view (s : PoolPubkeyBytesRow) (x : B32) :
    AspisV2Pool.solana_pubkey.Pubkey.to_bytes (pk s x) = .ok x :=
  (s.2 x).choose_spec.2
theorem unique (s : PoolPubkeyBytesRow) {x y : B32} (ne : x ≠ y) :
    pk s x ≠ pk s y := by
  intro e
  have h := view s x
  rw [e,view] at h
  exact ne (Result.ok_injective h.symm)

def keys (s : PoolPubkeyBytesRow) : Keys :=
  ⟨pk s pk_master,pk s pk_vault,pk s pk_mint,pk s pk_authority,
    pk s pk_token,pk s pk_dest,pk s pk_payout⟩
theorem matches_keys (s : PoolPubkeyBytesRow) : Matches (keys s) :=
  ⟨view s _,view s _,view s _,view s _,view s _,view s _,view s _⟩

def parsed (m a : PK) (n : U64) : LegacyTokenAccountV1 :=
  ⟨m,a,n,false,false,0#u64,false⟩
theorem parse_midVault (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 midVault.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s pk_authority) 720000#u64)) :=
  by
  exact parse midVault pk_mint pk_authority (Array.make 8#usize [128#u8,252#u8,10#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_midVault

theorem parse_after_vault (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 after_vault.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s pk_authority) 683000#u64)) :=
  by
  exact parse after_vault pk_mint pk_authority (Array.make 8#usize [248#u8,107#u8,10#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_after_vault

theorem parse_after_dest (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 after_dest.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s recipientOwner) 273000#u64)) :=
  by
  exact parse after_dest pk_mint recipientOwner (Array.make 8#usize [104#u8,42#u8,4#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_after_dest

theorem parse_after_payout (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 after_payout.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s recipientOwner) 91000#u64)) :=
  by
  exact parse after_payout pk_mint recipientOwner (Array.make 8#usize [120#u8,99#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_after_payout

theorem parse_before_vault (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 before_vault.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s pk_authority) 970000#u64)) :=
  by
  exact parse before_vault pk_mint pk_authority (Array.make 8#usize [16#u8,205#u8,14#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_before_vault

theorem parse_before_dest (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 before_dest.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s recipientOwner) 23000#u64)) :=
  by
  exact parse before_dest pk_mint recipientOwner (Array.make 8#usize [216#u8,89#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_before_dest

theorem parse_before_payout (s : PoolPubkeyBytesRow) :
    parse_legacy_token_account_v1 before_payout.to_slice =
      .ok (.Ok (parsed (pk s pk_mint) (pk s recipientOwner) 54000#u64)) :=
  by
  exact parse before_payout pk_mint recipientOwner (Array.make 8#usize [240#u8,210#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] (by rfl))
    _ _ rfl rfl rfl rfl rfl rfl rfl rfl (mk s _) (mk s _)
#print axioms parse_before_payout
end V2.Compose.Step3.Capture
