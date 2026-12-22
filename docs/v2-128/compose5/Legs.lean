import compose5.Accounts
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open V2.Funds5P.InitState
variable {cb : PoolCellBytes24} {cl : PoolCellLamports24}
  (s : PoolPubkeyBytesRow) (h : Handles cb cl)
local notation "a" => info s h

def legAccounts (i : Slot) := group (a 11) (a 12) (a i) (a 14) (a 15)
def legInfos (i : Slot) := group (a 12) (a 11) (a i) (a 14) (a 15)

theorem distinctLeg (i : Slot) (hi : i = 13 ∨ i = 16) :
    separate (a 11) (a 12) (a i) (a 14) (a 15) := by
  rcases hi with rfl | rfl <;>
    unfold separate info <;>
    repeat' first | constructor | exact (injective s).ne (by decide)

theorem deltas (eq : PoolPubkeyEqRow)
    (tk : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok (pk s pk_token)) :
    vault.validate_exact_withdrawal_delta_v1 (legAccounts s h 13).to_slice (firstPlan (keys s))
      midVault.to_slice after_dest.to_slice = .ok (.Ok ()) ∧
    vault.validate_exact_withdrawal_delta_v1 (legAccounts s h 16).to_slice (secondPlan (keys s))
      after_vault.to_slice after_payout.to_slice = .ok (.Ok ()) := by
  exact ⟨delta eq (distinctLeg s h 13 (.inl rfl)) _ _ _ (pk s recipientOwner)
    rfl rfl rfl rfl tk (parse_midVault s) (parse_after_dest s),
    delta eq (distinctLeg s h 16 (.inr rfl)) _ _ _ (pk s recipientOwner)
    rfl rfl rfl rfl tk (parse_after_vault s) (parse_after_payout s)⟩

def clones := ∀ i : Slot, 11 ≤ i.val → i.val ≤ 16 → cloned (a i)
theorem parts (c : clones s h) :
    Parts (inputs s h) 11#usize (legAccounts s h 13).to_slice (legAccounts s h 16).to_slice := by
  have add (x y z : Usize) (e : x.val+y.val=z.val) :
      Usize.wrapping_add x y = z := by
    apply UScalar.val_eq_imp
    rw [Usize.wrapping_add_val_eq,e,Nat.mod_eq_of_lt (UScalar.hSize _)]
  unfold Parts five
  rw [add 11#usize 5#usize 16#usize rfl,add 11#usize 1#usize 12#usize rfl,
    add 11#usize 4#usize 15#usize rfl, add 15#usize 1#usize 16#usize rfl,
    add 11#usize 2#usize 13#usize rfl, add 11#usize 3#usize 14#usize rfl,
    add 13#usize 1#usize 14#usize rfl, add 14#usize 1#usize 15#usize rfl]
  exact ⟨rfl,a 11,a 12,a 16,a 14,a 15,
    ⟨position s h 11 _ rfl,c 11 (by decide) (by decide)⟩,
    ⟨position s h 12 _ rfl,c 12 (by decide) (by decide)⟩,
    ⟨position s h 16 _ rfl,c 16 (by decide) (by decide)⟩,
    ⟨position s h 14 _ rfl,c 14 (by decide) (by decide)⟩,
    ⟨position s h 15 _ rfl,c 15 (by decide) (by decide)⟩,
    rfl⟩
#print axioms deltas
#print axioms parts
end V2.Compose.Step3.Capture
