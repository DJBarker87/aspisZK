import AspisDepositAdmission18
import AspisDepositLayer1Statement16
import contracts.RuntimeCpi_poolSystem
import contracts.SdkConstant_poolSystemTokenDistinct

/-! Round 26. Layer 1 target for the two fresh-page deposit modes
(FreshGenesis, account count 10; FreshRollover, account count 11) at pin
25693841f3e. These are PROPOSITIONS, not theorems: no clause is proved here.
Round 10's Antecedent16 cannot be reused: it fixes eight accounts, a
program-owned page at index 2 and the ExistingSamePage three-write body.
Account layouts follow select_deposit_page_mode_v1 and
prepare_deposit_writable_page_v1 of the emission (Funs.lean):
genesis  : 0 master, 1 lane, 2 page (created), 3 mint, 4 source, 5 authority,
           6 vault, 7 token program, 8 payer, 9 system program;
rollover : 0 master, 1 lane, 2 current page (read only here), 3 next page
           (created), 4 mint, 5 source, 6 authority, 7 vault, 8 token
           program, 9 payer, 10 system program. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix26
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

inductive Mode26 where
  | genesis
  | rollover

/-- Index data of the emitted layouts. A layout is data only. -/
structure Layout26 where
  count : Nat
  page : Nat
  token : Nat
  payer : Nat
  system : Nat
  small : count ≤ 11

def layout26 : Mode26 → Layout26
  | .genesis => ⟨10, 2, 3, 8, 9, by decide⟩
  | .rollover => ⟨11, 3, 4, 9, 10, by decide⟩

def list26 (L : Layout26) (a : Nat → solana_account_info.AccountInfo) : List solana_account_info.AccountInfo :=
  (List.range L.count).map a

def Entry26 (L : Layout26) (a : Nat → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Slice.from (list26 L a) (by
    have := L.small
    simp only [list26, List.length_map, List.length_range]
    scalar_tac)

/-- Token settlement accounts in the order of the emitted transfer plan:
source, mint, vault, authority, token program. -/
def Settle26 (L : Layout26) (a : Nat → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Slice.from [a (L.token + 1), a L.token, a (L.token + 3), a (L.token + 2), a (L.token + 4)] (by scalar_tac)

/-- Accounts passed to every System call of create_or_allocate_pda_copy_v1. -/
def SystemInfos26 (L : Layout26) (a : Nat → solana_account_info.AccountInfo) :
    Slice solana_account_info.AccountInfo :=
  Slice.from [a L.payer, a L.page, a L.system] (by scalar_tac)

/-- Page-account guard of the emitted selection: system-owned and empty, or
program-owned, 8256 bytes, all zero. Evaluated on the entry state. -/
def PageFresh26 (pool system : solana_pubkey.Pubkey) (before : PhysicalAccountState)
    (page : solana_pubkey.Pubkey) : Prop :=
  ((before page).copied_owner = system ∧ (before page).copied_data.deref.val = []) ∨
  ((before page).copied_owner = pool ∧ (before page).copied_data.deref.val.length = 8256 ∧
    ∀ x ∈ (before page).copied_data.deref.val, x = 0#u8)

/-- Pure branch guard on the entry lane image: next_leaf_index = n. -/
def LaneNext26 (before : PhysicalAccountState) (lane : solana_pubkey.Pubkey) (n : Nat) : Prop :=
  (before lane).copied_data.deref.val.length = 768 ∧
  littleEndian1 (((before lane).copied_data.deref.val.drop 88).take 8) = n

/-- The mode-specific entry guards. Pure branch guards on the entry image, as
SamePageEntry10; the handler equation also implies them. -/
def ModeEntry26 (pool system : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (before : PhysicalAccountState) : Prop :=
  match m with
  | .genesis =>
      (a 1).owner = pool ∧ LaneNext26 before (a 1).key 0 ∧
      PageFresh26 pool system before (a 2).key
  | .rollover =>
      (a 1).owner = pool ∧ (a 2).owner = pool ∧
      ∃ n : Nat, LaneNext26 before (a 1).key n ∧ 0 < n ∧ n + 1 < 2^64 ∧ n / 256 ≠ (n + 1) / 256 ∧
        PageFresh26 pool system before (a 3).key

/-- Source snapshots of one fresh-page deposit. The prefix bytes are those
written to the fresh page (128 bytes for genesis, 96 for rollover). -/
def SourceSites26 (pool : solana_pubkey.Pubkey) (m : Mode26)
    (a : Nat → solana_account_info.AccountInfo) (data : Slice U8)
    (inputs : pair_forest.DepositInputsV1) (prep : processor.FreshPdaPreparationV1)
    (bump : U8) (plan : vault.LegacyDepositTransferPlanV1) (prefixBytes : Slice U8) : Prop :=
  let L := layout26 m
  pair_forest.load_deposit_inputs_v1 pool (Entry26 L a) data = .ok (.Ok inputs) ∧
  (match m with
   | .genesis =>
      pair_forest.select_deposit_page_mode_v1 pool (Entry26 L a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshGenesis prep bump, 3#usize, 10#usize)) ∧
      (∃ rent, pair_forest.plan_deposit_transfer_v1 pool (Entry26 L a) inputs 3#usize 10#usize false rent = .ok (.Ok (.Spl plan))) ∧
      ∃ bytes, history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok bytes ∧ prefixBytes = Array.to_slice bytes
   | .rollover =>
      ∃ next, pair_forest.select_deposit_page_mode_v1 pool (Entry26 L a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false =
        .ok (.Ok (.FreshRollover prep next bump, 4#usize, 11#usize)) ∧
      (∃ rent, pair_forest.plan_deposit_transfer_v1 pool (Entry26 L a) inputs 4#usize 11#usize false rent = .ok (.Ok (.Spl plan))) ∧
      ∃ bytes, history.new_root_page_prefix_one_v1 (a 1).key next inputs.append.root_sequence
        inputs.append.root = .ok bytes ∧ prefixBytes = Array.to_slice bytes)

end AspisRefine.BorrowFix26
end
