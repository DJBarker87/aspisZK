import AspisVaultConservationStatement1

/-! VAULT-CONS G1. Adopted row, verbatim (P1-ACC-ROUND21-CUSTODY;
also AspisVaultFreezeGap10:11-25):

SPL-LEGACY-EXEC21:
For the measured, deployed legacy Tokenkeg program, its successful instructions
have the SPL Token state-transition semantics. In particular, for an existing,
initialized, non-native token account whose token authority is the canonical
Pool PDA (not a multisig or the system/incinerator special owner), a strict
decrease in its amount at a token instruction is a Transfer/TransferChecked or
Burn/BurnChecked from that account. Authority validation succeeds for its
owner or its recorded delegate; for the delegate, the delegated allowance must
cover the amount. For this non-multisig authority, validation requires the
runtime signer privilege. Transfer to a distinct destination of the same mint
subtracts the encoded amount from source and adds it to destination, with
checked arithmetic; self-transfer does not create a strict debit. An error
rolls back that instruction's changes. Token data cannot be changed directly
by a different program (RUNTIME-CUSTODY21). The decoder and deployed Tokenkeg
image must be linked to these semantics at release.

Reference processor: solana-program/token at
3d53b934b90d5b5d5716553fbcbf63aa20a07c70/program/src/processor.rs.
Transfer/Checked: 227-341, especially 307-320; MintTo/Checked: 521-582,
566-580; Burn/Checked: 586-667,655-665; Close:671-709,1030-1045.
Approve/Checked 344-391, Revoke 395-419, SetAuthority 423-517,
Freeze/Thaw 713-753 preserve amount. InitializeAccount/2/3 83-142 reject
an already initialized target; mint (27-60) / multisig (173-212) pack
incompatible lengths. SyncNative 757-784 rejects a non-native target.
GetAccountDataSize 789-801, InitializeImmutableOwner 805-813,
AmountToUiAmount 818-833, UiAmountToAmount 837-852 write no amount.
The program's Cargo.lock selects registry spl-token-interface 2.0.0,
NOT its workspace interface 3.0.0. The selected decoder accepts suffixes.
This is a successful-instruction projection, NOT a proof of the external
Token implementation, physical receipt completeness or conservation. -/
noncomputable section
namespace AspisRefine.Pool.VaultCons
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
attribute [local instance] Classical.propDecidable

inductive AmountOp3 where
  | transfer (source destination : solana_pubkey.Pubkey) (amount : Nat)
  | mint (destination : solana_pubkey.Pubkey) (amount : Nat)
  | burn (source : solana_pubkey.Pubkey) (amount : Nat)
  | close (source : solana_pubkey.Pubkey)
  | unchanged

def amountBytes3 (a : account_write.AccountCopyV1) : List U8 :=
  (a.copied_data.deref.val.drop 64).take 8

/-- Existing Initialized, non-native raw legacy image. Successful execution
supplies all additional parser/mint/authority checks; no clean-authority,
no-burn, ancestry or custody exclusion is assumed. -/
def NonNative3 (token : solana_pubkey.Pubkey) (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = token ∧ a.copied_data.deref.val.length = 165 ∧
  a.copied_data.deref.val[108]? = some (1#u8) ∧
  (a.copied_data.deref.val.drop 109).take 4 = List.replicate 4 (0#u8)

/-- Decoder fallback on the COMPLETE successful domain. Suffixes are ignored
by spl-token-interface 2.0.0 instruction.rs:477-576. Tags 0..24 exhaust this
processor. Invalid/malformed instructions cannot have a successful instance.
Unchanged includes SyncNative on some OTHER account; on this non-native target
it rejects. Other account positions and aliases are settled by successful
parsing/packing, not assumed distinct here. -/
def fallbackOp3 (r : Receipt1) : Option AmountOp3 := do
  let tag ← r.1.data.slice.val.head?
  let t := tag.val
  let n := littleEndian1 ((r.1.data.slice.val.drop 1).take 8)
  if t = 3 ∨ t = 7 ∨ t = 8 ∨ t = 12 ∨ t = 14 ∨ t = 15 then
    if r.1.data.slice.val.length < (if t = 12 ∨ t = 14 ∨ t = 15 then 10 else 9)
      then none else
    if t = 3 ∨ t = 12 then do
      let source ← metaKey1 r.1 0
      let dest ← metaKey1 r.1 (if t = 12 then 2 else 1)
      pure (.transfer source dest n)
    else if t = 7 ∨ t = 14 then do
      let dest ← metaKey1 r.1 1
      pure (.mint dest n)
    else do
      let source ← metaKey1 r.1 0
      pure (.burn source n)
  else if t = 9 then do
    let source ← metaKey1 r.1 0
    pure (.close source)
  else if t ≤ 24 then pure .unchanged else none

/-- Reuse round 1's exact decoder on its domain, and extend to the source's
suffix-accepting domain. No round-1 definition is changed. -/
def instructionOp3 (r : Receipt1) : Option AmountOp3 :=
  match decodedFlow1 r with
  | some (false, some source, dest, n) => some (.transfer source dest n)
  | some (true, _, dest, n) => some (.mint dest n)
  | some (false, none, dest, n) => some (.mint dest n) -- unreachable for decodedFlow1
  | _ => fallbackOp3 r

/-- (credit,debit), before ancestry accounting. No truncated subtraction. -/
def movement3 (key : solana_pubkey.Pubkey) : AmountOp3 → Nat × Nat
  | .transfer source dest n => if source = dest then (0,0) else
      (if dest = key then n else 0, if source = key then n else 0)
  | .mint dest n => (if dest = key then n else 0,0)
  | .burn source n => (0,if source = key then n else 0)
  | _ => (0,0)

/-- Raw amount projection of one successful Token instruction. Closing the
selected non-native account requires ZERO and deletes its data on Solana;
none is NOT a surviving zero-balance 165-byte account. All other cases keep a
u64 amount; unchanged/irrelevant cases also preserve the eight bytes. -/
def RawEffect3 (op : AmountOp3) (key : solana_pubkey.Pubkey)
    (before after : account_write.AccountCopyV1) : Prop :=
  ∃ a : Nat, vaultAmount1 before = some a ∧ a < 2^64 ∧
    match op with
    | .close source => if source = key then
        a = 0 ∧ after.copied_data.deref.val = []
      else vaultAmount1 after = some a ∧ amountBytes3 after = amountBytes3 before
    | _ => ∃ b : Nat, vaultAmount1 after = some b ∧ b < 2^64 ∧
        b + (movement3 key op).2 = a + (movement3 key op).1 ∧
        (movement3 key op = (0,0) → amountBytes3 after = amountBytes3 before)

/-- Only for the augmented numeric ledger: a deleted account has numeric zero.
RawEffect3 retains deletion separately; vaultAmount1 remains unchanged. -/
def ledgerValue3 (a : account_write.AccountCopyV1) : Nat := (vaultAmount1 a).getD 0

end AspisRefine.Pool.VaultCons
namespace AspisX2
open AspisRefine.Pool.VaultCons AspisRefine.Payment
/-- CONTRACT HYPOTHESIS projecting the adopted SPL-LEGACY-EXEC21 row.
exec returns some ONLY for a successful committed-effect invocation; signers,
metas/borrow identities, deployed program and complete occurrence linkage must
be supplied by the later runtime instance. No D/W/U or final balance occurs.
The scope is one instruction and the explicitly non-native Initialized domain.
Errors/rollback and Frozen-input extension are outside this projection. -/
def _root_.AspisContracts.SPL_LEGACY_EXEC21.amountEffect3
    (exec : solana_instruction.Instruction → PhysicalAccountState → Option PhysicalAccountState)
    (token : solana_pubkey.Pubkey) : Prop :=
  ∀ (r : Receipt1) (before after : PhysicalAccountState) (key : solana_pubkey.Pubkey), r.1.program_id = token →
    NonNative3 token (before key) → exec r.1 before = some after →
    ∃ op, instructionOp3 r = some op ∧ RawEffect3 op key (before key) (after key)
end AspisX2
end
