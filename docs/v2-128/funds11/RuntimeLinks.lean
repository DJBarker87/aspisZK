import f10.Joint

/-!
# V2-PIN-5 Physical-Runtime Links for Native SOL and Legacy SPL Custody

Maps every CPI, readback, and account-write site across the four width-24 Pool
instructions (`AS2I`, `AS2D`, `AS2C`, `ASQ2`) in pinned `AspisV2Pool/Funs.lean`
(`5b6689ea`) and `AspisV2/Funs.lean` (`323ccaad`) to owner-adopted runtime rows:

- V1 SDK, write, lamport, fee-preprocessing, rollback, and non-Pool rows
  (4/10/12 Nov, 18–19 Nov, 8–9 Dec, 11/13/14 Dec, 19 Dec 2026);
- Legacy SPL Token rows `SPL-R1` through `SPL-R5` (owner-adopted 20 Dec 2026;
  legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only);
- Guarded `AS2D` unsigned two-copy CPI readback `UnsignedCopyTwoCallReadbackProposed24`
  (owner-adopted 21 Dec 2026);
- Non-Pool new-account zero-data row `NonPoolNoPoolOwnedForgeRow24` and legacy
  `Tokenkeg` Mint-decimals immutability row `NonPoolSplMintDecimalsRow24`
  (ADOPTED 23 Dec 2026 under the owner's standing authority for faithful
  Solana / SPL Token runtime behaviour; V2 counterpart of V1 G3);
- `ASQ2` verifier CPI return-data attribution row `Asq2VerifierCpiRow24`
  (ADOPTED 23 Dec 2026: trusted toolchain boundary (rustc/SBF compiler,
  Charon/Aeneas translation, Agave execution and CPI return-data attribution);
  V2 specialisation of `CpiReturnDataAttributionRow` (13 Dec 2026) and
  `AgaveExecutesPoolEntrypointRow` (13/14 Dec 2026)), used directly in
  `NativeTerminalW24Link24` and `SplTerminalW24Link24` to make `ASQ2`
  return-data attribution (`DispatchLinkW24`) unconditional.

Extends `HistoryW24` to `PhysicalHistoryW24` (allowing arbitrary interleaved
non-Pool Solana root instructions alongside `AS2I`, `AS2D`, `AS2C`, `ASQ2`,
fee preprocessing, and failed-transaction rollbacks) and proves both
`native_sol_physical_custody_w24` and `legacy_spl_physical_custody_w24`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical

namespace V2.Funds11

open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open AspisV2Pool.pair_forest_w24 AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24 V2.Funds3.WholeDispatch24
open V2.Funds4.NativePoolHandlers24 V2.Funds5 V2.Funds5P V2.Funds10

/-! ## 1. Legacy SPL Token Vault Specification and Physical Shape Invariant -/

/-- Specification of one tracked legacy SPL Token (`Tokenkeg`) vault for a V2 Pool master. -/
structure SplVaultSpec24 where
  masterKey : PK
  vaultKey : PK
  authorityKey : PK
  mintKey : PK
  decimals : U8
  hDecHi : decimals.val ≤ 18

/-- Non-Multisig predicate for the SPL vault authority PDA (port of V1 `NotTokenMultisig`
from `E2ESplRows.lean`): legacy `Tokenkeg` (`program/src/processor.rs:998-1018`,
`validate_owner`) enters the multisig branch iff `owner == token ∧ data_len == 355`. -/
def NotTokenMultisig24 (token : PK) (c : Copy) : Prop :=
  c.copied_owner = token → c.copied_data.deref.val.length ≠ 355

/-- Authority-owner safety invariant (port of V1 `SafeAuthorityOwner` from `E2ESplRows.lean`,
closing both `SPL-F2` 355-byte Multisig and `SPL2-F2` third-program authority hijack). -/
def SafeAuthorityOwner24 (pool token system : PK) (c : Copy) : Prop :=
  (c.copied_owner = system ∨ c.copied_owner = pool ∨ c.copied_owner = token) ∧
  NotTokenMultisig24 token c

/-- Non-amount, non-state custody configuration bytes of a 165-byte legacy SPL Token account:
`mint` (`[0..32)`), `owner/authority` (`[32..64)`), `delegate` (`[72..108)`), and
`is_native`/`delegated_amount`/`close_authority` (`[109..165)`). -/
def CustodyConfigBytes24 (c : Copy) : List U8 :=
  let bs := c.copied_data.deref.val
  bs.take 64 ++ (bs.drop 72).take 36 ++ bs.drop 109

/-- Liveness of a 165-byte legacy SPL Token account: byte 108 is `Initialized` (`1`) or
`Frozen` (`2`), accommodating mint freeze/thaw without breaking custody (port of V1 `Live11`). -/
def LiveTokenState24 (c : Copy) : Prop :=
  c.copied_data.deref.val.length = 165 ∧
  (c.copied_data.deref.val[108]? = some 1#u8 ∨ c.copied_data.deref.val[108]? = some 2#u8)

/-- Static validity of a legacy SPL vault specification (port of V1 `SplVaultSpecValid`
with explicit `incinerator` exclusion for `Tokenkeg` `process_burn`/`process_close_account`). -/
def SplVaultSpecValid24 (pool token system incinerator : PK) (sv : SplVaultSpec24) : Prop :=
  system ≠ token ∧
  pool ≠ token ∧
  sv.authorityKey ≠ system ∧
  sv.authorityKey ≠ incinerator

/-- Physical state invariant for a tracked legacy SPL Token vault (port of V1 `SplVaultShape`). -/
def SplVaultShape24 (pool token system : PK) (sv : SplVaultSpec24) (initial : Copy)
    (st : State) : Prop :=
  (st sv.vaultKey).copied_owner = token ∧
  CustodyConfigBytes24 (st sv.vaultKey) = CustodyConfigBytes24 initial ∧
  LiveTokenState24 (st sv.vaultKey) ∧
  SafeAuthorityOwner24 pool token system (st sv.authorityKey)

/-- Physical SPL Mint decimals invariant at state `st`:
1. The initial vault token account `initial` has its `[0..32)` mint bytes decoding to `sv.mintKey`
   (static deployment check);
2. In state `st`, `sv.mintKey` is owned by `token`, has length `82`, has `is_initialized = 1#u8`
   at byte `45`, and has `decimals = sv.decimals` at byte `44`. -/
def SplMintDecimalsAt24 (token : PK) (sv : SplVaultSpec24) (initial : Copy) (st : State) : Prop :=
  (∃ arr : Array U8 32#usize,
    initial.copied_data.val.take 32 = arr.val ∧
    solana_pubkey.Pubkey.new_from_array arr = .ok sv.mintKey) ∧
  (st sv.mintKey).copied_owner = token ∧
  (st sv.mintKey).copied_data.val.length = 82 ∧
  (st sv.mintKey).copied_data.val[45]? = some 1#u8 ∧
  (st sv.mintKey).copied_data.val[44]? = some sv.decimals

/-- Non-debiting legacy SPL vault transition: preserves `SplVaultShape24` and never
decreases physical token balance `balance (st sv.vaultKey)`. -/
def NonDebitingSplTransition24 (pool token system : PK) (sv : SplVaultSpec24) (initial : Copy)
    (sPre sPost : State) : Prop :=
  SplVaultShape24 pool token system sv initial sPre →
    SplVaultShape24 pool token system sv initial sPost ∧
    balance (sPre sv.vaultKey) ≤ balance (sPost sv.vaultKey)

theorem safeAuthorityOwner24_of_same_owner_len {pool token system : PK} {c1 c2 : Copy}
    (hOwn : c2.copied_owner = c1.copied_owner)
    (hLen : c2.copied_data.deref.val.length = c1.copied_data.deref.val.length)
    (hSafe : SafeAuthorityOwner24 pool token system c1) :
    SafeAuthorityOwner24 pool token system c2 := by
  refine ⟨?_, ?_⟩
  · rw [hOwn]; exact hSafe.1
  · intro hTok
    rw [hLen]
    exact hSafe.2 (hOwn.symm.trans hTok)

theorem nonDebitingSpl24_of_same_owner_data {pool token system : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State}
    (hOwn : (sPost sv.vaultKey).copied_owner = (sPre sv.vaultKey).copied_owner)
    (hData : (sPost sv.vaultKey).copied_data = (sPre sv.vaultKey).copied_data)
    (hAuth : SafeAuthorityOwner24 pool token system (sPre sv.authorityKey) →
      SafeAuthorityOwner24 pool token system (sPost sv.authorityKey)) :
    NonDebitingSplTransition24 pool token system sv initial sPre sPost := by
  intro hShape
  refine ⟨⟨hOwn.trans hShape.1, ?_, ?_, hAuth hShape.2.2.2⟩, ?_⟩
  · unfold CustodyConfigBytes24; rw [hData]; exact hShape.2.1
  · unfold LiveTokenState24; rw [hData]; exact hShape.2.2.1
  · unfold V2.Funds5.balance; rw [hData]

/-! ## 2. Owner-Adopted Runtime Rows (`SPL-R1..R5`, V1 Frame Rows, and `AS2D` Readback) -/

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R1 (`invoke_copy_v1` arm for `AS2I` `InitializeAccount3`)**:
when `account_write::invoke_copy_v1` returns `Ok copy` at account index `idx` on a writable
non-executable account in a distinct-key slice, `copy` equals the immediate post-CPI physical
state at `ai.key`. Together with the already-guarded `V2.Funds5.SignedReadback`
(`invoke_signed_copy_two_v1` arm, proved in `f10.Readback`), this covers both arms of V1
`SPL-R1` (`SignedCopyTwoCpiReadbackRow32`). -/
def SplR1_InvokeCopyOneReadback24
    (ix : solana_instruction.Instruction) (infos : Slice AI) (idx : Usize)
    (sPost : State) : Prop :=
  ∀ (copy : Copy) (ai : AI),
    account_write.invoke_copy_v1 ix infos idx = .ok (.Ok copy) →
    Slice.index_usize infos idx = .ok ai →
    SliceDistinctKeys24 infos →
    InstructionAccountWritable24 ix ai →
    ai.executable = false →
    sPost ai.key = copy

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R2 (`TokenCpiOwnerWriteRow`, narrowed to Agave 4.2.1
System CPIs)**: any System-program CPI (`system ≠ token`, `pool ≠ token`) emitted by the Pool
(`AS2I` master/lane/vault creation including `allocate(165); assign(token)` with `165 ≠ 355`,
`AS2D` page creation, `AS2C` checkpoint creation, `ASQ2` marker creation) preserves
`copied_owner` and `copied_data` on every `token`-owned account and preserves
`SafeAuthorityOwner24` on every key. -/
def SplR2_TokenCpiOwnerWrite24 (pool token system : PK) (sPre sPost : State) : Prop :=
  system ≠ token → pool ≠ token →
    (∀ k, (sPre k).copied_owner = token →
      (sPost k).copied_owner = token ∧ (sPost k).copied_data = (sPre k).copied_data) ∧
    (∀ k, SafeAuthorityOwner24 pool token system (sPre k) →
      SafeAuthorityOwner24 pool token system (sPost k))

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R3 (`SplTokenProgramPoolCpiRow`, narrowed legacy
`Tokenkeg` semantics on Pool CPIs)**:
- Clause (a) (`AS2I` `InitializeAccount3` tag 18): preserves owner and data of every already-live
  clean SPL vault and preserves `SafeAuthorityOwner24` on every key.
- Clause (b) (`AS2D` unsigned `TransferChecked` tag 12): when `sv.authorityKey` is not a signer
  in `infos` (discharged by `SPL-R5`) and `SplVaultShape24` holds, preserves `SplVaultShape24`
  and never decreases `balance (st sv.vaultKey)`.
- Clause (c) (`ASQ2` signed `TransferChecked` tag 12): preserves `SplVaultShape24` across
  settlement (with exact debit derived from guarded `SignedReadback` + `withdrawal_plan_from_checked_values_v1_sound`
  when `sv.vaultKey` is the source, and non-debiting when `sv.vaultKey` is not the source). -/
structure SplR3_TokenProgramPoolCpi24 (pool token system : PK) (sv : SplVaultSpec24)
    (initial : Copy) (authoritySigned : Bool) (infos : Slice AI)
    (sPre sPost : State) : Prop where
  preservesShape :
    SplVaultShape24 pool token system sv initial sPre →
    SplVaultShape24 pool token system sv initial sPost
  unsignedNonDebiting :
    authoritySigned = false →
    (∀ a ∈ infos.val, a.key = sv.authorityKey → a.is_signer = false) →
    SplVaultShape24 pool token system sv initial sPre →
    balance (sPre sv.vaultKey) ≤ balance (sPost sv.vaultKey)

/-- **ADOPTED (owner, 20 Dec 2026; scope `SPL3-S1`) — SPL-R4 (`NonPoolSplTokenCustodyRow`)**:
any committed non-Pool root instruction preserves `SplVaultShape24` and never decreases
`balance (st sv.vaultKey)` for every valid legacy SPL vault `sv`. -/
def SplR4_NonPoolSplTokenCustody24 (pool token system incinerator : PK)
    (sv : SplVaultSpec24) (initial : Copy) (sPre sPost : State) : Prop :=
  SplVaultSpecValid24 pool token system incinerator sv →
    NonDebitingSplTransition24 pool token system sv initial sPre sPost

/-- **ADOPTED (owner, 20 Dec 2026) — SPL-R5 (`RootPdaNonSignerRow`)**:
in a top-level Agave transaction instruction, no canonical off-curve Pool PDA `sv.authorityKey`
carries `is_signer = true`. -/
def SplR5_RootPdaNonSigner24 (pool token system incinerator : PK)
    (sv : SplVaultSpec24) (infos : Slice AI) : Prop :=
  SplVaultSpecValid24 pool token system incinerator sv →
    ∀ a ∈ infos.val, a.key = sv.authorityKey → a.is_signer = false

/-- **ADOPTED (owner, 4/10/12 Nov 2026 class-level delegations, `SOUND-LEDGER.md:2706`) —
V1 non-writable CPI frame (`UnseededWritableRow` / `rows.frame`)**: any account `k` not passed
as a writable account in CPI `infos` is unchanged by the CPI (covers read-only `ASQ2` verifier
CPI `invoke_for_return_data_v1` and System CPIs that do not touch the tracked vault). -/
def UnseededWritableFrameRow24 (infos : Slice AI) (sPre sPost : State) : Prop :=
  ∀ k : PK, (∀ a ∈ infos.val, a.key = k → a.is_writable = false) → sPost k = sPre k

/-- **ADOPTED (owner, 4/10/12 Nov 2026 class-level SDK delegations, `SOUND-LEDGER.md:2706`) —
V1 `AccountMeta::new` specification**: `solana_instruction::AccountMeta::new k signer`
constructs an `AccountMeta` with `pubkey = k`, `is_writable = true`, and `is_signer = signer`. -/
def PoolAccountMetaRow24 : Prop :=
  ∀ (k : PK) (signer : Bool) (am : solana_instruction.account_meta.AccountMeta),
    solana_instruction.account_meta.AccountMeta.new k signer = .ok am →
    am.pubkey = k ∧ am.is_writable = true ∧ am.is_signer = signer

/-- Pre-genesis Solana deployment fact: before `AS2I` executes, no account on-chain is owned
by the freshly deployed Pool program `p`. This is a genuine pre-genesis deployment fact (cannot
be derived from `AS2I` alone); from it, `AS2I` derives `NoPoolCheckpointsAt24`,
`EmptyPoolLanesAt24`, and `spec.invariant` on the post-`AS2I` state. -/
def FreshPoolProgram24 (p : PK) (sPre : State) : Prop :=
  ∀ k : PK, (sPre k).copied_owner ≠ p

/-- **ADOPTED 23 Dec 2026 (faithful Solana / SPL Token runtime behaviour; V2 counterpart of V1 G3)**:
any non-Pool root instruction or non-Pool CPI transitioning an account from `copied_owner ≠ p` to
`copied_owner = p` leaves all of its data bytes zero (`0#u8`). In Agave, only
`SystemInstruction::CreateAccount` / `Assign` can assign owner `p` to an account, leaving its
data zero-filled, and only the owner program `p` may write non-zero bytes to a `p`-owned account. -/
def NonPoolNoPoolOwnedForgeRow24 (p : PK) (sPre sPost : State) : Prop :=
  ∀ k : PK, (sPre k).copied_owner ≠ p → (sPost k).copied_owner = p →
    ∀ b ∈ (sPost k).copied_data.val, b = 0#u8

/-- **ADOPTED 23 Dec 2026 (faithful Solana / SPL Token runtime behaviour; V2 counterpart of V1 G3)**:
in Solana's legacy SPL Token program (`Tokenkeg`, `program/src/processor.rs`), once an 82-byte Mint
account is initialized (`copied_owner = token`, `copied_data[45] = 1#u8`), no non-Pool root
instruction or Tokenkeg CPI can change its owner, length, initialized flag, or byte `44`
(`TOKEN_MINT_DECIMALS_OFFSET`, `decimals`). -/
def NonPoolSplMintDecimalsRow24 (token : PK) (sv : SplVaultSpec24)
    (sPre sPost : State) : Prop :=
  (sPre sv.mintKey).copied_owner = token →
  (sPre sv.mintKey).copied_data.val.length = 82 →
  (sPre sv.mintKey).copied_data.val[45]? = some 1#u8 →
  (sPre sv.mintKey).copied_data.val[44]? = some sv.decimals →
  (sPost sv.mintKey).copied_owner = token ∧
  (sPost sv.mintKey).copied_data.val.length = 82 ∧
  (sPost sv.mintKey).copied_data.val[45]? = some 1#u8 ∧
  (sPost sv.mintKey).copied_data.val[44]? = some sv.decimals

/-! ## 3. Adopted V2 `ASQ2` Verifier-CPI Attribution Row (ADOPTED 23 Dec 2026) -/

/-- Exact deterministic verifier-CPI instruction and 8-account info slice constructed inside
`ASQ2` (`process_pair_forest_terminal_w24`) before calling `account_write.invoke_for_return_data_v1`. -/
def TerminalVerifierCpiCall24 (a : Slice AI) (reqBytes : Bytes)
    (layout : SpendLayout24) (ix : solana_instruction.Instruction) (verInfos : Slice AI) : Prop :=
  ∃ (ai ai1 ai2 ai6 ai7 ai8 ai9 ai10 : AI)
    (am am1 am2 am3 am4 am5 am6 : solana_instruction.account_meta.AccountMeta)
    (v : alloc.vec.Vec U8)
    (c0 c1 c2 c3 c4 c5 c6 c7 : AI × (AI → Unit)),
    Slice.index_usize a 0#usize = .ok ai ∧
    Slice.index_usize a 1#usize = .ok ai1 ∧
    Slice.index_usize a 2#usize = .ok ai2 ∧
    Slice.index_usize a layout.registry_start = .ok ai6 ∧
    Slice.index_usize a (Usize.wrapping_add layout.registry_start 1#usize) = .ok ai7 ∧
    Slice.index_usize a layout.verifier_index = .ok ai8 ∧
    Slice.index_usize a layout.proof_index = .ok ai9 ∧
    Slice.index_usize a layout.vcheck_index = .ok ai10 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai9.key false = .ok am ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai.key false = .ok am1 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai1.key false = .ok am2 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai2.key false = .ok am3 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai6.key false = .ok am4 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai7.key false = .ok am5 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai10.key false = .ok am6 ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 reqBytes = .ok v ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai9 = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai1 = .ok c2 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai2 = .ok c3 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai6 = .ok c4 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai7 = .ok c5 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai10 = .ok c6 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai8 = .ok c7 ∧
    ix = { program_id := ai8.key,
           accounts := alloc.slice.Slice.into_vec
             (Array.to_slice (Array.make 7#usize [am, am1, am2, am3, am4, am5, am6])),
           data := v } ∧
    verInfos = Array.to_slice (Array.make 8#usize [c0.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1])

theorem terminalVerifierCpiCall24_unique {a : Slice AI} {reqBytes : Bytes}
    {layout : SpendLayout24} {ix1 ix2 : solana_instruction.Instruction} {v1 v2 : Slice AI}
    (h1 : TerminalVerifierCpiCall24 a reqBytes layout ix1 v1)
    (h2 : TerminalVerifierCpiCall24 a reqBytes layout ix2 v2) :
    ix1 = ix2 ∧ v1 = v2 := by
  obtain ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
    c0, c1, c2, c3, c4, c5, c6, c7,
    h0, h1a, h2a, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, rfl⟩ := h1
  obtain ⟨ai', ai1', ai2', ai6', ai7', ai8', ai9', ai10', am', am1', am2', am3', am4', am5', am6', v',
    c0', c1', c2', c3', c4', c5', c6', c7',
    h0', h1a', h2a', h6', h7', h8', h9', h10', hm0', hm1', hm2', hm3', hm4', hm5', hm6', hv',
    hc0', hc1', hc2', hc3', hc4', hc5', hc6', hc7', rfl, rfl⟩ := h2
  cases Result.ok_injective (h0.symm.trans h0')
  cases Result.ok_injective (h1a.symm.trans h1a')
  cases Result.ok_injective (h2a.symm.trans h2a')
  cases Result.ok_injective (h6.symm.trans h6')
  cases Result.ok_injective (h7.symm.trans h7')
  cases Result.ok_injective (h8.symm.trans h8')
  cases Result.ok_injective (h9.symm.trans h9')
  cases Result.ok_injective (h10.symm.trans h10')
  cases Result.ok_injective (hm0.symm.trans hm0')
  cases Result.ok_injective (hm1.symm.trans hm1')
  cases Result.ok_injective (hm2.symm.trans hm2')
  cases Result.ok_injective (hm3.symm.trans hm3')
  cases Result.ok_injective (hm4.symm.trans hm4')
  cases Result.ok_injective (hm5.symm.trans hm5')
  cases Result.ok_injective (hm6.symm.trans hm6')
  cases Result.ok_injective (hv.symm.trans hv')
  cases Result.ok_injective (hc0.symm.trans hc0')
  cases Result.ok_injective (hc1.symm.trans hc1')
  cases Result.ok_injective (hc2.symm.trans hc2')
  cases Result.ok_injective (hc3.symm.trans hc3')
  cases Result.ok_injective (hc4.symm.trans hc4')
  cases Result.ok_injective (hc5.symm.trans hc5')
  cases Result.ok_injective (hc6.symm.trans hc6')
  cases Result.ok_injective (hc7.symm.trans hc7')
  exact ⟨rfl, rfl⟩

theorem terminalVerifierCpiReturn24_iff_exists_call {a : Slice AI} {reqBytes : Bytes}
    {layout : SpendLayout24} {retBytes : Bytes} :
    TerminalVerifierCpiReturn24 a reqBytes layout retBytes ↔
      ∃ ix verInfos ret_prog ret_vec,
        TerminalVerifierCpiCall24 a reqBytes layout ix verInfos ∧
        account_write.invoke_for_return_data_v1 ix verInfos = .ok (.Ok (some (ret_prog, ret_vec))) ∧
        alloc.vec.Vec.deref ret_vec = retBytes := by
  constructor
  · rintro ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hinv, hderef⟩
    exact ⟨_, _, rp, rv,
      ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
        c0, c1, c2, c3, c4, c5, c6, c7,
        h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, rfl⟩,
      hinv, hderef⟩
  · rintro ⟨_, _, rp, rv,
      ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
        c0, c1, c2, c3, c4, c5, c6, c7,
        h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
        hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, rfl⟩,
      hinv, hderef⟩
    exact ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hinv, hderef⟩

/-- Cross-crate read agreement on the forwarded read-only lane account (`a[2]` ↔ `accounts[3]`):
since `Forwarded a layout accounts` gives `l2.data = ai3.data` and the verifier CPI borrows
`ai3` read-only, the byte slice borrowed by `AspisV2.solana_account_info.AccountInfo.try_borrow_data`
equals the byte slice borrowed by `AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data`. -/
def ForwardedLaneBorrowAgree24 (a : Slice AI)
    (accounts : Slice AspisV2.solana_account_info.AccountInfo) : Prop :=
  ∀ (l2 : AI) (ai3 : AspisV2.solana_account_info.AccountInfo)
    (vV : core.cell.Ref (Slice U8))
    (bV : core.result.Result (core.cell.Ref (Slice U8))
      AspisV2.solana_program_error.ProgramError → Unit) (sV : Slice U8)
    (vP : core.cell.Ref (Slice U8))
    (bP : core.result.Result (core.cell.Ref (Slice U8))
      solana_program_error.ProgramError → Unit) (sP : Slice U8),
    Slice.index_usize a 2#usize = .ok l2 →
    Slice.index_usize accounts 3#usize = .ok ai3 →
    _root_.solana_account_info.AccountInfo.try_borrow_data ai3 = .ok (.Ok vV, bV) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref vV = .ok sV →
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data l2 = .ok (.Ok vP, bP) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref vP = .ok sP →
    sV = sP

/-- Parametric form of `Asq2VerifierCpiRow24` for satisfiability and refutability. -/
def Asq2VerifierCpiParam24
    (invRet : solana_instruction.Instruction → Slice AI →
      Result (core.result.Result (Option (PK × alloc.vec.Vec U8)) solana_program_error.ProgramError))
    (adapterFn : PK → Slice AspisV2.solana_account_info.AccountInfo → Bytes →
      Result (core.result.Result (alloc.vec.Vec U8) AspisV2.solana_program_error.ProgramError))
    (setRet : Bytes → Result Unit)
    (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  ∀ ix infos vpk retVec,
    TerminalVerifierCpiCall24 a data layout ix infos →
    invRet ix infos = .ok (.Ok (some (vpk, retVec))) →
    alloc.vec.Vec.deref retVec = ret →
    ∃ verifier accounts vec,
      Slice.index_usize a layout.verifier_index = .ok verifier ∧
      verifier.key = vpk ∧
      Forwarded a layout accounts ∧
      ForwardedLaneBorrowAgree24 a accounts ∧
      adapterFn verifier.key accounts data = .ok (.Ok vec) ∧
      setRet (alloc.vec.Vec.deref vec) = .ok () ∧
      alloc.vec.Vec.deref vec = ret

/-- ADOPTED 23 Dec 2026: trusted toolchain boundary (rustc/SBF compiler, Charon/Aeneas
translation, Agave execution and CPI return-data attribution); V2 specialisation of
`CpiReturnDataAttributionRow` (13 Dec 2026) and `AgaveExecutesPoolEntrypointRow`
(13/14 Dec 2026). -/
def Asq2VerifierCpiRow24 (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  Asq2VerifierCpiParam24
    account_write.invoke_for_return_data_v1
    AspisV2.r1_pool_adapter_w24.process_w24
    AspisV2.set_return_data_v1
    a layout data ret

/-- **Unconditional `ASQ2` return-data attribution**: derived from the 23 Dec adopted
`Asq2VerifierCpiRow24` and `TerminalVerifierCpiReturn24`, discharging `DispatchLinkW24`,
attributing the return-data program ID to `verifier.key`, and exposing cross-crate lane-borrow
agreement `ForwardedLaneBorrowAgree24`. -/
theorem asq2_return_data_attribution {a : Slice AI} {layout : SpendLayout24} {data ret : Bytes}
    (hRow : Asq2VerifierCpiRow24 a layout data ret)
    (hCpi : TerminalVerifierCpiReturn24 a data layout ret) :
    ∃ verifier accounts vec,
      Slice.index_usize a layout.verifier_index = .ok verifier ∧
      Forwarded a layout accounts ∧
      ForwardedLaneBorrowAgree24 a accounts ∧
      AspisV2.r1_pool_adapter_w24.process_w24 verifier.key accounts data = .ok (.Ok vec) ∧
      AspisV2.set_return_data_v1 (alloc.vec.Vec.deref vec) = .ok () ∧
      alloc.vec.Vec.deref vec = ret := by
  obtain ⟨ix, infos, vpk, retVec, hCall, hInv, hDeref⟩ :=
    terminalVerifierCpiReturn24_iff_exists_call.mp hCpi
  obtain ⟨verifier, accounts, vec, hVer, _, hFwd, hLane, hAdapt, hSet, hRetEq⟩ :=
    hRow ix infos vpk retVec hCall hInv hDeref
  exact ⟨verifier, accounts, vec, hVer, hFwd, hLane, hAdapt, hSet, hRetEq⟩

/-- `Asq2VerifierCpiRow24` unconditionally implies `DispatchLinkW24`. -/
theorem dispatchLinkW24_of_asq2VerifierCpiRow24 {a : Slice AI} {layout : SpendLayout24}
    {data ret : Bytes}
    (hRow : Asq2VerifierCpiRow24 a layout data ret) :
    DispatchLinkW24 a layout data ret := by
  intro hCpi
  obtain ⟨verifier, accounts, vec, hVer, hFwd, _, hAdapt, hSet, hRetEq⟩ :=
    asq2_return_data_attribution hRow hCpi
  exact ⟨verifier, accounts, vec, hVer, hFwd, hAdapt, hSet, hRetEq⟩

/-! ## 4. Discharging Custody Preservation Lemmas from Adopted Rows -/

/-- Under `SPL-R2`, any System CPI (`AS2I`/`AS2D`/`AS2C`/`ASQ2` PDA or marker creation)
preserves `SplVaultShape24` and leaves the tracked SPL vault balance identically unchanged. -/
theorem spl_r2_preserves_shape_and_cash {pool token system incinerator : PK}
    {sv : SplVaultSpec24} {initial : Copy} {sPre sPost : State}
    (hVal : SplVaultSpecValid24 pool token system incinerator sv)
    (hR2 : SplR2_TokenCpiOwnerWrite24 pool token system sPre sPost)
    (hShape : SplVaultShape24 pool token system sv initial sPre) :
    SplVaultShape24 pool token system sv initial sPost ∧
    cash ⟨sv.vaultKey, false⟩ sPost = cash ⟨sv.vaultKey, false⟩ sPre := by
  have ⟨hTok, hAuth⟩ := hR2 hVal.1 hVal.2.1
  have ⟨hOwn, hData⟩ := hTok sv.vaultKey hShape.1
  refine ⟨⟨hOwn, ?_, ?_, hAuth sv.authorityKey hShape.2.2.2⟩, ?_⟩
  · unfold CustodyConfigBytes24; rw [hData]; exact hShape.2.1
  · unfold LiveTokenState24; rw [hData]; exact hShape.2.2.1
  · simp only [cash, Bool.false_eq_true, ↓reduceIte, V2.Funds5.balance, hData]

/-- Under `UnseededWritableFrameRow24` (V1 4/10/12 Nov), a read-only CPI (such as `ASQ2`'s
7-account read-only verifier CPI) preserves both `SplVaultShape24` and `cash` when neither
`sv.vaultKey` nor `sv.authorityKey` is writable in `infos`. -/
theorem readonly_cpi_preserves_spl_and_cash {pool token system : PK}
    {sv : SplVaultSpec24} {initial : Copy} {infos : Slice AI} {sPre sPost : State}
    (hFrame : UnseededWritableFrameRow24 infos sPre sPost)
    (hVaultRo : ∀ a ∈ infos.val, a.key = sv.vaultKey → a.is_writable = false)
    (hAuthRo : ∀ a ∈ infos.val, a.key = sv.authorityKey → a.is_writable = false)
    (hShape : SplVaultShape24 pool token system sv initial sPre) :
    SplVaultShape24 pool token system sv initial sPost ∧
    cash ⟨sv.vaultKey, false⟩ sPost = cash ⟨sv.vaultKey, false⟩ sPre := by
  have hv := hFrame sv.vaultKey hVaultRo
  have ha := hFrame sv.authorityKey hAuthRo
  refine ⟨⟨by rw [hv]; exact hShape.1, by rw [hv]; exact hShape.2.1,
    by rw [hv]; exact hShape.2.2.1, by rw [ha]; exact hShape.2.2.2⟩, ?_⟩
  simp only [cash, Bool.false_eq_true, ↓reduceIte, hv]

/-- Under `SPL-R2`, any System CPI preserves `SplMintDecimalsAt24` because `sv.mintKey` is
owned by `token`. -/
theorem spl_r2_preserves_mint_decimals {pool token system incinerator : PK}
    {sv : SplVaultSpec24} {initial : Copy} {sPre sPost : State}
    (hVal : SplVaultSpecValid24 pool token system incinerator sv)
    (hR2 : SplR2_TokenCpiOwnerWrite24 pool token system sPre sPost)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost := by
  have ⟨hOwn, hData⟩ := (hR2 hVal.1 hVal.2.1).1 sv.mintKey hMint.2.1
  exact ⟨hMint.1, hOwn, by rw [hData]; exact hMint.2.2.1,
    by rw [hData]; exact hMint.2.2.2.1, by rw [hData]; exact hMint.2.2.2.2⟩

/-- Under `NonPoolSplMintDecimalsRow24` (ADOPTED 23 Dec 2026), any non-Pool root instruction or
non-Pool CPI preserves `SplMintDecimalsAt24`. -/
theorem nonPoolSplMintDecimals_preserves {token : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State}
    (hRow : NonPoolSplMintDecimalsRow24 token sv sPre sPost)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost :=
  ⟨hMint.1, hRow hMint.2.1 hMint.2.2.1 hMint.2.2.2.1 hMint.2.2.2.2⟩

/-- Under `PreprocessFeePayerOwnerRow24` or `FailedTransactionRollbackRow24`, every account keeps
its exact owner and data bytes, so `SplMintDecimalsAt24` is preserved. -/
theorem owner_data_eq_preserves_mint_decimals {token : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State}
    (hOwn : ∀ k, (sPost k).copied_owner = (sPre k).copied_owner)
    (hData : ∀ k, (sPost k).copied_data = (sPre k).copied_data)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost :=
  ⟨hMint.1, (hOwn sv.mintKey).trans hMint.2.1,
   by rw [hData sv.mintKey]; exact hMint.2.2.1,
   by rw [hData sv.mintKey]; exact hMint.2.2.2.1,
   by rw [hData sv.mintKey]; exact hMint.2.2.2.2⟩

/-- Under `WriteAccountDataEffect24`, writing any account whose data length differs from `82`
(such as a `384 B` master, `928 B` lane, `200 B` checkpoint, `48 B` marker, or `5184 B` root page)
preserves `SplMintDecimalsAt24` without any extra disjointness assumption. -/
theorem write_preserves_mint_decimals_of_len_ne {token : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State} {ai : AI} {lo hi : Usize} {bytes : Bytes}
    (hWrite : WriteAccountDataEffect24 sPre sPost ai lo hi bytes)
    (hLenNe : (sPre ai.key).copied_data.val.length ≠ 82)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost := by
  have hNe : sv.mintKey ≠ ai.key := fun hEq => hLenNe (hEq ▸ hMint.2.2.1)
  have hSame := hWrite.2.2.2.2.2.2 sv.mintKey hNe
  exact ⟨hMint.1, by rw [hSame]; exact hMint.2.1, by rw [hSame]; exact hMint.2.2.1,
    by rw [hSame]; exact hMint.2.2.2.1, by rw [hSame]; exact hMint.2.2.2.2⟩

/-- Any `WriteAccountDataEffect24` with `82 < hi.val` implies `length ≥ hi.val > 82`, hence
preserves `SplMintDecimalsAt24`. -/
theorem write_preserves_mint_decimals_of_hi_gt82 {token : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State} {ai : AI} {lo hi : Usize} {bytes : Bytes}
    (hWrite : WriteAccountDataEffect24 sPre sPost ai lo hi bytes)
    (hGt : 82 < hi.val)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost :=
  write_preserves_mint_decimals_of_len_ne hWrite (by have := hWrite.2.1; omega) hMint

/-- Under `WriteRootPageEffectLink24`, every root-page write whose `AppendOne` end offset exceeds
`82` preserves `SplMintDecimalsAt24`. -/
theorem page_write_preserves_mint_decimals {token : PK} {sv : SplVaultSpec24}
    {initial : Copy} {sPre sPost : State} {pg : AI} {w : pair_forest_w24.RootPageWrite24}
    (hPage : WriteRootPageEffectLink24 pg w sPre sPost)
    (hAppGt : ∀ rs rb nf, w = .AppendOne rs rb nf → 82 < (Usize.wrapping_add rs 40#usize).val)
    (hMint : SplMintDecimalsAt24 token sv initial sPre) :
    SplMintDecimalsAt24 token sv initial sPost := by
  cases w with
  | TwoRootPrefix _ => exact write_preserves_mint_decimals_of_hi_gt82 hPage (by decide) hMint
  | OneRootPrefix _ => exact write_preserves_mint_decimals_of_hi_gt82 hPage (by decide) hMint
  | AppendOne rs rb nf =>
    obtain ⟨u, h1, h2⟩ := hPage
    have hGt := hAppGt rs rb nf rfl
    have hLenPre : 82 < (sPre pg.key).copied_data.val.length := lt_of_lt_of_le hGt h1.2.1
    have hFit : rs.val + (Array.to_slice rb).val.length ≤ (sPre pg.key).copied_data.val.length := by
      have := h1.1; have := h1.2.1; have := h1.2.2.1; omega
    have hLenU : (u pg.key).copied_data.val.length = (sPre pg.key).copied_data.val.length := by
      rw [h1.2.2.2.2.2.1, spliceBytes_length hFit]
    have hM1 := write_preserves_mint_decimals_of_len_ne h1 (by omega) hMint
    exact write_preserves_mint_decimals_of_len_ne h2 (by omega) hM1

/-- Under `WriteAccountDataEffect24`, writing any account `ai` distinct from `sv.vaultKey`
preserves `SplVaultShape24` (including `SafeAuthorityOwner24`, because `write_account_data_v1`
preserves `copied_owner` and byte length) and preserves `cash`. -/
theorem write_preserves_spl_shape {pool token system : PK}
    {sv : SplVaultSpec24} {initial : Copy} {sPre sPost : State}
    {ai : AI} {lo hi : Usize} {bytes : Bytes}
    (hWrite : WriteAccountDataEffect24 sPre sPost ai lo hi bytes)
    (hNe : sv.vaultKey ≠ ai.key)
    (hShape : SplVaultShape24 pool token system sv initial sPre) :
    SplVaultShape24 pool token system sv initial sPost ∧
    cash ⟨sv.vaultKey, false⟩ sPost = cash ⟨sv.vaultKey, false⟩ sPre := by
  have hv : sPost sv.vaultKey = sPre sv.vaultKey := hWrite.2.2.2.2.2.2 sv.vaultKey hNe
  have hAuth : SafeAuthorityOwner24 pool token system (sPost sv.authorityKey) := by
    by_cases hEq : sv.authorityKey = ai.key
    · rw [hEq]
      have hFit : lo.val + bytes.val.length ≤ (sPre ai.key).copied_data.val.length := by
        have := hWrite.1; have := hWrite.2.1; have := hWrite.2.2.1; omega
      have hLen : (sPost ai.key).copied_data.deref.val.length =
          (sPre ai.key).copied_data.deref.val.length := by
        have hDeref (v : alloc.vec.Vec U8) : v.deref.val = v.val := by
          simp [alloc.vec.Vec.deref, Slice.from_val]
        rw [hDeref, hDeref, hWrite.2.2.2.2.2.1, spliceBytes_length hFit]
      exact safeAuthorityOwner24_of_same_owner_len hWrite.2.2.2.1 hLen
        (hEq ▸ hShape.2.2.2)
    · rw [hWrite.2.2.2.2.2.2 sv.authorityKey hEq]
      exact hShape.2.2.2
  refine ⟨⟨by rw [hv]; exact hShape.1, by rw [hv]; exact hShape.2.1,
    by rw [hv]; exact hShape.2.2.1, hAuth⟩, ?_⟩
  simp only [cash, Bool.false_eq_true, ↓reduceIte, hv]

/-- Under `WriteRootPageEffectLink24`, writing a root page distinct from `sv.vaultKey`
preserves `SplVaultShape24` and `cash`. -/
theorem page_write_preserves_spl_shape {pool token system : PK}
    {sv : SplVaultSpec24} {initial : Copy} {sPre sPost : State}
    {pg : AI} {w : pair_forest_w24.RootPageWrite24}
    (hPage : WriteRootPageEffectLink24 pg w sPre sPost)
    (hNe : sv.vaultKey ≠ pg.key)
    (hShape : SplVaultShape24 pool token system sv initial sPre) :
    SplVaultShape24 pool token system sv initial sPost ∧
    cash ⟨sv.vaultKey, false⟩ sPost = cash ⟨sv.vaultKey, false⟩ sPre := by
  cases w with
  | AppendOne _ _ _ =>
    obtain ⟨u, h1, h2⟩ := hPage
    have ⟨hS1, hC1⟩ := write_preserves_spl_shape h1 hNe hShape
    have ⟨hS2, hC2⟩ := write_preserves_spl_shape h2 hNe hS1
    exact ⟨hS2, hC2.trans hC1⟩
  | OneRootPrefix _ => exact write_preserves_spl_shape hPage hNe hShape
  | TwoRootPrefix _ => exact write_preserves_spl_shape hPage hNe hShape

/-- Under `WriteAccountDataEffect24`, writing any account distinct from `vaultKey` preserves
its exact physical copy (and hence `copied_owner`). -/
theorem write_preserves_owner {p vaultKey : PK} {sPre sPost : State}
    {ai : AI} {lo hi : Usize} {bytes : Bytes}
    (hWrite : WriteAccountDataEffect24 sPre sPost ai lo hi bytes)
    (hNe : vaultKey ≠ ai.key)
    (hOwn : (sPre vaultKey).copied_owner = p) :
    (sPost vaultKey).copied_owner = p := by
  rw [hWrite.2.2.2.2.2.2 vaultKey hNe]; exact hOwn

/-- Under `WriteRootPageEffectLink24`, writing a root page distinct from `vaultKey` preserves
`copied_owner`. -/
theorem page_write_preserves_owner {p vaultKey : PK} {sPre sPost : State}
    {pg : AI} {w : pair_forest_w24.RootPageWrite24}
    (hPage : WriteRootPageEffectLink24 pg w sPre sPost)
    (hNe : vaultKey ≠ pg.key)
    (hOwn : (sPre vaultKey).copied_owner = p) :
    (sPost vaultKey).copied_owner = p := by
  cases w with
  | AppendOne _ _ _ =>
    obtain ⟨u, h1, h2⟩ := hPage
    exact write_preserves_owner h2 hNe (write_preserves_owner h1 hNe hOwn)
  | OneRootPrefix _ => exact write_preserves_owner hPage hNe hOwn
  | TwoRootPrefix _ => exact write_preserves_owner hPage hNe hOwn

/-- Under `TransferLamportsEffect24`, every account keeps its exact `copied_owner`. -/
theorem transfer_lamports_preserves_owner {p vaultKey : PK} {sPre sPost : State}
    {src dst : AI} {amt : U64}
    (hTr : TransferLamportsEffect24 sPre sPost src dst amt)
    (hOwn : (sPre vaultKey).copied_owner = p) :
    (sPost vaultKey).copied_owner = p := by
  by_cases hSrc : vaultKey = src.key
  · rw [hSrc, hTr.2.2.1]; exact hSrc ▸ hOwn
  · by_cases hDst : vaultKey = dst.key
    · rw [hDst, hTr.2.2.2.2.2.1]; exact hDst ▸ hOwn
    · rw [hTr.2.2.2.2.2.2.2.2 vaultKey hSrc hDst]; exact hOwn

/-- **Native SOL Invariant Preservation from Translated Pool Execution (`processAtW24`)**:
without any additional runtime row beyond `processAtW24`, every committed `AS2I`, `AS2D`,
`AS2C`, or `ASQ2` Pool root preserves native SOL vault ownership `(st vaultKey).copied_owner = p`. -/
theorem native_processAtW24_preserves_owner {p cb cl vaultKey s t e}
    (hStep : processAtW24 p ⟨vaultKey, true⟩ cb cl s t e)
    (hOwn : (s vaultKey).copied_owner = p) :
    (t vaultKey).copied_owner = p := by
  obtain ⟨accounts, data, top, _, link⟩ := hStep
  obtain ⟨_, length, dispatched⟩ := V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  cases tag : classifyPoolMagic data <;> rw [tag] at link route <;> try exact False.elim link
  case as2i =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
    obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
      r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
      _, _, _, _, _, _, _, _, _, _⟩ :=
      write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
    obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, atom, _,
      k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩ :=
      link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
        ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
    have hO0 : (s0 vaultKey).copied_owner = p := (atom vaultKey hOwn).1
    exact write_preserves_owner h8 k8 (write_preserves_owner h7 k7
      (write_preserves_owner h6 k6 (write_preserves_owner h5 k5
      (write_preserves_owner h4 k4 (write_preserves_owner h3 k3
      (write_preserves_owner h2 k2 (write_preserves_owner h1 k1
      (write_preserves_owner h0 k0 hO0))))))))
  case as2d =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
      deposit_calls_exact h
    obtain ⟨_, prep, settled, hp, hs, _, write⟩ :=
      link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
    obtain ⟨_, _, _, _, _, _, _, _, _, wr⟩ := calls
    obtain ⟨ai, pg, j, w, hl, hj, hpg, _, _, _⟩ :=
      write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ wr
    obtain ⟨kl, kp, u, lw, pw⟩ := write _ _ _ _ hl hj hpg
    have hOp : (prep vaultKey).copied_owner = p := (hp vaultKey hOwn).1
    have hOs : (settled vaultKey).copied_owner = p := (hs vaultKey hOp).1
    exact page_write_preserves_owner pw kp (write_preserves_owner lw kl hOs)
  case as2c =>
    obtain ⟨r, ⟨⟩, hr, h⟩ := route
    obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
      checkpoint_calls_exact h
    obtain ⟨_, kc, km, prep, mid, atom, _, cw, mw⟩ :=
      link r hr _ _ _ _ _ _ _ _ _ _ _ calls
    have hOp : (prep vaultKey).copied_owner = p := (atom vaultKey hOwn).1
    exact write_preserves_owner mw km (write_preserves_owner cw kc hOp)
  case asq2 =>
    obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
    obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
      m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
      terminal_calls_exact h
    obtain ⟨_, _, prep, mid, settled, atom, _, first, second, writes⟩ :=
      link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
        m marker payer system w f nf serial len ret bytes root idx calls
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mark, _, _, _, _, _, _, _, _, _, write⟩ := calls
    have hOp : (prep vaultKey).copied_owner = p := (atom vaultKey hOwn).1
    have hLeg : ∀ {s1 s2 x}, Leg p m ⟨vaultKey, true⟩ s1 s2 x →
        (s1 vaultKey).copied_owner = p → (s2 vaultKey).copied_owner = p := by
      intro s1 s2 x hL hO
      rcases x with _ | (spl | nat)
      · exact hL ▸ hO
      · exact Bool.noConfusion hL.1
      · obtain ⟨_, src, dst, _, _, _, hTr⟩ := hL
        exact transfer_lamports_preserves_owner hTr hO
    have hOm := hLeg first hOp
    have hOs := hLeg second hOm
    obtain ⟨l, pg, m', j, wPage, bMark, hl, hj, hpg, hm', img, _, _, mwCall, _⟩ :=
      write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ write
    obtain ⟨kl, kp, km, u, rSt, lw, pw, _, _, mw⟩ := writes _ _ _ _ _ _ hl hj hpg hm' img mwCall
    exact write_preserves_owner mw km (page_write_preserves_owner pw kp (write_preserves_owner lw kl hOs))

/-- Under `PreprocessFeePayerOwnerRow24` or `FailedTransactionRollbackRow24`, every account
keeps its exact owner and data bytes, so `SplVaultShape24` and SPL `cash` are preserved. -/
theorem owner_data_eq_preserves_spl {pool token system : PK}
    {sv : SplVaultSpec24} {initial : Copy} {sPre sPost : State}
    (hOwn : ∀ k, (sPost k).copied_owner = (sPre k).copied_owner)
    (hData : ∀ k, (sPost k).copied_data = (sPre k).copied_data)
    (hShape : SplVaultShape24 pool token system sv initial sPre) :
    SplVaultShape24 pool token system sv initial sPost ∧
    cash ⟨sv.vaultKey, false⟩ sPost = cash ⟨sv.vaultKey, false⟩ sPre := by
  have hAuth : SafeAuthorityOwner24 pool token system (sPost sv.authorityKey) :=
    safeAuthorityOwner24_of_same_owner_len (hOwn sv.authorityKey)
      (by rw [hData sv.authorityKey]) hShape.2.2.2
  refine ⟨⟨(hOwn sv.vaultKey).trans hShape.1,
    by unfold CustodyConfigBytes24; rw [hData sv.vaultKey]; exact hShape.2.1,
    by unfold LiveTokenState24; rw [hData sv.vaultKey]; exact hShape.2.2.1, hAuth⟩, ?_⟩
  simp only [cash, Bool.false_eq_true, ↓reduceIte, V2.Funds5.balance, hData sv.vaultKey]

/-- Under `AtomPoolOwnerWriteRow24` (8 Dec 2026), any non-Pool instruction or System CPI
preserves Pool ownership of a native SOL vault and never decreases its lamports. -/
theorem atom_preserves_native_vault {p : PK} {v : Vault} {sPre sPost : State}
    (hNat : v.native = true)
    (hAtom : AtomPoolOwnerWriteRow24 p sPre sPost)
    (hOwn : (sPre v.key).copied_owner = p) :
    (sPost v.key).copied_owner = p ∧
    cash v sPre ≤ cash v sPost ∧
    Keeps p sPre sPost := by
  have ⟨hOwn', _, hLe⟩ := hAtom v.key hOwn
  refine ⟨hOwn', ?_, fun k hk => markerOccupied_preserved_nonPool hAtom hk⟩
  simp only [cash, hNat, ↓reduceIte]
  exact hLe

/-! ## 5. Physical Pool Step Derived from Adopted SPL/Frame Rows and Translated Pool Code -/

/-- Custody invariant parameterized over asset kind:
- For native SOL (`v.native = true`), the tracked vault remains Pool-owned (`copied_owner = p`).
- For legacy SPL (`v.native = false`), the tracked vault satisfies `SplVaultShape24`. -/
inductive VaultCustodySpec (p : PK) where
  | native (vaultKey : PK)
  | spl (token system incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)

def VaultCustodySpec.toVault {p : PK} : VaultCustodySpec p → Vault
  | .native k => ⟨k, true⟩
  | .spl _ _ _ sv _ => ⟨sv.vaultKey, false⟩

def VaultCustodySpec.invariant {p : PK} : VaultCustodySpec p → State → Prop
  | .native k, st => (st k).copied_owner = p
  | .spl token system _ sv initial, st =>
      SplVaultShape24 p token system sv initial st ∧
      SplMintDecimalsAt24 token sv initial st

def VaultCustodySpec.valid {p : PK} : VaultCustodySpec p → Prop
  | .native _ => True
  | .spl token system incinerator sv _ => SplVaultSpecValid24 p token system incinerator sv

/-- Exact CPI-site witness for `AS2I`'s `InitializeAccount3` (tag `18`) `invoke_copy_v1` call
(`AspisV2Pool/Funs.lean`, `processor.initialize_vault_account` / `create_initialize_accounts_24`):
binds `ix0` (`program_id = token`, 2-entry `accounts = [new vault false, new_readonly mint false]`,
and exact 33-byte payload `[SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT (18#u8)] ++ authority`) and
the 3-account slice `infos0` cloned from `[vault_account, mint, token_program]` at indices
`10, 9, 11` directly to `account_write.invoke_copy_v1 ix0 infos0 0#usize`. -/
def InitSplVaultCpiCall24 (p token : PK) (a : Slice AI)
    (ix0 : solana_instruction.Instruction) (infos0 : Slice AI) : Prop :=
  ∃ (masterAI mintAI tokenAI vaultAI : AI)
    (authority : PK) (authBump : U8)
    (data1 data2 : alloc.vec.Vec U8) (authSlice : Slice U8)
    (am am1 : solana_instruction.account_meta.AccountMeta)
    (c0 c1 c2 : AI × (AI → Unit)) (copy : Copy),
    Slice.index_usize a 0#usize = .ok masterAI ∧
    Slice.index_usize a 9#usize = .ok mintAI ∧
    Slice.index_usize a 10#usize = .ok vaultAI ∧
    Slice.index_usize a 11#usize = .ok tokenAI ∧
    vault.pool_v1_vault_authority_address p masterAI.key = .ok (authority, authBump) ∧
    alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 33#usize)
      processor.SPL_TOKEN_INITIALIZE_ACCOUNT3_DISCRIMINANT = .ok data1 ∧
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref authority = .ok authSlice ∧
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 authSlice = .ok data2 ∧
    solana_instruction.account_meta.AccountMeta.new vaultAI.key false = .ok am ∧
    solana_instruction.account_meta.AccountMeta.new_readonly mintAI.key false = .ok am1 ∧
    ix0 = {
      program_id := token,
      accounts := alloc.slice.Slice.into_vec
        (Array.to_slice (Array.make 2#usize [am, am1])),
      data := data2
    } ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone vaultAI = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone mintAI = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone tokenAI = .ok c2 ∧
    infos0 = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1]) ∧
    account_write.invoke_copy_v1 ix0 infos0 0#usize = .ok (.Ok copy)

/-- Uniqueness of `(ix0, infos0)` in `InitSplVaultCpiCall24` for fixed `(p, token, a)`. -/
theorem initSplVaultCpiCall24_unique {p token : PK} {a : Slice AI}
    {ix1 ix2 : solana_instruction.Instruction} {inf1 inf2 : Slice AI}
    (h1 : InitSplVaultCpiCall24 p token a ix1 inf1)
    (h2 : InitSplVaultCpiCall24 p token a ix2 inf2) :
    ix1 = ix2 ∧ inf1 = inf2 := by
  obtain ⟨m1, mi1, to1, va1, au1, ab1, d11, d21, as1, am1, am11, c01, c11, c21, _,
    hm1, hmi1, hva1, hto1, hau1, hd11, has1, hd21, ham1, ham11, rfl, hc01, hc11, hc21, rfl, _⟩ := h1
  obtain ⟨m2, mi2, to2, va2, au2, ab2, d12, d22, as2, am2, am12, c02, c12, c22, _,
    hm2, hmi2, hva2, hto2, hau2, hd12, has2, hd22, ham2, ham12, rfl, hc02, hc12, hc22, rfl, _⟩ := h2
  cases Result.ok_injective (hm1.symm.trans hm2)
  cases Result.ok_injective (hmi1.symm.trans hmi2)
  cases Result.ok_injective (hva1.symm.trans hva2)
  cases Result.ok_injective (hto1.symm.trans hto2)
  have hau := Prod.mk.inj (Result.ok_injective (hau1.symm.trans hau2))
  cases hau.1
  cases Result.ok_injective (hd11.symm.trans hd12)
  cases Result.ok_injective (has1.symm.trans has2)
  cases Result.ok_injective (hd21.symm.trans hd22)
  cases Result.ok_injective (ham1.symm.trans ham2)
  cases Result.ok_injective (ham11.symm.trans ham12)
  cases Result.ok_injective (hc01.symm.trans hc02)
  cases Result.ok_injective (hc11.symm.trans hc12)
  cases Result.ok_injective (hc21.symm.trans hc22)
  exact ⟨rfl, rfl⟩

/-- Owner-adopted (19 Dec 2026) `SignedCopyOwnerAndAccountReadbackRow24` readback for `AS2I`'s
native vault creation (`processor.initialize_native_vault_account` ->
`processor.create_or_allocate_pda_copy_owner_and_account_v1` on `vaultAI = a[9]`,
`payerAI = a[10]`, `sysAI = a[11]`): binds the returned `vaultCopy` directly to `s0 vaultAI.key`. -/
def NativeInitVaultReadback24 (p : PK) (a : Slice AI) (s0 : State) : Prop :=
  ∀ (vaultAI payerAI sysAI : AI) (payerOwner : PK) (seeds : Slice (Slice U8))
    (retOwner : PK) (vaultCopy : Copy),
    Slice.index_usize a 9#usize = .ok vaultAI →
    Slice.index_usize a 10#usize = .ok payerAI →
    Slice.index_usize a 11#usize = .ok sysAI →
    processor.create_or_allocate_pda_copy_owner_and_account_v1 rt () payerAI payerOwner
      vaultAI sysAI 0#usize p seeds = .ok (.Ok (retOwner, vaultCopy), ()) →
    SignedCopyOwnerAndAccountReadbackRow24 s0 payerAI.key vaultAI.key retOwner vaultCopy

/-- Exact CPI-site witness for `AS2C`'s optional checkpoint PDA creation System CPI
(`AspisV2Pool/Funs.lean`, `process_pair_forest_checkpoint_w24` / `create_or_allocate_pda_copy_v1`):
binds `ckInfos` directly to the 3-account slice cloned from `[payer, checkpoint, system]` at
indices `10, 9, 11` of `a`. -/
def CheckpointCpiInfos24 (a : Slice AI) (ckInfos : Slice AI) : Prop :=
  ∃ (ckptAI payerAI sysAI : AI) (c0 c1 c2 : AI × (AI → Unit)),
    Slice.index_usize a 9#usize = .ok ckptAI ∧
    Slice.index_usize a 10#usize = .ok payerAI ∧
    Slice.index_usize a 11#usize = .ok sysAI ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone payerAI = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ckptAI = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone sysAI = .ok c2 ∧
    ckInfos = Array.to_slice (Array.make 3#usize [c0.1, c1.1, c2.1])

/-- Exact CPI-site witness for `AS2D`'s legacy SPL `TransferChecked` `invoke_copy_two_v1` call
(`AspisV2Pool/Funs.lean`, `settle_deposit_transfer_24`): binds `infosSpl` directly to
`Slice.index a {start, start + 5}`, `vault.exact_transfer_account_infos_v1`, and
`account_write.invoke_copy_two_v1 plan.instruction infosSpl 0#usize 2#usize`. -/
def DepositSplCpiCall24 (a : Slice AI) (start : Usize)
    (plan : vault.LegacyDepositTransferPlanV1) (infosSpl : Slice AI) : Prop :=
  ∃ (slice : Slice AI) (v : Array AI 5#usize)
    (back : core.result.Result (Array AI 5#usize) solana_program_error.ProgramError → Unit)
    (srcAfter vaultAfter : Copy),
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := start, «end» := Usize.wrapping_add start 5#usize } = .ok slice ∧
    vault.exact_transfer_account_infos_v1 slice = .ok (.Ok v, back) ∧
    infosSpl = Array.to_slice v ∧
    account_write.invoke_copy_two_v1 plan.instruction infosSpl 0#usize 2#usize =
      .ok (.Ok (srcAfter, vaultAfter))

private theorem result_bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {b : β}
    (h : (do let x ← m; f x) = Result.ok b) : ∃ a, m = Result.ok a ∧ f a = Result.ok b := by
  cases hm : m.match with
  | ok a =>
    have hm' : m = .ok a := Result.match.isOk.mp hm
    exact ⟨a, hm', by rw [hm', Aeneas.Std.bind_ok] at h; exact h⟩
  | vis e k =>
    have hm' : m = .vis e k := Result.match.isVis.mp hm
    rw [hm', Aeneas.Std.bind_vis] at h; simp at h
  | div =>
    have hm' : m = .div := Result.match.isDiv.mp hm
    rw [hm', Aeneas.Std.bind_div] at h; simp at h

/-- Derive `DepositSplCpiCall24` directly from an accepting `settle_deposit_transfer_24`
call on a `.Spl plan` deposit transfer. -/
theorem depositSplCpiCall24_of_settle {p : PK} {a : Slice AI} {start : Usize}
    {plan : vault.LegacyDepositTransferPlanV1}
    (hSettle : settle_deposit_transfer_24 rt p () a start (.Spl plan) = .ok (.Ok (), ())) :
    ∃ infosSpl, DepositSplCpiCall24 a start plan infosSpl := by
  unfold settle_deposit_transfer_24 at hSettle
  dsimp only at hSettle
  rw [lift, bind_ok] at hSettle
  obtain ⟨slice, hIdx, hSettle⟩ := result_bind_ok_inv hSettle
  obtain ⟨⟨r, back⟩, hEx, hSettle⟩ := result_bind_ok_inv hSettle
  cases r with
  | Err e =>
    have hEq := Prod.mk.inj (Result.ok_injective hSettle)
    cases hEq.1
  | Ok v =>
    obtain ⟨s, hs, hSettle⟩ := result_bind_ok_inv hSettle
    have hsEq : s = Array.to_slice v := Result.ok_injective hs.symm
    subst hsEq
    obtain ⟨⟨r1, _⟩, hInvPair, hSettle⟩ := result_bind_ok_inv hSettle
    unfold processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1 at hInvPair
    obtain ⟨r1', hInv, hPairEq⟩ := result_bind_ok_inv hInvPair
    cases (Prod.mk.inj (Result.ok_injective hPairEq)).1
    cases r1 with
    | Err e =>
      obtain ⟨cf, hBr, hSettle⟩ := result_bind_ok_inv hSettle
      unfold core.result.Result.Insts.CoreOpsTry.branch at hBr
      cases Result.ok_injective hBr
      obtain ⟨r2, hr2, hSettle⟩ := result_bind_ok_inv hSettle
      unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at hr2
      obtain ⟨_, _, hr2⟩ := result_bind_ok_inv hr2
      cases Result.ok_injective hr2
      cases (Prod.mk.inj (Result.ok_injective hSettle)).1
    | Ok val =>
      exact ⟨Array.to_slice v, slice, v, back, val.1, val.2, hIdx, hEx, rfl, hInv⟩

/-- Exact CPI-site witness for `ASQ2`'s 7-account read-only verifier CPI
(`TerminalVerifierCpiReturn24`), exposing the concrete 8-element `verInfos` slice passed to
`account_write.invoke_for_return_data_v1` (with all seven `AccountMeta.new_readonly _ false`). -/
def TerminalVerifierCpiInfos24 (a : Slice AI) (reqBytes : Bytes)
    (layout : SpendLayout24) (retBytes : Bytes) (verInfos : Slice AI) : Prop :=
  ∃ (ai ai1 ai2 ai6 ai7 ai8 ai9 ai10 : AI)
    (am am1 am2 am3 am4 am5 am6 : solana_instruction.account_meta.AccountMeta)
    (v : alloc.vec.Vec U8)
    (c0 c1 c2 c3 c4 c5 c6 c7 : AI × (AI → Unit))
    (ret_prog : PK) (ret_vec : alloc.vec.Vec U8),
    Slice.index_usize a 0#usize = .ok ai ∧
    Slice.index_usize a 1#usize = .ok ai1 ∧
    Slice.index_usize a 2#usize = .ok ai2 ∧
    Slice.index_usize a layout.registry_start = .ok ai6 ∧
    Slice.index_usize a (Usize.wrapping_add layout.registry_start 1#usize) = .ok ai7 ∧
    Slice.index_usize a layout.verifier_index = .ok ai8 ∧
    Slice.index_usize a layout.proof_index = .ok ai9 ∧
    Slice.index_usize a layout.vcheck_index = .ok ai10 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai9.key false = .ok am ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai.key false = .ok am1 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai1.key false = .ok am2 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai2.key false = .ok am3 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai6.key false = .ok am4 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai7.key false = .ok am5 ∧
    solana_instruction.account_meta.AccountMeta.new_readonly ai10.key false = .ok am6 ∧
    alloc.slice.Slice.to_vec core.clone.CloneU8 reqBytes = .ok v ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai9 = .ok c0 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai = .ok c1 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai1 = .ok c2 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai2 = .ok c3 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai6 = .ok c4 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai7 = .ok c5 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai10 = .ok c6 ∧
    solana_account_info.AccountInfo.Insts.CoreCloneClone.clone ai8 = .ok c7 ∧
    verInfos = Array.to_slice (Array.make 8#usize [c0.1, c1.1, c2.1, c3.1, c4.1, c5.1, c6.1, c7.1]) ∧
    account_write.invoke_for_return_data_v1
      { program_id := ai8.key,
        accounts := alloc.slice.Slice.into_vec
          (Array.to_slice (Array.make 7#usize [am, am1, am2, am3, am4, am5, am6])),
        data := v }
      verInfos = .ok (.Ok (some (ret_prog, ret_vec))) ∧
    alloc.vec.Vec.deref ret_vec = retBytes

/-- `TerminalVerifierCpiReturn24` is equivalent to the existence of the bound `verInfos` slice. -/
theorem terminalVerifierCpiReturn24_iff_exists_infos {a : Slice AI} {reqBytes : Bytes}
    {layout : SpendLayout24} {retBytes : Bytes} :
    TerminalVerifierCpiReturn24 a reqBytes layout retBytes ↔
      ∃ verInfos, TerminalVerifierCpiInfos24 a reqBytes layout retBytes verInfos := by
  constructor
  · rintro ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hinv, hderef⟩
    exact ⟨_, ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, hinv, hderef⟩
  · rintro ⟨_, ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, hinv, hderef⟩
    exact ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, am, am1, am2, am3, am4, am5, am6, v,
      c0, c1, c2, c3, c4, c5, c6, c7, rp, rv,
      h0, h1, h2, h6, h7, h8, h9, h10, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hv,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hinv, hderef⟩

/-- Uniqueness of `verInfos` for fixed `(a, reqBytes, layout)`. -/
theorem terminalVerifierCpiInfos24_unique {a : Slice AI} {reqBytes : Bytes}
    {layout : SpendLayout24} {ret1 ret2 : Bytes} {v1 v2 : Slice AI}
    (h1 : TerminalVerifierCpiInfos24 a reqBytes layout ret1 v1)
    (h2 : TerminalVerifierCpiInfos24 a reqBytes layout ret2 v2) : v1 = v2 := by
  obtain ⟨ai, ai1, ai2, ai6, ai7, ai8, ai9, ai10, _, _, _, _, _, _, _, _,
    c0, c1, c2, c3, c4, c5, c6, c7, _, _,
    h0, h1a, h2a, h6, h7, h8, h9, h10, _, _, _, _, _, _, _, _,
    hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, rfl, _, _⟩ := h1
  obtain ⟨ai', ai1', ai2', ai6', ai7', ai8', ai9', ai10', _, _, _, _, _, _, _, _,
    c0', c1', c2', c3', c4', c5', c6', c7', _, _,
    h0', h1a', h2a', h6', h7', h8', h9', h10', _, _, _, _, _, _, _, _,
    hc0', hc1', hc2', hc3', hc4', hc5', hc6', hc7', rfl, _, _⟩ := h2
  cases Result.ok_injective (h0.symm.trans h0')
  cases Result.ok_injective (h1a.symm.trans h1a')
  cases Result.ok_injective (h2a.symm.trans h2a')
  cases Result.ok_injective (h6.symm.trans h6')
  cases Result.ok_injective (h7.symm.trans h7')
  cases Result.ok_injective (h8.symm.trans h8')
  cases Result.ok_injective (h9.symm.trans h9')
  cases Result.ok_injective (h10.symm.trans h10')
  cases Result.ok_injective (hc0.symm.trans hc0')
  cases Result.ok_injective (hc1.symm.trans hc1')
  cases Result.ok_injective (hc2.symm.trans hc2')
  cases Result.ok_injective (hc3.symm.trans hc3')
  cases Result.ok_injective (hc4.symm.trans hc4')
  cases Result.ok_injective (hc5.symm.trans hc5')
  cases Result.ok_injective (hc6.symm.trans hc6')
  cases Result.ok_injective (hc7.symm.trans hc7')
  rfl

private theorem rl_usize_size_ge_32 : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def, UScalarTy.Usize_numBits_eq]
  cases System.Platform.numBits_eq with
  | inl h32 => rw [h32]
  | inr h64 => rw [h64]; decide

private theorem rl_usize_wadd_exact {a b : Usize} (h : a.val + b.val < 2 ^ 32) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  rw [Usize.wrapping_add_val_eq]
  have hB := rl_usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem rl_usize_wmul_exact {a b : Usize} (h : a.val * b.val < 2 ^ 32) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  rw [Usize.wrapping_mul_val_eq]
  have hB := rl_usize_size_ge_32
  exact Nat.mod_eq_of_lt (by omega)

private theorem rl_fromUsizeU16_val (x : U16) :
    (core.convert.num.FromUsizeU16.from x).val = x.val := by
  unfold core.convert.num.FromUsizeU16.from
  change (BitVec.setWidth UScalarTy.Usize.numBits x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hS := rl_usize_size_ge_32
  rw [UScalar.size_def] at hS
  have hx : x.bv.toNat < 2 ^ 16 := by
    have h := x.hBounds
    rw [UScalarTy.U16_numBits_eq] at h
    exact h
  exact Nat.mod_eq_of_lt (by omega)

private theorem root_page_capacity_val :
    ∀ cap, aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_CAPACITY = .ok cap → cap.val = 128 := by
  intro cap h
  unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_CAPACITY at h
  unfold aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_CAPACITY_LOG2 at h
  have h7 : (7#u8).val < UScalarTy.Usize.numBits := by
    have hv : (7#u8).val = 7 := rfl
    rw [hv, UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq with
    | inl h32 => rw [h32]; decide
    | inr h64 => rw [h64]; decide
  have hShl : (1#usize <<< 7#u8) = Result.ok 128#usize := by
    change UScalar.shiftLeft 1#usize 7#u8 = Result.ok 128#usize
    unfold UScalar.shiftLeft
    rw [ite_eq_left h7]
    apply congrArg Result.ok
    apply UScalar.eq_of_val_eq
    change ((1#usize).bv <<< (7#u8).val).toNat = (128#usize).val
    have h128 : (128#usize).val = 128 := rfl
    have h1 : (1#usize).bv.toNat = 1 := rfl
    have h7v : (7#u8).val = 7 := rfl
    rw [h128, h7v, BitVec.toNat_shiftLeft, h1]
    have hS := rl_usize_size_ge_32
    rw [UScalar.size_def] at hS
    exact Nat.mod_eq_of_lt (by omega)
  cases Result.ok_injective (hShl.symm.trans h)
  rfl

/-- Every `.AppendOne root_start _ _` produced by `deposit_page_write_24` has
`64 ≤ root_start.val` and `82 < (Usize.wrapping_add root_start 40#usize).val` (in fact `≥ 104`). -/
theorem deposit_page_write_24_appendOne_bounds
    {mode page laneKey oldRoot nextRoot nextSeq j w err}
    (h : deposit_page_write_24 mode page laneKey oldRoot nextRoot nextSeq = .ok (.Ok (j, w, err))) :
    ∀ rs rb nf, w = .AppendOne rs rb nf →
      64 ≤ rs.val ∧ 82 < (Usize.wrapping_add rs 40#usize).val := by
  intro rs rb nf hW
  unfold deposit_page_write_24 at h
  obtain ⟨_, _, h⟩ := result_bind_ok_inv h
  cases mode with
  | FreshGenesis _ _ =>
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    rw [hW] at hEq; cases hEq
  | FreshRollover _ _ _ =>
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    rw [hW] at hEq; cases hEq
  | SamePage header =>
    obtain ⟨i, hi, h⟩ := result_bind_ok_inv h
    obtain ⟨cap, hCap, h⟩ := result_bind_ok_inv h
    by_cases hGe : i ≥ cap
    · rw [ite_eq_left hGe] at h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      cases Result.ok_injective h
    · rw [ite_eq_right hGe] at h
      obtain ⟨i2, hi2, h⟩ := result_bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := result_bind_ok_inv h
      obtain ⟨rstart, hrstart, h⟩ := result_bind_ok_inv h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
      rw [hW] at hEq
      cases hEq
      have hCap128 : cap.val = 128 := root_page_capacity_val cap hCap
      have hiVal : i.val = header.filled.val := by
        have := Result.ok_injective hi
        rw [← this]; exact rl_fromUsizeU16_val header.filled
      have hi2Val : i2.val = header.filled.val := by
        have := Result.ok_injective hi2
        rw [← this]; exact rl_fromUsizeU16_val header.filled
      have hLt : header.filled.val < 128 := by
        have : ¬ (i.val ≥ cap.val) := hGe
        omega
      have hi3Eq : i3 = Usize.wrapping_mul i2 aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES :=
        (Result.ok_injective hi3).symm
      have hrEq : rs = Usize.wrapping_add pair_forest_w24.PAGE_ROOTS_OFFSET i3 :=
        (Result.ok_injective hrstart).symm
      have hDig : aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES.val = 40 := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES; rfl
      have hOff : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hi3Val : i3.val = header.filled.val * 40 := by
        rw [hi3Eq, rl_usize_wmul_exact (by rw [hi2Val, hDig]; omega), hi2Val, hDig]
      have hrsVal : rs.val = 64 + header.filled.val * 40 := by
        rw [hrEq, rl_usize_wadd_exact (by rw [hOff, hi3Val]; omega), hOff, hi3Val]
      have h40 : (40#usize).val = 40 := rfl
      refine ⟨by omega, ?_⟩
      rw [rl_usize_wadd_exact (by rw [hrsVal, h40]; omega), hrsVal, h40]
      omega

theorem deposit_page_write_24_appendOne_hi_gt82
    {mode page laneKey oldRoot nextRoot nextSeq j w err}
    (h : deposit_page_write_24 mode page laneKey oldRoot nextRoot nextSeq = .ok (.Ok (j, w, err))) :
    ∀ rs rb nf, w = .AppendOne rs rb nf → 82 < (Usize.wrapping_add rs 40#usize).val :=
  fun rs rb nf hW => (deposit_page_write_24_appendOne_bounds h rs rb nf hW).2

/-- Every `.AppendOne root_start _ _` produced by `terminal_page_write_24` has
`64 ≤ root_start.val` and `82 < (Usize.wrapping_add root_start 40#usize).val` (in fact `≥ 104`). -/
theorem terminal_page_write_24_appendOne_bounds
    {mode laneKey oldRoot nextRoot nextIdx j w err}
    (h : terminal_page_write_24 mode laneKey oldRoot nextRoot nextIdx = .ok (.Ok (j, w, err))) :
    ∀ rs rb nf, w = .AppendOne rs rb nf →
      64 ≤ rs.val ∧ 82 < (Usize.wrapping_add rs 40#usize).val := by
  intro rs rb nf hW
  unfold terminal_page_write_24 at h
  obtain ⟨_, _, h⟩ := result_bind_ok_inv h
  cases mode with
  | Genesis =>
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    rw [hW] at hEq; cases hEq
  | Rollover _ _ =>
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    obtain ⟨_, _, h⟩ := result_bind_ok_inv h
    have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
    rw [hW] at hEq; cases hEq
  | SamePage header =>
    obtain ⟨i, hi, h⟩ := result_bind_ok_inv h
    obtain ⟨cap, hCap, h⟩ := result_bind_ok_inv h
    by_cases hGe : i ≥ cap
    · rw [ite_eq_left hGe] at h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      cases Result.ok_injective h
    · rw [ite_eq_right hGe] at h
      obtain ⟨i2, hi2, h⟩ := result_bind_ok_inv h
      obtain ⟨i3, hi3, h⟩ := result_bind_ok_inv h
      obtain ⟨rstart, hrstart, h⟩ := result_bind_ok_inv h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      obtain ⟨_, _, h⟩ := result_bind_ok_inv h
      have hEq := (Prod.mk.inj (Prod.mk.inj (core.result.Result.Ok.inj (Result.ok_injective h))).2).1
      rw [hW] at hEq
      cases hEq
      have hCap128 : cap.val = 128 := root_page_capacity_val cap hCap
      have hiVal : i.val = header.filled.val := by
        have := Result.ok_injective hi
        rw [← this]; exact rl_fromUsizeU16_val header.filled
      have hi2Val : i2.val = header.filled.val := by
        have := Result.ok_injective hi2
        rw [← this]; exact rl_fromUsizeU16_val header.filled
      have hLt : header.filled.val < 128 := by
        have : ¬ (i.val ≥ cap.val) := hGe
        omega
      have hi3Eq : i3 = Usize.wrapping_mul i2 aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES :=
        (Result.ok_injective hi3).symm
      have hrEq : rs = Usize.wrapping_add pair_forest_w24.PAGE_ROOTS_OFFSET i3 :=
        (Result.ok_injective hrstart).symm
      have hDig : aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES.val = 40 := by
        unfold aspis_statement.poseidon24.POSEIDON24_DIGEST_BYTES; rfl
      have hOff : pair_forest_w24.PAGE_ROOTS_OFFSET.val = 64 := by
        unfold pair_forest_w24.PAGE_ROOTS_OFFSET aspis_statement.pool_v1.f5w24_types.ROOT_PAGE_24_HEADER_BYTES; rfl
      have hi3Val : i3.val = header.filled.val * 40 := by
        rw [hi3Eq, rl_usize_wmul_exact (by rw [hi2Val, hDig]; omega), hi2Val, hDig]
      have hrsVal : rs.val = 64 + header.filled.val * 40 := by
        rw [hrEq, rl_usize_wadd_exact (by rw [hOff, hi3Val]; omega), hOff, hi3Val]
      have h40 : (40#usize).val = 40 := rfl
      refine ⟨by omega, ?_⟩
      rw [rl_usize_wadd_exact (by rw [hrsVal, h40]; omega), hrsVal, h40]
      omega

theorem terminal_page_write_24_appendOne_hi_gt82
    {mode laneKey oldRoot nextRoot nextIdx j w err}
    (h : terminal_page_write_24 mode laneKey oldRoot nextRoot nextIdx = .ok (.Ok (j, w, err))) :
    ∀ rs rb nf, w = .AppendOne rs rb nf → 82 < (Usize.wrapping_add rs 40#usize).val :=
  fun rs rb nf hW => (terminal_page_write_24_appendOne_bounds h rs rb nf hW).2

/-- Adopted native SOL `AS2I` physical link: identical to `initLink` plus the 23 Dec adopted
`NonPoolNoPoolOwnedForgeRow24` on the pre-write System CPI phase `pre → s0`. -/
def NativeInitLink24 (p : PK) (v : Vault)
    (pre s9 : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ created image lanes, Genesis p a ix rent image lanes →
    write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) →
    ∀ m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8,
      Slice.index_usize a 0#usize = .ok m ∧
      Slice.index_usize a 1#usize = .ok l1 ∧ Slice.index_usize lanes 0#usize = .ok b1 ∧
      Slice.index_usize a 2#usize = .ok l2 ∧ Slice.index_usize lanes 1#usize = .ok b2 ∧
      Slice.index_usize a 3#usize = .ok l3 ∧ Slice.index_usize lanes 2#usize = .ok b3 ∧
      Slice.index_usize a 4#usize = .ok l4 ∧ Slice.index_usize lanes 3#usize = .ok b4 ∧
      Slice.index_usize a 5#usize = .ok l5 ∧ Slice.index_usize lanes 4#usize = .ok b5 ∧
      Slice.index_usize a 6#usize = .ok l6 ∧ Slice.index_usize lanes 5#usize = .ok b6 ∧
      Slice.index_usize a 7#usize = .ok l7 ∧ Slice.index_usize lanes 6#usize = .ok b7 ∧
      Slice.index_usize a 8#usize = .ok l8 ∧ Slice.index_usize lanes 7#usize = .ok b8 →
    ∃ funding s0 s1 s2 s3 s4 s5 s6 s7 s8,
      e = .init funding ∧ AtomPoolOwnerWriteRow24 p pre s0 ∧
      NonPoolNoPoolOwnedForgeRow24 p pre s0 ∧
      NativeInitVaultReadback24 p a s0 ∧
      cash v s0 = cash v pre + funding ∧
      (s0 m.key).copied_owner = p ∧
      v.key ≠ m.key ∧ WriteAccountDataEffect24 s0 s1 m 0#usize 384#usize (Array.to_slice image) ∧
      v.key ≠ l1.key ∧ WriteAccountDataEffect24 s1 s2 l1 0#usize 928#usize (Array.to_slice b1) ∧
      v.key ≠ l2.key ∧ WriteAccountDataEffect24 s2 s3 l2 0#usize 928#usize (Array.to_slice b2) ∧
      v.key ≠ l3.key ∧ WriteAccountDataEffect24 s3 s4 l3 0#usize 928#usize (Array.to_slice b3) ∧
      v.key ≠ l4.key ∧ WriteAccountDataEffect24 s4 s5 l4 0#usize 928#usize (Array.to_slice b4) ∧
      v.key ≠ l5.key ∧ WriteAccountDataEffect24 s5 s6 l5 0#usize 928#usize (Array.to_slice b5) ∧
      v.key ≠ l6.key ∧ WriteAccountDataEffect24 s6 s7 l6 0#usize 928#usize (Array.to_slice b6) ∧
      v.key ≠ l7.key ∧ WriteAccountDataEffect24 s7 s8 l7 0#usize 928#usize (Array.to_slice b7) ∧
      v.key ≠ l8.key ∧ WriteAccountDataEffect24 s8 s9 l8 0#usize 928#usize (Array.to_slice b8)

/-- Adopted native SOL `AS2D` physical link: identical to `depositLink` plus the 23 Dec adopted
`NonPoolNoPoolOwnedForgeRow24` on the pre-write System CPI phases `pre → prep` and `prep → settled`. -/
def NativeDepositLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ inputs laneAcc curPage native mode start expected plan page len updated adjusted,
    load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
    Slice.index_usize a 1#usize = .ok laneAcc ∧
    Slice.index_usize a 2#usize = .ok curPage ∧
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧
    select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =
      .ok (.Ok (mode, start, expected)) ∧
    plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧
    prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =
      .ok (.Ok (page, len, updated), ()) ∧
    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧
    settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧
    write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) →
    e = .deposit (credits inputs.amount adjusted) ∧
    ∃ prep settled,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      AtomPoolOwnerWriteRow24 p prep settled ∧
      NonPoolNoPoolOwnedForgeRow24 p prep settled ∧
      DepositLink p v pre settled a start adjusted ∧
      DepositWritesAt v a inputs mode page settled post

/-- Adopted native SOL `AS2C` physical link: identical to `checkpointLink` plus the 23 Dec adopted
`NonPoolNoPoolOwnedForgeRow24` on the pre-write System CPI phase `pre → prep`. -/
def NativeCheckpointLink24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ v.key ≠ c.key ∧ v.key ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)

/-- Adopted native SOL `ASQ2` physical link: identical to `terminalW24Link` plus the 23 Dec adopted
`NonPoolNoPoolOwnedForgeRow24` on the pre-write System/verifier CPI phase `pre → prep`. -/
def NativeTerminalW24Link24 (p : PK) (v : Vault)
    (pre post : State) (a : Slice AI) (ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee layout
    masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx,
    TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok reqBytes ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      ix { start := n } = .ok hintsSlice ∧
    Slice.index_usize hintsSlice 0#usize = .ok b0 ∧
    Slice.index_usize hintsSlice 1#usize = .ok b1 ∧
    Slice.index_usize hintsSlice 2#usize = .ok b2 ∧
    Slice.index_usize hintsSlice 3#usize = .ok b3 ∧
    PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
    is_withdrawal_24 req.payment = .ok withdrawal ∧
    PaymentPublic24.fee_amount req.payment = .ok feeAmt ∧
    validate_terminal_fee_and_hints_w24 withdrawal feeAmt b2 b3 = .ok (.Ok hasFee) ∧
    vault.is_native_sol_identity_v1 master.identity = .ok native ∧
    plan_spend_layout_w24 p a lane withdrawal hasFee native b0 b1 = .ok (.Ok layout) ∧
    Slice.index_usize a 0#usize = .ok masterAI ∧
    Slice.index_usize a layout.marker_index = .ok marker ∧
    Slice.index_usize a layout.payer_index = .ok payer ∧
    Slice.index_usize a layout.system_index = .ok sysAI ∧
    plan_custody_transfers_w24 p a masterAI master req layout.token_start
      { vault_authority := b2, vault_token_account := b3 } native _rent = .ok (.Ok (wd, fee)) ∧
    PaymentPublic24.nullifier req.payment = .ok nf ∧
    aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
    prepare_marker_account_24 rt () p masterAI master.identity.asset_mint master.bump
      nfBytes payer marker sysAI _rent = .ok (.Ok len, ()) ∧
    TerminalVerifierCpiReturn24 a reqBytes layout ret ∧
    verify_return_data_w24 req masterAI.key lane ret = .ok (.Ok (laneBytes, root, idx)) ∧
    settle_custody_w24 a masterAI layout.token_start withdrawal wd fee = .ok (.Ok ()) ∧
    write_terminal_state_w24 a lane.tree.root laneBytes root idx layout.page nfBytes
      layout.marker_index len = .ok (.Ok ()) →
    e = .spend ⟨reqBytes, masterAI.key, nfBytes, ret, wd, fee⟩ ∧
    Asq2VerifierCpiRow24 a layout reqBytes ret ∧
    ∃ prep mid settled,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      prep v.key = pre v.key ∧
      Leg p masterAI v prep mid wd ∧
      Leg p masterAI v mid settled fee ∧
      TerminalWritesAt p v a layout lane.tree.root root idx laneBytes nfBytes settled post

/-- Owner-adopted legacy SPL `AS2I` physical link: augments `initLink`'s pre-write CPI phase
`pre → mid0 → s0` with `SPL-R2` (`SplR2_TokenCpiOwnerWrite24` for System PDA creation),
`NonPoolNoPoolOwnedForgeRow24` (23 Dec), and either no Token CPI (`s0 = mid0` when already
`InitializedEmpty`) or `InitSplVaultCpiCall24` binding `(ix0, infos0, 0#usize)` directly to
`AS2I`'s `invoke_copy_v1` call governed by `SPL-R1` (`SplR1_InvokeCopyOneReadback24`),
`SPL-R3` (`SplR3_TokenProgramPoolCpi24`), and `NonPoolSplMintDecimalsRow24` (23 Dec),
while all 9 post-CPI account writes come directly from `initLink` (`WriteAccountDataEffect24`). -/
def SplInitLink24 (p token sys : PK) (sv : SplVaultSpec24) (initial : Copy)
    (pre s9 : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ created image lanes, Genesis p a ix rent image lanes →
    write_initialize_accounts_24 a created image lanes = .ok (.Ok ()) →
    ∀ m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8,
      Slice.index_usize a 0#usize = .ok m ∧
      Slice.index_usize a 1#usize = .ok l1 ∧ Slice.index_usize lanes 0#usize = .ok b1 ∧
      Slice.index_usize a 2#usize = .ok l2 ∧ Slice.index_usize lanes 1#usize = .ok b2 ∧
      Slice.index_usize a 3#usize = .ok l3 ∧ Slice.index_usize lanes 2#usize = .ok b3 ∧
      Slice.index_usize a 4#usize = .ok l4 ∧ Slice.index_usize lanes 3#usize = .ok b4 ∧
      Slice.index_usize a 5#usize = .ok l5 ∧ Slice.index_usize lanes 4#usize = .ok b5 ∧
      Slice.index_usize a 6#usize = .ok l6 ∧ Slice.index_usize lanes 5#usize = .ok b6 ∧
      Slice.index_usize a 7#usize = .ok l7 ∧ Slice.index_usize lanes 6#usize = .ok b7 ∧
      Slice.index_usize a 8#usize = .ok l8 ∧ Slice.index_usize lanes 7#usize = .ok b8 →
    ∃ funding s0 s1 s2 s3 s4 s5 s6 s7 s8 mid0,
      e = .init funding ∧ AtomPoolOwnerWriteRow24 p pre s0 ∧
      NonPoolNoPoolOwnedForgeRow24 p pre s0 ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre mid0 ∧
      (((∀ init native mint pl,
          decode_pair_forest_initialize_w24_instruction ix = .ok (.Ok init) →
          is_native_init_24 init = .ok native →
          (∃ ai, Slice.index_usize a 9#usize = .ok ai ∧ mint = ai.key) →
          plan_initialize_accounts_24 p a mint native 10#usize rent = .ok (.Ok pl) →
          pl.vault_prep = .InitializedEmpty) ∧ s0 = mid0) ∨
        ∃ ix0 infos0,
          (∀ init native mint pl,
            decode_pair_forest_initialize_w24_instruction ix = .ok (.Ok init) →
            is_native_init_24 init = .ok native →
            (∃ ai, Slice.index_usize a 9#usize = .ok ai ∧ mint = ai.key) →
            plan_initialize_accounts_24 p a mint native 10#usize rent = .ok (.Ok pl) →
            pl.vault_prep = .CreateAndInitialize) ∧
          InitSplVaultCpiCall24 p token a ix0 infos0 ∧
          SplR1_InvokeCopyOneReadback24 ix0 infos0 0#usize s0 ∧
          SplR3_TokenProgramPoolCpi24 p token sys sv initial false infos0 mid0 s0 ∧
          UnseededWritableFrameRow24 infos0 mid0 s0 ∧
          NonPoolSplMintDecimalsRow24 token sv mid0 s0) ∧
      cash ⟨sv.vaultKey, false⟩ s0 = cash ⟨sv.vaultKey, false⟩ pre + funding ∧
      (s0 m.key).copied_owner = p ∧
      sv.vaultKey ≠ m.key ∧ WriteAccountDataEffect24 s0 s1 m 0#usize 384#usize (Array.to_slice image) ∧
      sv.vaultKey ≠ l1.key ∧ WriteAccountDataEffect24 s1 s2 l1 0#usize 928#usize (Array.to_slice b1) ∧
      sv.vaultKey ≠ l2.key ∧ WriteAccountDataEffect24 s2 s3 l2 0#usize 928#usize (Array.to_slice b2) ∧
      sv.vaultKey ≠ l3.key ∧ WriteAccountDataEffect24 s3 s4 l3 0#usize 928#usize (Array.to_slice b3) ∧
      sv.vaultKey ≠ l4.key ∧ WriteAccountDataEffect24 s4 s5 l4 0#usize 928#usize (Array.to_slice b4) ∧
      sv.vaultKey ≠ l5.key ∧ WriteAccountDataEffect24 s5 s6 l5 0#usize 928#usize (Array.to_slice b5) ∧
      sv.vaultKey ≠ l6.key ∧ WriteAccountDataEffect24 s6 s7 l6 0#usize 928#usize (Array.to_slice b6) ∧
      sv.vaultKey ≠ l7.key ∧ WriteAccountDataEffect24 s7 s8 l7 0#usize 928#usize (Array.to_slice b7) ∧
      sv.vaultKey ≠ l8.key ∧ WriteAccountDataEffect24 s8 s9 l8 0#usize 928#usize (Array.to_slice b8)

/-- Owner-adopted legacy SPL `AS2D` physical link:
- `pre → prep` (`prepare_deposit_writable_page_24`): `prep = pre` on `.SamePage _` (no CPI),
  and governed by `AtomPoolOwnerWriteRow24` + `NonPoolNoPoolOwnedForgeRow24` + `SPL-R2` on
  `.FreshGenesis` / `.FreshRollover`;
- `prep → settled` (`settle_deposit_transfer_24`): binds `infosSpl` directly via
  `DepositSplCpiCall24` to `invoke_copy_two_v1 plan.instruction infosSpl 0#usize 2#usize`,
  governed by `AtomPoolOwnerWriteRow24` + `NonPoolNoPoolOwnedForgeRow24` + `SPL-R3` + `SPL-R5` +
  `NonPoolSplMintDecimalsRow24` + 21 Dec `UnsignedCopyTwoCallReadbackProposed24` (`DepositLink`);
- `settled → post`: governed by `DepositWritesAt` (lane + root-page writes). -/
def SplDepositLink24 (p token sys incinerator : PK) (sv : SplVaultSpec24) (initial : Copy)
    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ inputs laneAcc curPage native mode start expected plan page len updated adjusted,
    load_deposit_inputs_24 p a ix = .ok (.Ok inputs) ∧
    Slice.index_usize a 1#usize = .ok laneAcc ∧
    Slice.index_usize a 2#usize = .ok curPage ∧
    vault.is_native_sol_identity_v1 inputs.master.identity = .ok native ∧
    select_deposit_page_mode_24 p a laneAcc curPage inputs.lane inputs.next_seq native =
      .ok (.Ok (mode, start, expected)) ∧
    plan_deposit_transfer_24 p a inputs start expected native rent = .ok (.Ok plan) ∧
    prepare_deposit_writable_page_24 rt p a laneAcc curPage mode native start rent () =
      .ok (.Ok (page, len, updated), ()) ∧
    adjust_deposit_transfer_plan_24 plan updated = .ok (.Ok adjusted) ∧
    settle_deposit_transfer_24 rt p () a start adjusted = .ok (.Ok (), ()) ∧
    write_deposit_accounts_24 a page len mode inputs = .ok (.Ok ()) →
    e = .deposit (credits inputs.amount adjusted) ∧
    ∃ prep settled,
      (match mode with
       | .SamePage _ => prep = pre
       | _ => AtomPoolOwnerWriteRow24 p pre prep ∧
              NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
              SplR2_TokenCpiOwnerWrite24 p token sys pre prep) ∧
      (match adjusted with
       | .Native _ => False
       | .Spl splPlan =>
           ∃ infosSpl,
             DepositSplCpiCall24 a start splPlan infosSpl ∧
             AtomPoolOwnerWriteRow24 p prep settled ∧
             NonPoolNoPoolOwnedForgeRow24 p prep settled ∧
             SplR5_RootPdaNonSigner24 p token sys incinerator sv infosSpl ∧
             SplR3_TokenProgramPoolCpi24 p token sys sv initial false infosSpl prep settled ∧
             NonPoolSplMintDecimalsRow24 token sv prep settled) ∧
      DepositLink p ⟨sv.vaultKey, false⟩ pre settled a start adjusted ∧
      DepositWritesAt ⟨sv.vaultKey, false⟩ a inputs mode page settled post

/-- Owner-adopted legacy SPL `AS2C` physical link: governs `pre → prep` (optional checkpoint PDA
System CPI) by `AtomPoolOwnerWriteRow24`, `NonPoolNoPoolOwnedForgeRow24`, `SPL-R2`, and
`UnseededWritableFrameRow24` (deriving `prep sv.vaultKey = pre sv.vaultKey` instead of asserting
it as a bare conjunct), and `prep → mid → post` by `WriteAccountDataEffect24`. -/
def SplCheckpointLink24 (p token sys : PK) (sv : SplVaultSpec24)
    (pre post : State) (a : Slice AI) (_ix : Bytes) (_rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ m c len bytes masterImage ref back s master lanes,
    ∀ (ck : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24),
    Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize a 9#usize = .ok c ∧
    AspisV2Pool.solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok ref, back) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref ref = .ok s ∧
    aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1 s =
      .ok (.Ok master) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := 1#usize, «end» := 9#usize } = .ok lanes ∧
    read_checkpoint_lanes_w24 p m.key master lanes = .ok (.Ok (ck.global_root, ck.lane_sequences)) ∧
    solana_pubkey.Pubkey.to_bytes m.key = .ok ck.master ∧
    ck.deployment_domain = master.identity.deployment_domain ∧
    ck.sequence = master.next_checkpoint_sequence ∧
    (∃ addr, pair_forest.pool_v1_pair_forest_checkpoint_address p m.key
      master.next_checkpoint_sequence = .ok (addr, ck.bump)) ∧
    encode_checkpoint_24 ck = .ok bytes ∧
    (∃ nextSeq, U64.checked_add master.next_checkpoint_sequence 1#u64 = some nextSeq ∧
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        { master with
          has_checkpoint := true,
          next_checkpoint_sequence := nextSeq,
          last_checkpoint_lane_sequences := ck.lane_sequences } = .ok (.Ok masterImage)) ∧
    write_checkpoint_accounts_24 c m len bytes masterImage = .ok (.Ok ()) →
    e = .checkpoint ∧ sv.vaultKey ≠ c.key ∧ sv.vaultKey ≠ m.key ∧
    ∃ prep mid,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep ∧
      (prep = pre ∨
        ∃ ckInfos, CheckpointCpiInfos24 a ckInfos ∧
          UnseededWritableFrameRow24 ckInfos pre prep ∧
          (∀ ai ∈ ckInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)) ∧
      WriteAccountDataEffect24 prep mid c 0#usize 200#usize (Array.to_slice bytes) ∧
      WriteAccountDataEffect24 mid post m 0#usize 384#usize (Array.to_slice masterImage)

/-- Owner-adopted legacy SPL `ASQ2` settlement leg: pairs `V2.Funds10.Leg` (which already
carries guarded `SPL-R1` `SignedReadback` for `.Spl` legs) with `SPL-R3`
(`SplR3_TokenProgramPoolCpi24`), `NonPoolNoPoolOwnedForgeRow24`, and `NonPoolSplMintDecimalsRow24`
on every `.Spl` settlement leg. -/
def SplLeg24 (p token sys : PK) (sv : SplVaultSpec24) (initial : Copy) (a : Slice AI) (m : AI)
    (s t : State) (x : Option CustodyPlan24) : Prop :=
  Leg p m ⟨sv.vaultKey, false⟩ s t x ∧
  match x with
  | none => True
  | some (.Native _) => False
  | some (.Spl _) =>
      SplR3_TokenProgramPoolCpi24 p token sys sv initial true a s t ∧
      NonPoolNoPoolOwnedForgeRow24 p s t ∧
      NonPoolSplMintDecimalsRow24 token sv s t

/-- Owner-adopted legacy SPL `ASQ2` physical link:
- `pre → prep0` (`prepare_marker_account_24` System CPI on `[payer, marker, masterAI, sysAI]`):
  governed by `SPL-R2` and `UnseededWritableFrameRow24` (with `sv.vaultKey` non-writable);
- `prep0 → prep` (`invoke_for_return_data_v1` verifier CPI): binds `verInfos` directly via
  `TerminalVerifierCpiInfos24 a reqBytes layout ret verInfos` and governs it by
  `UnseededWritableFrameRow24 verInfos prep0 prep` (with `sv.vaultKey` and `sv.authorityKey`
  non-writable) and `NonPoolSplMintDecimalsRow24`; `pre → prep` carries `AtomPoolOwnerWriteRow24`
  and `NonPoolNoPoolOwnedForgeRow24`;
- `prep → mid` and `mid → settled`: governed by `SplLeg24` (`SPL-R1` + `SPL-R3` + 23 Dec rows);
- `settled → post`: governed by `TerminalWritesAt` (lane, root-page, and marker writes). -/
def SplTerminalW24Link24 (p token sys : PK) (sv : SplVaultSpec24) (initial : Copy)
    (pre post : State) (a : Slice AI) (ix : Bytes) (rent : solana_rent.Rent) (e : Event) : Prop :=
  ∀ n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee layout
    masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx,
    TERMINAL_REQUEST_24_BYTES = .ok n ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok reqBytes ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      ix { start := n } = .ok hintsSlice ∧
    Slice.index_usize hintsSlice 0#usize = .ok b0 ∧
    Slice.index_usize hintsSlice 1#usize = .ok b1 ∧
    Slice.index_usize hintsSlice 2#usize = .ok b2 ∧
    Slice.index_usize hintsSlice 3#usize = .ok b3 ∧
    PairForestTerminalRequest24.decode reqBytes = .ok (.Ok req) ∧
    decode_and_validate_inputs_w24 p a req = .ok (.Ok (master, lane)) ∧
    is_withdrawal_24 req.payment = .ok withdrawal ∧
    PaymentPublic24.fee_amount req.payment = .ok feeAmt ∧
    validate_terminal_fee_and_hints_w24 withdrawal feeAmt b2 b3 = .ok (.Ok hasFee) ∧
    vault.is_native_sol_identity_v1 master.identity = .ok native ∧
    plan_spend_layout_w24 p a lane withdrawal hasFee native b0 b1 = .ok (.Ok layout) ∧
    Slice.index_usize a 0#usize = .ok masterAI ∧
    Slice.index_usize a layout.marker_index = .ok marker ∧
    Slice.index_usize a layout.payer_index = .ok payer ∧
    Slice.index_usize a layout.system_index = .ok sysAI ∧
    plan_custody_transfers_w24 p a masterAI master req layout.token_start
      { vault_authority := b2, vault_token_account := b3 } native rent = .ok (.Ok (wd, fee)) ∧
    PaymentPublic24.nullifier req.payment = .ok nf ∧
    aspis_statement.poseidon24.encode_digest24_canonical nf = .ok nfBytes ∧
    prepare_marker_account_24 rt () p masterAI master.identity.asset_mint master.bump
      nfBytes payer marker sysAI rent = .ok (.Ok len, ()) ∧
    TerminalVerifierCpiReturn24 a reqBytes layout ret ∧
    verify_return_data_w24 req masterAI.key lane ret = .ok (.Ok (laneBytes, root, idx)) ∧
    settle_custody_w24 a masterAI layout.token_start withdrawal wd fee = .ok (.Ok ()) ∧
    write_terminal_state_w24 a lane.tree.root laneBytes root idx layout.page nfBytes
      layout.marker_index len = .ok (.Ok ()) →
    e = .spend ⟨reqBytes, masterAI.key, nfBytes, ret, wd, fee⟩ ∧
    Asq2VerifierCpiRow24 a layout reqBytes ret ∧
    let markerInfos := Array.to_slice (Array.make 4#usize [payer, marker, masterAI, sysAI])
    ∃ prep0 verInfos prep mid settled,
      AtomPoolOwnerWriteRow24 p pre prep ∧
      NonPoolNoPoolOwnedForgeRow24 p pre prep ∧
      SplR2_TokenCpiOwnerWrite24 p token sys pre prep0 ∧
      UnseededWritableFrameRow24 markerInfos pre prep0 ∧
      (∀ ai ∈ markerInfos.val, ai.key = sv.vaultKey → ai.is_writable = false) ∧
      TerminalVerifierCpiInfos24 a reqBytes layout ret verInfos ∧
      UnseededWritableFrameRow24 verInfos prep0 prep ∧
      (∀ ai ∈ verInfos.val, ai.key = sv.vaultKey → ai.is_writable = false) ∧
      (∀ ai ∈ verInfos.val, ai.key = sv.authorityKey → ai.is_writable = false) ∧
      NonPoolSplMintDecimalsRow24 token sv prep0 prep ∧
      SplLeg24 p token sys sv initial a masterAI prep mid wd ∧
      SplLeg24 p token sys sv initial a masterAI mid settled fee ∧
      TerminalWritesAt p ⟨sv.vaultKey, false⟩ a layout lane.tree.root root idx laneBytes nfBytes settled post

/-- Physical Pool root execution step:
- For `.native vaultKey`, executes `processor.process_instruction` with each Pool branch governed
  by V1 adopted rows plus the 23 Dec adopted `NonPoolNoPoolOwnedForgeRow24`.
- For `.spl token sys incinerator sv initial`, executes `processor.process_instruction` with each
  Pool branch governed by the owner-adopted runtime rows (`SPL-R1`..`SPL-R5`,
  `UnseededWritableFrameRow24`, 21 Dec `AS2D` readback, V1 `WriteAccountDataEffect24`, and the
  23 Dec adopted `NonPoolNoPoolOwnedForgeRow24` and `NonPoolSplMintDecimalsRow24`). -/
def processAtPhysicalW24 (p sys : PK) (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (s t : State) (e : Event) : Prop :=
  match spec with
  | .native vaultKey =>
      ∃ a ix, processor.process_instruction p a ix = .ok (.Ok ()) ∧
        AccountsMatchState24 cb cl s a ∧
        match classifyPoolMagic ix with
        | .as2i => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            NativeInitLink24 p ⟨vaultKey, true⟩ s t a ix r e
        | .as2c => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            NativeCheckpointLink24 p ⟨vaultKey, true⟩ s t a ix r e
        | .as2d => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            NativeDepositLink24 p ⟨vaultKey, true⟩ s t a ix r e
        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            NativeTerminalW24Link24 p ⟨vaultKey, true⟩ s t a ix r e
        | _ => False
  | .spl token sys' incinerator sv initial =>
      sys' = sys ∧
      ∃ a ix, processor.process_instruction p a ix = .ok (.Ok ()) ∧
        AccountsMatchState24 cb cl s a ∧
        match classifyPoolMagic ix with
        | .as2i => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            SplInitLink24 p token sys sv initial s t a ix r e
        | .as2c => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            SplCheckpointLink24 p token sys sv s t a ix r e
        | .as2d => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            SplDepositLink24 p token sys incinerator sv initial s t a ix r e
        | .asq2 => ∀ r, solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok r) →
            SplTerminalW24Link24 p token sys sv initial s t a ix r e
        | _ => False

/-- Every `processAtPhysicalW24` step projects directly to `processAtW24`. -/
theorem processAtPhysicalW24_to_processAtW24 {p sys cb cl s t e} {spec : VaultCustodySpec p}
    (hStep : processAtPhysicalW24 p sys spec cb cl s t e) :
    processAtW24 p spec.toVault cb cl s t e := by
  cases spec with
  | native vaultKey =>
    obtain ⟨a, ix, top, entry, link⟩ := hStep
    refine ⟨a, ix, top, entry, ?_⟩
    cases tag : classifyPoolMagic ix <;> rw [tag] at link <;> try exact link
    case as2i =>
      intro r hr created image lanes gen wr m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8 picks
      obtain ⟨funding, s0, s1, s2, s3, s4, s5, s6, s7, s8, he, atom, _, _, bal, _,
        k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩ :=
        link r hr created image lanes gen wr m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8 picks
      exact ⟨funding, s0, s1, s2, s3, s4, s5, s6, s7, s8, he, atom, bal,
        k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩
    case as2d =>
      intro r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls
      obtain ⟨he, prep, settled, hp, _, hs, _, dlink, dwrites⟩ :=
        link r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls
      exact ⟨he, prep, settled, hp, hs, dlink, dwrites⟩
    case as2c =>
      intro r hr m c len bytes masterImage ref back buf master lanes ck calls
      obtain ⟨he, kc, km, prep, mid, atom, _, same, cw, mw⟩ :=
        link r hr m c len bytes masterImage ref back buf master lanes ck calls
      exact ⟨he, kc, km, prep, mid, atom, same, cw, mw⟩
    case asq2 =>
      intro r hr n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee
        layout masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx calls
      obtain ⟨he, cpiRow, prep, mid, settled, atom, _, same, leg1, leg2, writes⟩ :=
        link r hr n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee
          layout masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx calls
      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1, leg2, writes⟩
  | spl token sys' incinerator sv initial =>
    obtain ⟨rfl, a, ix, top, entry, link⟩ := hStep
    refine ⟨a, ix, top, entry, ?_⟩
    cases tag : classifyPoolMagic ix <;> rw [tag] at link <;> try exact link
    case as2i =>
      intro r hr created image lanes gen wr m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8 picks
      obtain ⟨funding, s0, s1, s2, s3, s4, s5, s6, s7, s8, _, he, atom, _, _, _, bal, _,
        k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩ :=
        link r hr created image lanes gen wr m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8 picks
      exact ⟨funding, s0, s1, s2, s3, s4, s5, s6, s7, s8, he, atom, bal,
        k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩
    case as2d =>
      intro r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls
      obtain ⟨he, prep, settled, hModePrep, hAdjSet, dlink, dwrites⟩ :=
        link r hr inputs laneAcc curPage native mode start expected plan page len updated adjusted calls
      have hp : AtomPoolOwnerWriteRow24 p s prep := by
        cases mode with
        | SamePage _ =>
          rw [hModePrep]
          exact fun _ h => ⟨h, rfl, le_rfl⟩
        | FreshGenesis _ _ => exact hModePrep.1
        | FreshRollover _ _ _ => exact hModePrep.1
      have hs : AtomPoolOwnerWriteRow24 p prep settled := by
        cases adjusted with
        | Native _ => exact False.elim hAdjSet
        | Spl _ =>
          obtain ⟨_, _, hAtomSet, _, _, _, _⟩ := hAdjSet
          exact hAtomSet
      exact ⟨he, prep, settled, hp, hs, dlink, dwrites⟩
    case as2c =>
      intro r hr m c len bytes masterImage ref back buf master lanes ck calls
      obtain ⟨he, kc, km, prep, mid, atom, _, _, hPrepFrame, cw, mw⟩ :=
        link r hr m c len bytes masterImage ref back buf master lanes ck calls
      have same : prep sv.vaultKey = s sv.vaultKey := by
        rcases hPrepFrame with rfl | ⟨ckInfos, _, hFr, hRo⟩
        · rfl
        · exact hFr sv.vaultKey hRo
      exact ⟨he, kc, km, prep, mid, atom, same, cw, mw⟩
    case asq2 =>
      intro r hr n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee
        layout masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx calls
      obtain ⟨he, cpiRow, prep0, verInfos, prep, mid, settled, atom, _, _, hFrameMark, hMarkRo,
        _, hFrameVer, hVerVaultRo, _, _, leg1, leg2, writes⟩ :=
        link r hr n reqBytes hintsSlice b0 b1 b2 b3 req master lane native withdrawal feeAmt hasFee
          layout masterAI marker payer sysAI wd fee nf nfBytes len ret laneBytes root idx calls
      have same : prep sv.vaultKey = s sv.vaultKey :=
        (hFrameVer sv.vaultKey hVerVaultRo).trans (hFrameMark sv.vaultKey hMarkRo)
      exact ⟨he, dispatchLinkW24_of_asq2VerifierCpiRow24 cpiRow, prep, mid, settled, atom, same, leg1.1, leg2.1, writes⟩

/-- **Derived Vault Invariant Preservation (`processAtPhysicalW24_preserves_invariant`)**:
proves `spec.invariant s → spec.invariant t` directly from the translated Pool code
(`process_instruction_complete_dispatch`, `dispatch_pool_instruction_v1_exact`, and the four
branch unfold theorems) together with the owner-adopted runtime rows (`SPL-R1`, `SPL-R2`,
`SPL-R3`, `SPL-R5`, `UnseededWritableFrameRow24`, `WriteAccountDataEffect24`,
`TransferLamportsEffect24`, `AtomPoolOwnerWriteRow24`, and the 23 Dec adopted
`NonPoolSplMintDecimalsRow24`). -/
theorem processAtPhysicalW24_preserves_invariant {p sys cb cl s t e} {spec : VaultCustodySpec p}
    (hValid : spec.valid)
    (hStep : processAtPhysicalW24 p sys spec cb cl s t e)
    (hInv : spec.invariant s) :
    spec.invariant t := by
  cases spec with
  | native vaultKey =>
    exact native_processAtW24_preserves_owner (processAtPhysicalW24_to_processAtW24 hStep) hInv
  | spl token sys' incinerator sv initial =>
    obtain ⟨hShape, hMint⟩ := hInv
    obtain ⟨rfl, accounts, data, top, _, link⟩ := hStep
    obtain ⟨_, length, dispatched⟩ :=
      V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ top
    have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
    cases tag : classifyPoolMagic data <;> rw [tag] at link route <;> try exact False.elim link
    case as2i =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨created, image, lanes, genesis, call⟩ := initializeAt h
      obtain ⟨m, l1, l2, l3, l4, l5, l6, l7, l8, b1, b2, b3, b4, b5, b6, b7, b8,
        r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16,
        _, _, _, _, _, _, _, _, _, _⟩ :=
        write_initialize_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ call
      obtain ⟨_, s0, s1, s2, s3, s4, s5, s6, s7, s8, mid0, _, _, _, hR2, hTokStep, _, _,
        k0, h0, k1, h1, k2, h2, k3, h3, k4, h4, k5, h5, k6, h6, k7, h7, k8, h8⟩ :=
        link r hr _ _ _ genesis call m l1 l2 l3 l4 l5 l6 l7 l8 b1 b2 b3 b4 b5 b6 b7 b8
          ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩
      have hMid0 := (spl_r2_preserves_shape_and_cash hValid hR2 hShape).1
      have hMintMid0 := spl_r2_preserves_mint_decimals hValid hR2 hMint
      have hS0 : SplVaultShape24 p token sys' sv initial s0 := by
        rcases hTokStep with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hR3, _, _⟩
        · exact hMid0
        · exact hR3.preservesShape hMid0
      have hM0 : SplMintDecimalsAt24 token sv initial s0 := by
        rcases hTokStep with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, hMintRow⟩
        · exact hMintMid0
        · exact nonPoolSplMintDecimals_preserves hMintRow hMintMid0
      have hS1 := (write_preserves_spl_shape h0 k0 hS0).1
      have hS2 := (write_preserves_spl_shape h1 k1 hS1).1
      have hS3 := (write_preserves_spl_shape h2 k2 hS2).1
      have hS4 := (write_preserves_spl_shape h3 k3 hS3).1
      have hS5 := (write_preserves_spl_shape h4 k4 hS4).1
      have hS6 := (write_preserves_spl_shape h5 k5 hS5).1
      have hS7 := (write_preserves_spl_shape h6 k6 hS6).1
      have hS8 := (write_preserves_spl_shape h7 k7 hS7).1
      have hM1 := write_preserves_mint_decimals_of_hi_gt82 h0 (by decide) hM0
      have hM2 := write_preserves_mint_decimals_of_hi_gt82 h1 (by decide) hM1
      have hM3 := write_preserves_mint_decimals_of_hi_gt82 h2 (by decide) hM2
      have hM4 := write_preserves_mint_decimals_of_hi_gt82 h3 (by decide) hM3
      have hM5 := write_preserves_mint_decimals_of_hi_gt82 h4 (by decide) hM4
      have hM6 := write_preserves_mint_decimals_of_hi_gt82 h5 (by decide) hM5
      have hM7 := write_preserves_mint_decimals_of_hi_gt82 h6 (by decide) hM6
      have hM8 := write_preserves_mint_decimals_of_hi_gt82 h7 (by decide) hM7
      exact ⟨(write_preserves_spl_shape h8 k8 hS8).1,
        write_preserves_mint_decimals_of_hi_gt82 h8 (by decide) hM8⟩
    case as2d =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨inp, l, c, native, mode, i, expected, plan, page, len, upd, adj, calls⟩ :=
        deposit_calls_exact h
      obtain ⟨_, prep, settled, hModePrep, hAdjSet, _, write⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ _ calls
      obtain ⟨_, _, _, _, _, _, _, _, _, wr⟩ := calls
      obtain ⟨ai, pg, j, w, hl, hj, hpg, _, _, _⟩ :=
        write_deposit_accounts_24_unfold_and_preserve (program_id := p) _ _ _ _ _ wr
      obtain ⟨kl, kp, u, lw, pw⟩ := write _ _ _ _ hl hj hpg
      have hPrep : SplVaultShape24 p token sys' sv initial prep := by
        cases mode with
        | SamePage _ => exact hModePrep ▸ hShape
        | FreshGenesis _ _ => exact (spl_r2_preserves_shape_and_cash hValid hModePrep.2.2 hShape).1
        | FreshRollover _ _ _ => exact (spl_r2_preserves_shape_and_cash hValid hModePrep.2.2 hShape).1
      have hMintPrep : SplMintDecimalsAt24 token sv initial prep := by
        cases mode with
        | SamePage _ => exact hModePrep ▸ hMint
        | FreshGenesis _ _ => exact spl_r2_preserves_mint_decimals hValid hModePrep.2.2 hMint
        | FreshRollover _ _ _ => exact spl_r2_preserves_mint_decimals hValid hModePrep.2.2 hMint
      have hSet : SplVaultShape24 p token sys' sv initial settled := by
        cases adj with
        | Native _ => exact False.elim hAdjSet
        | Spl _ =>
          obtain ⟨_, _, _, _, hR5, hR3, _⟩ := hAdjSet
          have _ := hR3.unsignedNonDebiting rfl (hR5 hValid) hPrep
          exact hR3.preservesShape hPrep
      have hMintSet : SplMintDecimalsAt24 token sv initial settled := by
        cases adj with
        | Native _ => exact False.elim hAdjSet
        | Spl _ =>
          obtain ⟨_, _, _, _, _, _, hMintRow⟩ := hAdjSet
          exact nonPoolSplMintDecimals_preserves hMintRow hMintPrep
      have hU := (write_preserves_spl_shape lw kl hSet).1
      have hMintU := write_preserves_mint_decimals_of_hi_gt82 lw (by decide) hMintSet
      obtain ⟨_, hDepPageOk⟩ := hj
      exact ⟨(page_write_preserves_spl_shape pw kp hU).1,
        page_write_preserves_mint_decimals pw (deposit_page_write_24_appendOne_hi_gt82 hDepPageOk) hMintU⟩
    case as2c =>
      obtain ⟨r, ⟨⟩, hr, h⟩ := route
      obtain ⟨m, c, len, bytes, image, ref, back, buf, master, lanes, ck, calls⟩ :=
        checkpoint_calls_exact h
      obtain ⟨_, kc, km, prep, mid, _, _, hR2, _, cw, mw⟩ :=
        link r hr _ _ _ _ _ _ _ _ _ _ _ calls
      have hPrep := (spl_r2_preserves_shape_and_cash hValid hR2 hShape).1
      have hMintPrep := spl_r2_preserves_mint_decimals hValid hR2 hMint
      have hMid := (write_preserves_spl_shape cw kc hPrep).1
      have hMintMid := write_preserves_mint_decimals_of_hi_gt82 cw (by decide) hMintPrep
      exact ⟨(write_preserves_spl_shape mw km hMid).1,
        write_preserves_mint_decimals_of_hi_gt82 mw (by decide) hMintMid⟩
    case asq2 =>
      obtain ⟨clk, r, ⟨⟩, _, hr, h⟩ := route
      obtain ⟨n, reqBytes, hints, b0, b1, b2, b3, req, master, lane, native, wd, amt, hasFee, layout,
        m, marker, payer, system, w, f, nf, serial, len, ret, bytes, root, idx, calls⟩ :=
        terminal_calls_exact h
      obtain ⟨_, _, prep0, verInfos, prep, mid, settled, _, _, hR2, _, _, _, hFrame, hVerVaultRo, hVerAuthRo,
        hMintVer, leg1, leg2, writes⟩ :=
        link r hr n reqBytes hints b0 b1 b2 b3 req master lane native wd amt hasFee layout
          m marker payer system w f nf serial len ret bytes root idx calls
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, mark, _, _, _, _, _, _, _, _, _, write⟩ := calls
      have hPrep0 := (spl_r2_preserves_shape_and_cash hValid hR2 hShape).1
      have hMintPrep0 := spl_r2_preserves_mint_decimals hValid hR2 hMint
      have hPrep := (readonly_cpi_preserves_spl_and_cash hFrame hVerVaultRo hVerAuthRo hPrep0).1
      have hMintPrep := nonPoolSplMintDecimals_preserves hMintVer hMintPrep0
      have hLeg : ∀ {s1 s2 x}, SplLeg24 p token sys' sv initial accounts m s1 s2 x →
          SplVaultShape24 p token sys' sv initial s1 ∧ SplMintDecimalsAt24 token sv initial s1 →
          SplVaultShape24 p token sys' sv initial s2 ∧ SplMintDecimalsAt24 token sv initial s2 := by
        intro s1 s2 x hL ⟨hS, hM⟩
        rcases x with _ | (spl | nat)
        · exact ⟨hL.1 ▸ hS, hL.1 ▸ hM⟩
        · exact ⟨hL.2.1.preservesShape hS, nonPoolSplMintDecimals_preserves hL.2.2.2 hM⟩
        · exact False.elim hL.2
      have ⟨hMid, hMintMid⟩ := hLeg leg1 ⟨hPrep, hMintPrep⟩
      have ⟨hSet, hMintSet⟩ := hLeg leg2 ⟨hMid, hMintMid⟩
      obtain ⟨l, pg, m', j, wPage, bMark, hl, hj, hpg, hm', img, _, _, mwCall, _⟩ :=
        write_terminal_state_w24_s1_s2_and_vaults (program_id := p) _ _ _ _ _ _ _ _ _ write
      obtain ⟨kl, kp, km, u, rSt, lw, pw, _, hMarkLen48, mw⟩ := writes _ _ _ _ _ _ hl hj hpg hm' img mwCall
      have hU := (write_preserves_spl_shape lw kl hSet).1
      have hMintU := write_preserves_mint_decimals_of_hi_gt82 lw (by decide) hMintSet
      obtain ⟨_, hTermPageOk⟩ := hj
      have hR := (page_write_preserves_spl_shape pw kp hU).1
      have hMintR := page_write_preserves_mint_decimals pw
        (terminal_page_write_24_appendOne_hi_gt82 hTermPageOk) hMintU
      exact ⟨(write_preserves_spl_shape mw km hR).1,
        write_preserves_mint_decimals_of_len_ne mw (by omega) hMintR⟩

/-- Physical execution history extending `V2.Funds10.HistoryW24` with:
1. Committed Pool roots (`AS2I`, `AS2D`, `AS2C`, `ASQ2`) governed by `processAtPhysicalW24`
   (deriving vault invariant preservation — including `SplMintDecimalsAt24` for legacy SPL —
   from `SPL-R1`..`SPL-R5`, `UnseededWritableFrameRow24`, 23 Dec adopted
   `NonPoolNoPoolOwnedForgeRow24` and `NonPoolSplMintDecimalsRow24`, and the translated Pool
   code — NO assumed invariant step);
2. Arbitrary interleaved committed **non-Pool roots** governed by owner-adopted
   `AtomPoolOwnerWriteRow24` (8 Dec 2026), `SPL-R4` `SplR4_NonPoolSplTokenCustody24`
   (20 Dec 2026), and 23 Dec adopted `NonPoolNoPoolOwnedForgeRow24` and
   `NonPoolSplMintDecimalsRow24`;
3. Agave fee preprocessing (`PreprocessFeePayerOwnerRow24`, 13/14 Dec 2026);
4. Failed-transaction rollbacks (`FailedTransactionRollbackRow24`, 18 Nov 2026). -/
inductive PhysicalHistoryW24 (p sys : PK) (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    State → State → List Event → Prop where
  | nil (s) : PhysicalHistoryW24 p sys spec cb cl s s []
  | poolRoot {s t u e es} :
      processAtPhysicalW24 p sys spec cb cl s t e →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u (e :: es)
  | nonPool {s t u es} :
      AtomPoolOwnerWriteRow24 p s t →
      NonPoolNoPoolOwnedForgeRow24 p s t →
      (match spec with
       | .native _ => True
       | .spl token system incinerator sv initial =>
           SplR4_NonPoolSplTokenCustody24 p token system incinerator sv initial s t ∧
           NonPoolSplMintDecimalsRow24 token sv s t) →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u es
  | fees {s t u es} :
      PreprocessFeePayerOwnerRow24 sys s t →
      (spec.toVault.native = true → (s spec.toVault.key).copied_owner ≠ sys) →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u es
  | rollback {s t u es} :
      FailedTransactionRollbackRow24 sys s t →
      (spec.toVault.native = true → (s spec.toVault.key).copied_owner ≠ sys) →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u es

/-- Physical custody and conservation conclusion across an arbitrary `PhysicalHistoryW24`.
Notice that the balance relation is an inequality `cash v s + incoming ≤ cash v t + outgoing`,
because Agave permits external non-Pool credits (SOL transfers or SPL `TransferChecked` credits
into the vault) while forbidding every unauthorised debit. -/
structure PhysicalFundsW24 (p : PK) (spec : VaultCustodySpec p)
    (s t : State) (es : List Event) : Prop where
  invariant : spec.invariant t
  balanceLe : cash spec.toVault s + (es.map incoming).sum ≤
    cash spec.toVault t + (es.map outgoing).sum
  unique : ((logOf es).map ident).Nodup
  authorisation : ∀ q ∈ logOf es, AcceptedW24 p q
  fresh : ∀ q ∈ logOf es, ¬ Spent p s (ident q)
  occupied : ∀ q ∈ logOf es, Spent p t (ident q)
  retained : Keeps p s t

theorem physical_custody_w24 {p sys cb rb cl s t es} {spec : VaultCustodySpec p}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : spec.valid)
    (hInv0 : spec.invariant s)
    (run : PhysicalHistoryW24 p sys spec cb cl s t es) :
    PhysicalFundsW24 p spec s t es := by
  induction run with
  | nil s =>
    exact ⟨hInv0, by simp, by simp [logOf], by simp [logOf], by simp [logOf], by simp [logOf],
      fun _ h => h⟩
  | @poolRoot s mid u e es hStep _ ih =>
    have hLoc := processAtW24_sound sdk (processAtPhysicalW24_to_processAtW24 hStep)
    have hInvMid := processAtPhysicalW24_preserves_invariant hValid hStep hInv0
    have hTail := ih hInvMid
    obtain ⟨hBal, hKeep, hOne⟩ := hLoc
    have hMem : ∀ q, q ∈ logOf (e :: es) ↔ q ∈ queries e ∨ q ∈ logOf es := by simp [logOf]
    refine ⟨hTail.invariant, ?_, ?_, ?_, ?_, ?_, fun k hk => hTail.retained k (hKeep k hk)⟩
    · have hRest := hTail.balanceLe
      simp only [List.map_cons, List.sum_cons]
      omega
    · have hNodup : ((queries e).map ident).Nodup := by cases e <;> simp [queries]
      rw [show logOf (e :: es) = queries e ++ logOf es from List.flatMap_cons,
        List.map_append, List.nodup_append]
      refine ⟨hNodup, hTail.unique, ?_⟩
      intro id1 h1 id2 h2 hEq
      obtain ⟨q, mq, rfl⟩ := List.mem_map.mp h1
      obtain ⟨r, mr, eq⟩ := List.mem_map.mp h2
      exact hTail.fresh r mr (by rw [eq, ← hEq]; exact (hOne q mq).2.2)
    · intro q hq
      exact ((hMem q).mp hq).elim (fun m => (hOne q m).1) (hTail.authorisation q)
    · intro q hq
      exact ((hMem q).mp hq).elim (fun m => (hOne q m).2.1)
        (fun m old => hTail.fresh q m (old.mono hKeep))
    · intro q hq
      exact ((hMem q).mp hq).elim (fun m => (hOne q m).2.2.mono hTail.retained)
        (hTail.occupied q)
  | @nonPool s mid u es hAtom _ hNonPool _ ih =>
    have hKeep : Keeps p s mid := fun _ hk => markerOccupied_preserved_nonPool hAtom hk
    cases spec with
    | native k =>
      have ⟨hInvMid, hCashLe, _⟩ := atom_preserves_native_vault (v := ⟨k, true⟩) rfl hAtom hInv0
      have hTail := ih hInvMid
      exact ⟨hTail.invariant,
        by have hB := hTail.balanceLe; dsimp only [VaultCustodySpec.toVault] at hB ⊢; omega,
        hTail.unique,
        hTail.authorisation, fun q hq old => hTail.fresh q hq (old.mono hKeep),
        hTail.occupied, fun j hj => hTail.retained j (hKeep j hj)⟩
    | spl token system incinerator sv initial =>
      have ⟨hShapeMid, hBalLe⟩ := hNonPool.1 hValid hInv0.1
      have hMintMid := nonPoolSplMintDecimals_preserves hNonPool.2 hInv0.2
      have hTail := ih ⟨hShapeMid, hMintMid⟩
      have hCashLe : cash (VaultCustodySpec.spl (p := p) token system incinerator sv initial).toVault s ≤
          cash (VaultCustodySpec.spl (p := p) token system incinerator sv initial).toVault mid := by
        simpa [VaultCustodySpec.toVault, cash] using hBalLe
      exact ⟨hTail.invariant, by have := hTail.balanceLe; omega, hTail.unique,
        hTail.authorisation, fun q hq old => hTail.fresh q hq (old.mono hKeep),
        hTail.occupied, fun j hj => hTail.retained j (hKeep j hj)⟩
  | @fees s mid u es hRow hNv _ ih | @rollback s mid u es hRow hNv _ ih =>
    have hKeep : Keeps p s mid := fun _ hk => markerOccupied_preserved_rollback hRow hk
    cases spec with
    | native k =>
      have hInvMid : (mid k).copied_owner = p := (hRow.1 k).trans hInv0
      have hEqLamp : (mid k).copied_lamports = (s k).copied_lamports :=
        by_contra fun hNe => hNv rfl (hRow.2.2 k hNe)
      have hCashEq : cash (VaultCustodySpec.native (p := p) k).toVault mid =
          cash (VaultCustodySpec.native (p := p) k).toVault s := by
        simp [VaultCustodySpec.toVault, cash, hEqLamp]
      have hTail := ih hInvMid
      exact ⟨hTail.invariant, by rw [← hCashEq]; exact hTail.balanceLe, hTail.unique,
        hTail.authorisation, fun q hq old => hTail.fresh q hq (old.mono hKeep),
        hTail.occupied, fun j hj => hTail.retained j (hKeep j hj)⟩
    | spl token system incinerator sv initial =>
      have ⟨hShapeMid, hCashEq⟩ := owner_data_eq_preserves_spl hRow.1 hRow.2.1 hInv0.1
      have hMintMid := owner_data_eq_preserves_mint_decimals hRow.1 hRow.2.1 hInv0.2
      have hTail := ih ⟨hShapeMid, hMintMid⟩
      exact ⟨hTail.invariant,
        by have hB := hTail.balanceLe; dsimp only [VaultCustodySpec.toVault] at hB ⊢; rw [← hCashEq]; exact hB,
        hTail.unique, hTail.authorisation, fun q hq old => hTail.fresh q hq (old.mono hKeep),
        hTail.occupied, fun j hj => hTail.retained j (hKeep j hj)⟩

/-- **Native SOL Physical Custody Theorem (D5 / D9)** over arbitrary `PhysicalHistoryW24`
(all four width-24 Pool instructions, interleaved non-Pool roots, fee preprocessing, and
failed-transaction rollbacks), using strictly owner-adopted runtime rows. -/
theorem native_sol_physical_custody_w24 {p sys cb rb cl vaultKey s t es}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hOwn0 : (s vaultKey).copied_owner = p)
    (run : PhysicalHistoryW24 p sys (.native vaultKey) cb cl s t es) :
    PhysicalFundsW24 p (.native vaultKey) s t es ∧
    (cash ⟨vaultKey, true⟩ t < cash ⟨vaultKey, true⟩ s →
      ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee ∧ AcceptedW24 p q) := by
  have hF := physical_custody_w24 (spec := .native vaultKey) sdk trivial hOwn0 run
  refine ⟨hF, fun hDrop => ?_⟩
  have hPos : 0 < (es.map outgoing).sum := by have := hF.balanceLe; simp [VaultCustodySpec.toVault] at this; omega
  obtain ⟨ev, hMem, hEvPos⟩ : ∃ x ∈ es, 0 < outgoing x := by
    by_contra! hAll
    have hZero : (es.map outgoing).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Nat.eq_zero_of_le_zero (hAll x hx)
    omega
  cases ev with
  | spend q =>
    have hq : q ∈ logOf es := List.mem_flatMap.mpr ⟨_, hMem, by simp [queries]⟩
    exact ⟨q, hq, hEvPos, hF.authorisation q hq⟩
  | _ => simp [outgoing] at hEvPos

/-- **Legacy SPL Token Physical Custody Theorem (D6 / D9)** over arbitrary `PhysicalHistoryW24`
(all four width-24 Pool instructions, interleaved non-Pool roots under `SPL-R4` and
`NonPoolSplMintDecimalsRow24`, fee preprocessing, and failed-transaction rollbacks), preserving
both `SplVaultShape24` and `SplMintDecimalsAt24` inductively from strictly adopted runtime rows. -/
theorem legacy_spl_physical_custody_w24 {p sys token incinerator cb rb cl sv initial s t es}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : SplVaultSpecValid24 p token sys incinerator sv)
    (hShape0 : SplVaultShape24 p token sys sv initial s)
    (hMint0 : SplMintDecimalsAt24 token sv initial s)
    (run : PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl s t es) :
    PhysicalFundsW24 p (.spl token sys incinerator sv initial) s t es ∧
    (cash ⟨sv.vaultKey, false⟩ t < cash ⟨sv.vaultKey, false⟩ s →
      ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee ∧ AcceptedW24 p q) := by
  have hF := physical_custody_w24 (spec := .spl token sys incinerator sv initial) sdk hValid
    ⟨hShape0, hMint0⟩ run
  refine ⟨hF, fun hDrop => ?_⟩
  have hPos : 0 < (es.map outgoing).sum := by have := hF.balanceLe; simp [VaultCustodySpec.toVault] at this; omega
  obtain ⟨ev, hMem, hEvPos⟩ : ∃ x ∈ es, 0 < outgoing x := by
    by_contra! hAll
    have hZero : (es.map outgoing).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact Nat.eq_zero_of_le_zero (hAll x hx)
    omega
  cases ev with
  | spend q =>
    have hq : q ∈ logOf es := List.mem_flatMap.mpr ⟨_, hMem, by simp [queries]⟩
    exact ⟨q, hq, hEvPos, hF.authorisation q hq⟩
  | _ => simp [outgoing] at hEvPos

/-- **Direct Translated-Pool Double-Spend Rejection (`duplicate_nullifier_rejected_by_process_instruction`)**:
if nullifier `(masterKey, serial)` is already occupied in state `s` (`Spent p s (masterKey, serial)`),
then ANY `ASQ2` call to the translated Pool entrypoint `processor.process_instruction p a ix`
whose accounts match `s` and whose request decodes to `(masterKey, serial)` is REJECTED
(`≠ .ok (.Ok ())`). -/
theorem duplicate_nullifier_rejected_by_process_instruction
    {p sys cb rb cl s a ix n reqBytes req nf m masterKey serial}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hSpent : Spent p s (masterKey, serial))
    (hEntry : AccountsMatchState24 cb cl s a)
    (hMagic : classifyPoolMagic ix = .asq2)
    (hN : TERMINAL_REQUEST_24_BYTES = .ok n)
    (hSlice : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      ix { «end» := n } = .ok reqBytes)
    (hDec : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
      .ok (.Ok req))
    (hNf : aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf)
    (hEnc : aspis_statement.poseidon24.encode_digest24_canonical nf = .ok serial)
    (hM : Slice.index_usize a 0#usize = .ok m)
    (hMaster : m.key = masterKey) :
    processor.process_instruction p a ix ≠ .ok (.Ok ()) := by
  intro hOk
  obtain ⟨_, length, dispatched⟩ :=
    V2.Funds3.WholeDispatch24.process_instruction_complete_dispatch _ _ _ hOk
  have route := V2.Funds3.WholeDispatch24.dispatch_pool_instruction_v1_exact _ _ _ length dispatched
  rw [hMagic] at route
  obtain ⟨clk, r, ⟨⟩, _, _, hTerm⟩ := route
  obtain ⟨n', reqBytes', _, _, _, _, _, req', master', _, _, _, _, _, layout',
    m', marker', payer', system', _, _, nf', serial', len', _, _, _, _, calls⟩ :=
    terminal_calls_exact hTerm
  obtain ⟨hn', hSlice', _, _, _, _, _, hDec', _, _, _, _, _, _, hm', hMark', _, _, _,
    hNf', hEnc', hPrep', _, _, _, _⟩ := calls
  cases Result.ok_injective (hN.symm.trans hn')
  cases Result.ok_injective (hSlice.symm.trans hSlice')
  cases core.result.Result.Ok.inj (Result.ok_injective (hDec.symm.trans hDec'))
  cases Result.ok_injective (hNf.symm.trans hNf')
  cases Result.ok_injective (hEnc.symm.trans hEnc')
  cases Result.ok_injective (hM.symm.trans hm')
  obtain ⟨derived, _, fresh⟩ :=
    prepare_marker_account_24_sound rt sdk.pubkeyEq sdk.borrowCarried
      s () () p m master'.identity.asset_mint master'.bump serial payer' marker' system' r len'
      (indexed_match hEntry hMark') hPrep'
  obtain ⟨k, hDerK, hOccK⟩ := hSpent
  have hDer' : IsDerivedMarker24 p masterKey serial marker'.key := hMaster ▸ derived
  have hEqK : marker'.key = k := isDerivedMarker24_unique hDer' hDerK
  exact fresh (hEqK ▸ hOccK)

/-- Direct rejection of a duplicate-nullifier spend at the `processAtW24` level. -/
theorem duplicate_nullifier_rejected_by_processAtW24
    {p sys cb rb cl v s t q}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hSpent : Spent p s (ident q)) :
    ¬ processAtW24 p v cb cl s t (.spend q) := by
  intro hStep
  have hLoc := processAtW24_sound sdk hStep
  exact (hLoc.2.2 q (List.mem_singleton_self q)).2.1 hSpent

/-! ## 6. Joint Satisfiability and Refutability Witnesses for All SPL and Proposed Rows -/

/-- Unconditional joint satisfiability of `SPL-R2`, `SPL-R3`, `SPL-R4`, `SPL-R5`,
`UnseededWritableFrameRow24`, `NonPoolNoPoolOwnedForgeRow24`, and `NonPoolSplMintDecimalsRow24`
on an arbitrary state `s`. -/
theorem spl_rows_jointly_satisfiable (pool token system incinerator : PK)
    (sv : SplVaultSpec24) (initial : Copy) (s : State) :
    SplR2_TokenCpiOwnerWrite24 pool token system s s ∧
    SplR3_TokenProgramPoolCpi24 pool token system sv initial false (Slice.from [] (by decide)) s s ∧
    SplR4_NonPoolSplTokenCustody24 pool token system incinerator sv initial s s ∧
    SplR5_RootPdaNonSigner24 pool token system incinerator sv (Slice.from [] (by decide)) ∧
    UnseededWritableFrameRow24 (Slice.from [] (by decide)) s s ∧
    NonPoolNoPoolOwnedForgeRow24 pool s s ∧
    NonPoolSplMintDecimalsRow24 token sv s s := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact ⟨fun _ h => ⟨h, rfl⟩, fun _ h => h⟩
  · exact ⟨fun h => h, fun _ _ _ => le_rfl⟩
  · intro _ h; exact ⟨h, le_rfl⟩
  · intro _ a ha; cases ha
  · intro _ _; rfl
  · intro k hNe hEq; exact False.elim (hNe hEq)
  · intro h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩

/-- Refutability of `SPL-R2` when a faulty System CPI alters a `token`-owned account's owner
to `system` (`system ≠ token`, `pool ≠ token`). -/
theorem spl_r2_refutable (pool token system key : PK)
    (hSysNeTok : system ≠ token) (hPoolNeTok : pool ≠ token) :
    ∃ sPre sPost : State, ¬ SplR2_TokenCpiOwnerWrite24 pool token system sPre sPost := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sPre : State := fun _ => ⟨token, 0#u64, emptyVec⟩
  let sPost : State := fun _ => ⟨system, 0#u64, emptyVec⟩
  refine ⟨sPre, sPost, ?_⟩
  intro hR2
  have hOwn := ((hR2 hSysNeTok hPoolNeTok).1 key rfl).1
  exact hSysNeTok hOwn

/-- Refutability of `SPL-R4` when a non-Pool root changes a valid SPL vault's owner from
`token` to `system` (`system ≠ token`). -/
theorem spl_r4_refutable (pool token system incinerator : PK)
    (sv : SplVaultSpec24) (hVal : SplVaultSpecValid24 pool token system incinerator sv)
    (initial : Copy) (hLive : LiveTokenState24 initial) (hInitOwn : initial.copied_owner = token) :
    ∃ sPre sPost : State, ¬ SplR4_NonPoolSplTokenCustody24 pool token system incinerator sv initial sPre sPost := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let sysAcc : Copy := ⟨system, 0#u64, emptyVec⟩
  let sPre : State := fun k => if k = sv.vaultKey then initial else sysAcc
  let sPost : State := fun _ => sysAcc
  refine ⟨sPre, sPost, ?_⟩
  intro hR4
  have hShape : SplVaultShape24 pool token system sv initial sPre := by
    refine ⟨by simp [sPre, hInitOwn], by simp [sPre], by simp [sPre, hLive], ?_⟩
    by_cases hEq : sv.authorityKey = sv.vaultKey
    · simp only [sPre, hEq, ↓reduceIte]
      refine ⟨.inr (.inr hInitOwn), fun _ => ?_⟩
      have h165 := hLive.1; omega
    · simp only [sPre, hEq, ↓reduceIte, sysAcc]
      refine ⟨.inl rfl, fun hTok => False.elim (hVal.1 hTok)⟩
  have hPost := (hR4 hVal hShape).1.1
  exact hVal.1 hPost

/-- Parametric satisfiability and refutability of the adopted (23 Dec 2026) `ASQ2` verifier-CPI
specialisation `Asq2VerifierCpiParam24`. -/
theorem asq2_verifier_cpi_sat_and_refutable
    (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (vpk : PK)
    (retVec : alloc.vec.Vec U8)
    (hCall : TerminalVerifierCpiCall24 a data layout ix infos)
    (hDeref : alloc.vec.Vec.deref retVec = ret) :
    (∃ invRet adapterFn setRet,
      Asq2VerifierCpiParam24 invRet adapterFn setRet a layout data ret) ∧
    (∃ invRet adapterFn setRet,
      ¬ Asq2VerifierCpiParam24 invRet adapterFn setRet a layout data ret) := by
  constructor
  · refine ⟨fun _ _ => .ok (.Ok none),
      fun _ _ _ => .ok (.Err .InvalidAccountData),
      fun _ => .ok (), ?_⟩
    intro _ _ _ _ _ hInv _
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hInv)
    cases hEq
  · refine ⟨fun _ _ => .ok (.Ok (some (vpk, retVec))),
      fun _ _ _ => .ok (.Err .InvalidAccountData),
      fun _ => .ok (), ?_⟩
    intro hRow
    obtain ⟨_, _, _, _, _, _, _, hAdapt, _, _⟩ := hRow ix infos vpk retVec hCall rfl hDeref
    have hEq := Result.ok_injective hAdapt
    cases hEq

/-- Satisfiability and refutability of the adopted (23 Dec 2026) non-Pool new-account zero-data row
`NonPoolNoPoolOwnedForgeRow24`. -/
theorem nonpool_no_forge_sat_and_refutable (p sys k : PK) (hNe : sys ≠ p) :
    (∃ sPre sPost : State, NonPoolNoPoolOwnedForgeRow24 p sPre sPost) ∧
    (∃ sPre sPost : State, ¬ NonPoolNoPoolOwnedForgeRow24 p sPre sPost) := by
  let emptyVec : alloc.vec.Vec U8 := alloc.vec.Vec.from [] (by simp)
  let forgedVec : alloc.vec.Vec U8 :=
    alloc.vec.Vec.from [65#u8] (by
      have h := (Array.to_slice (Array.make 1#usize [65#u8])).property
      simpa [Array.val_to_slice, Array.make_val] using h)
  let s0 : State := fun _ => ⟨sys, 0#u64, emptyVec⟩
  let s1 : State := fun _ => ⟨p, 0#u64, forgedVec⟩
  refine ⟨⟨s0, s0, fun _ _ hOwn => False.elim (hNe hOwn)⟩, ⟨s0, s1, fun hRow => ?_⟩⟩
  have hMem : (65#u8 : U8) ∈ (s1 k).copied_data.val := by
    simp [s1, forgedVec, alloc.vec.Vec.from_val]
  have hZero := hRow k hNe rfl 65#u8 hMem
  exact (by decide : (65#u8 : U8) ≠ 0#u8) hZero

/-- Satisfiability and refutability of the adopted (23 Dec 2026) non-Pool SPL Mint decimals row
`NonPoolSplMintDecimalsRow24`. -/
theorem nonpool_spl_mint_decimals_sat_and_refutable (token : PK) (sv : SplVaultSpec24) :
    (∃ sPre sPost : State, NonPoolSplMintDecimalsRow24 token sv sPre sPost) ∧
    (∃ sPre sPost : State, ¬ NonPoolSplMintDecimalsRow24 token sv sPre sPost) := by
  let mkMint (dec : U8) : alloc.vec.Vec U8 :=
    alloc.vec.Vec.from
      (List.replicate 44 0#u8 ++ [dec, 1#u8] ++ List.replicate 36 0#u8)
      (by
        have h := (Array.to_slice (Array.repeat 82#usize 0#u8)).property
        simpa [Array.val_to_slice] using h)
  let s0 : State := fun _ => ⟨token, 0#u64, mkMint sv.decimals⟩
  let badDec : U8 := if sv.decimals = 0#u8 then 1#u8 else 0#u8
  let s1 : State := fun _ => ⟨token, 0#u64, mkMint badDec⟩
  refine ⟨⟨s0, s0, fun h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩⟩, ⟨s0, s1, fun hRow => ?_⟩⟩
  have hLen0 : (s0 sv.mintKey).copied_data.val.length = 82 := by
    simp [s0, mkMint, alloc.vec.Vec.from_val]
  have hInit0 : (s0 sv.mintKey).copied_data.val[45]? = some 1#u8 := by
    simp [s0, mkMint, alloc.vec.Vec.from_val]
  have hDec0 : (s0 sv.mintKey).copied_data.val[44]? = some sv.decimals := by
    simp [s0, mkMint, alloc.vec.Vec.from_val]
  have hDec1 := (hRow rfl hLen0 hInit0 hDec0).2.2.2
  have hBad1 : (s1 sv.mintKey).copied_data.val[44]? = some badDec := by
    simp [s1, mkMint, alloc.vec.Vec.from_val]
  have hEq : badDec = sv.decimals := Option.some.inj (hBad1.symm.trans hDec1)
  by_cases h0 : sv.decimals = 0#u8
  · simp [badDec, h0] at hEq
  · simp [badDec, h0] at hEq
    exact h0 hEq.symm

#print axioms terminalVerifierCpiCall24_unique
#print axioms terminalVerifierCpiReturn24_iff_exists_call
#print axioms asq2_return_data_attribution
#print axioms dispatchLinkW24_of_asq2VerifierCpiRow24
#print axioms initSplVaultCpiCall24_unique
#print axioms depositSplCpiCall24_of_settle
#print axioms terminalVerifierCpiReturn24_iff_exists_infos
#print axioms terminalVerifierCpiInfos24_unique
#print axioms spl_r2_preserves_shape_and_cash
#print axioms spl_r2_preserves_mint_decimals
#print axioms nonPoolSplMintDecimals_preserves
#print axioms readonly_cpi_preserves_spl_and_cash
#print axioms write_preserves_spl_shape
#print axioms page_write_preserves_spl_shape
#print axioms page_write_preserves_mint_decimals
#print axioms deposit_page_write_24_appendOne_hi_gt82
#print axioms terminal_page_write_24_appendOne_hi_gt82
#print axioms native_processAtW24_preserves_owner
#print axioms processAtPhysicalW24_to_processAtW24
#print axioms processAtPhysicalW24_preserves_invariant
#print axioms atom_preserves_native_vault
#print axioms physical_custody_w24
#print axioms native_sol_physical_custody_w24
#print axioms legacy_spl_physical_custody_w24
#print axioms duplicate_nullifier_rejected_by_process_instruction
#print axioms duplicate_nullifier_rejected_by_processAtW24
#print axioms spl_rows_jointly_satisfiable
#print axioms spl_r2_refutable
#print axioms spl_r4_refutable
#print axioms asq2_verifier_cpi_sat_and_refutable
#print axioms nonpool_no_forge_sat_and_refutable
#print axioms nonpool_spl_mint_decimals_sat_and_refutable

end V2.Funds11
