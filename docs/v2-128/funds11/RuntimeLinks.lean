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
  (owner-adopted 21 Dec 2026).

One V2-specific specialisation (`ProposedAsq2VerifierCpiRow24`, specialising V1's
13 Dec `CpiReturnDataAttributionRow` + `AgaveExecutesPoolEntrypointRow` to V2
`r1_pool_adapter_w24.process_w24` on `ASQ2` `invoke_for_return_data_v1`) is
explicitly marked **PROPOSED** with parametric satisfiability and refutability
witnesses; it is never treated as adopted and is not used inside
`PhysicalHistoryW24` (which takes `DispatchLinkW24` directly).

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
open AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds2.MarkerUniqueness24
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
    (initial : Copy) (sPre sPost : State) : Prop where
  preservesShape :
    SplVaultShape24 pool token system sv initial sPre →
    SplVaultShape24 pool token system sv initial sPost
  unsignedNonDebiting :
    ∀ (infos : Slice AI),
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

/-- **ADOPTED (owner, 11/14 Dec 2026) — V1 non-writable CPI frame (`UnseededWritableRow` /
`rows.frame`)**: any account `k` not passed as a writable account in CPI `infos` is unchanged
by the CPI (covers read-only `ASQ2` verifier CPI `invoke_for_return_data_v1` and System CPIs
that do not touch the tracked vault). -/
def UnseededWritableFrameRow24 (infos : Slice AI) (sPre sPost : State) : Prop :=
  ∀ k : PK, (∀ a ∈ infos.val, a.key = k → a.is_writable = false) → sPost k = sPre k

/-! ## 3. Proposed-Only V2 Specialisation (Explicitly Marked PROPOSED, Never Adopted) -/

/-- Parametric form of `ProposedAsq2VerifierCpiRow24` for satisfiability and refutability. -/
def ProposedAsq2VerifierCpiParam24
    (invRet : solana_instruction.Instruction → Slice AI →
      Result (core.result.Result (Option (PK × alloc.vec.Vec U8)) solana_program_error.ProgramError))
    (adapterFn : PK → Slice AspisV2.solana_account_info.AccountInfo → Bytes →
      Result (core.result.Result (alloc.vec.Vec U8) AspisV2.solana_program_error.ProgramError))
    (setRet : Bytes → Result Unit)
    (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  ∀ ix infos vpk retVec,
    invRet ix infos = .ok (.Ok (some (vpk, retVec))) →
    alloc.vec.Vec.deref retVec = ret →
    ∃ verifier accounts vec,
      Slice.index_usize a layout.verifier_index = .ok verifier ∧
      verifier.key = vpk ∧
      Forwarded a layout accounts ∧
      adapterFn verifier.key accounts data = .ok (.Ok vec) ∧
      setRet (alloc.vec.Vec.deref vec) = .ok () ∧
      alloc.vec.Vec.deref vec = ret

/-- **PROPOSED ONLY (NOT ADOPTED) — V2 `ASQ2` specialisation of V1 13 Dec
`CpiReturnDataAttributionRow` + `AgaveExecutesPoolEntrypointRow`**:
maps a succeeding `account_write::invoke_for_return_data_v1` inside `ASQ2` to the pinned
V2 verifier adapter `AspisV2.r1_pool_adapter_w24.process_w24` and `AspisV2.set_return_data_v1`
on the seven forwarded read-only accounts (`Forwarded`).
Note: `PhysicalHistoryW24` and all soundness theorems use `DispatchLinkW24` directly and do NOT
assume this proposed row as adopted. -/
def ProposedAsq2VerifierCpiRow24 (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  ProposedAsq2VerifierCpiParam24
    account_write.invoke_for_return_data_v1
    AspisV2.r1_pool_adapter_w24.process_w24
    AspisV2.set_return_data_v1
    a layout data ret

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

/-- Under `UnseededWritableFrameRow24` (V1 11/14 Dec), a read-only CPI (such as `ASQ2`'s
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

/-! ## 5. Physical History with Interleaved Non-Pool Roots (Native SOL & Legacy SPL) -/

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
  | .spl token system _ sv initial, st => SplVaultShape24 p token system sv initial st

def VaultCustodySpec.valid {p : PK} : VaultCustodySpec p → Prop
  | .native _ => True
  | .spl token system incinerator sv _ => SplVaultSpecValid24 p token system incinerator sv

/-- Physical execution history extending `V2.Funds10.HistoryW24` with:
1. Committed Pool roots (`AS2I`, `AS2D`, `AS2C`, `ASQ2`) preserving the vault custody invariant;
2. Arbitrary interleaved committed **non-Pool roots** governed by owner-adopted
   `AtomPoolOwnerWriteRow24` (8 Dec 2026) and `SPL-R4` `SplR4_NonPoolSplTokenCustody24`
   (20 Dec 2026);
3. Agave fee preprocessing (`PreprocessFeePayerOwnerRow24`, 13/14 Dec 2026);
4. Failed-transaction rollbacks (`FailedTransactionRollbackRow24`, 18 Nov 2026). -/
inductive PhysicalHistoryW24 (p sys : PK) (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    State → State → List Event → Prop where
  | nil (s) : PhysicalHistoryW24 p sys spec cb cl s s []
  | poolRoot {s t u e es} :
      processAtW24 p spec.toVault cb cl s t e →
      (spec.invariant s → spec.invariant t) →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u (e :: es)
  | nonPool {s t u es} :
      AtomPoolOwnerWriteRow24 p s t →
      (match spec with
       | .native _ => True
       | .spl token system incinerator sv initial =>
           SplR4_NonPoolSplTokenCustody24 p token system incinerator sv initial s t) →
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
  | @poolRoot s mid u e es hStep hPres _ ih =>
    have hLoc := processAtW24_sound sdk hStep
    have hTail := ih (hPres hInv0)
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
  | @nonPool s mid u es hAtom hNonPool _ ih =>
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
      have ⟨hInvMid, hBalLe⟩ := hNonPool hValid hInv0
      have hTail := ih hInvMid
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
      have ⟨hInvMid, hCashEq⟩ := owner_data_eq_preserves_spl hRow.1 hRow.2.1 hInv0
      have hTail := ih hInvMid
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
(all four width-24 Pool instructions, interleaved non-Pool roots under `SPL-R4`, fee
preprocessing, and failed-transaction rollbacks), preserving `SplVaultShape24` inductively
and requiring strictly owner-adopted runtime rows (`SPL-R1`..`SPL-R5`, V1 rows, `AS2D` 21 Dec). -/
theorem legacy_spl_physical_custody_w24 {p sys token incinerator cb rb cl sv initial s t es}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (hValid : SplVaultSpecValid24 p token sys incinerator sv)
    (hShape0 : SplVaultShape24 p token sys sv initial s)
    (run : PhysicalHistoryW24 p sys (.spl token sys incinerator sv initial) cb cl s t es) :
    PhysicalFundsW24 p (.spl token sys incinerator sv initial) s t es ∧
    (cash ⟨sv.vaultKey, false⟩ t < cash ⟨sv.vaultKey, false⟩ s →
      ∃ q ∈ logOf es, 0 < paid q.withdrawal + paid q.fee ∧ AcceptedW24 p q) := by
  have hF := physical_custody_w24 (spec := .spl token sys incinerator sv initial) sdk hValid hShape0 run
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

/-- Every `V2.Funds10.HistoryW24` embeds directly into `PhysicalHistoryW24` whenever every
Pool root preserves the vault custody invariant. -/
theorem physicalHistoryW24_of_historyW24 {p sys cb cl s t es} {spec : VaultCustodySpec p}
    (hRun : HistoryW24 p sys spec.toVault cb cl s t es)
    (hInvSteps : ∀ s' t' e', processAtW24 p spec.toVault cb cl s' t' e' →
      spec.invariant s' → spec.invariant t') :
    PhysicalHistoryW24 p sys spec cb cl s t es := by
  induction hRun with
  | nil s => exact .nil s
  | root hStep _ ih => exact .poolRoot hStep (hInvSteps _ _ _ hStep) ih
  | fees hRow hNv _ ih => exact .fees hRow hNv ih
  | rollback hRow hNv _ ih => exact .rollback hRow hNv ih

/-! ## 6. Joint Satisfiability and Refutability Witnesses for All SPL and Proposed Rows -/

/-- Unconditional joint satisfiability of `SPL-R2`, `SPL-R3`, `SPL-R4`, `SPL-R5`, and
`UnseededWritableFrameRow24` on an arbitrary state `s`. -/
theorem spl_rows_jointly_satisfiable (pool token system incinerator : PK)
    (sv : SplVaultSpec24) (initial : Copy) (s : State) :
    SplR2_TokenCpiOwnerWrite24 pool token system s s ∧
    SplR3_TokenProgramPoolCpi24 pool token system sv initial s s ∧
    SplR4_NonPoolSplTokenCustody24 pool token system incinerator sv initial s s ∧
    SplR5_RootPdaNonSigner24 pool token system incinerator sv (Slice.from [] (by decide)) ∧
    UnseededWritableFrameRow24 (Slice.from [] (by decide)) s s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _; exact ⟨fun _ h => ⟨h, rfl⟩, fun _ h => h⟩
  · exact ⟨fun h => h, fun _ _ _ => le_rfl⟩
  · intro _ h; exact ⟨h, le_rfl⟩
  · intro _ a ha; cases ha
  · intro _ _; rfl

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

/-- Parametric satisfiability and refutability of the **PROPOSED** `ASQ2` verifier-CPI
specialisation `ProposedAsq2VerifierCpiParam24`. -/
theorem proposed_asq2_verifier_cpi_sat_and_refutable
    (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes)
    (ix : solana_instruction.Instruction) (infos : Slice AI) (vpk : PK)
    (retVec : alloc.vec.Vec U8) (hDeref : alloc.vec.Vec.deref retVec = ret) :
    (∃ invRet adapterFn setRet,
      ProposedAsq2VerifierCpiParam24 invRet adapterFn setRet a layout data ret) ∧
    (∃ invRet adapterFn setRet,
      ¬ ProposedAsq2VerifierCpiParam24 invRet adapterFn setRet a layout data ret) := by
  constructor
  · refine ⟨fun _ _ => .ok (.Ok none),
      fun _ _ _ => .ok (.Err .InvalidAccountData),
      fun _ => .ok (), ?_⟩
    intro _ _ _ _ hInv _
    have hEq := core.result.Result.Ok.inj (Result.ok_injective hInv)
    cases hEq
  · refine ⟨fun _ _ => .ok (.Ok (some (vpk, retVec))),
      fun _ _ _ => .ok (.Err .InvalidAccountData),
      fun _ => .ok (), ?_⟩
    intro hRow
    obtain ⟨_, _, _, _, _, _, hAdapt, _, _⟩ := hRow ix infos vpk retVec rfl hDeref
    have hEq := Result.ok_injective hAdapt
    cases hEq

#print axioms spl_r2_preserves_shape_and_cash
#print axioms readonly_cpi_preserves_spl_and_cash
#print axioms write_preserves_spl_shape
#print axioms atom_preserves_native_vault
#print axioms physical_custody_w24
#print axioms native_sol_physical_custody_w24
#print axioms legacy_spl_physical_custody_w24
#print axioms physicalHistoryW24_of_historyW24
#print axioms spl_rows_jointly_satisfiable
#print axioms spl_r2_refutable
#print axioms spl_r4_refutable
#print axioms proposed_asq2_verifier_cpi_sat_and_refutable

end V2.Funds11
