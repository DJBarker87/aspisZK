import compose6.Withdrawal

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace V2.Compose.Realisability
open Aeneas Aeneas.Std
open V2.Compose.Step3 V2.Compose.Step3.Capture V2.Compose.Step3.Linked.Withdrawal
open V2.Funds5 V2.Funds5P V2.Funds10.Sample V2.Refine.Fwd8

/-! # Concrete Joint Realisability Model for Opaque Carriers and External Rows

In `AspisV2/TypesExternal.lean`, `AspisV2Pool/TypesExternal.lean`, and the two
`FunsExternal.lean` files, the SDK carriers (`Pubkey`, `Rc`, `RefCell`, `Ref`,
`Rent`, `Hash`, `Utf8Error`) and external syscalls/library operations are
declared as opaque Lean `axiom`s. Because `jointWithdrawalClosed` quantifies
over those opaque carriers and assumes owner-adopted runtime rows together with
witness-only liveness rows, we prove here that all such assumptions are jointly
consistent by exhibiting ONE concrete Lean interpretation (`concreteModel`) of
every opaque type and external operation in which:

1. All 19 account borrow handles (`Handles`) project to the recorded real-ELF
   snapshot bytes and lamports;
2. All 8 owner-adopted rows of `AdoptedV1SdkRows24` hold;
3. All 10 cross-crate agreement rows of `JointExternalAgreement24` hold;
4. `VerifierAllocations` holds at all three reservation sizes (`120`, `64`, `60`);
5. `SHA (extendLog poolContinuation)` holds simultaneously with `CarrierHash`,
   `SeedHash`, and `digestRow` under ONE deterministic `hashv`;
6. All 9 distinct PDA derivations (`create_program_address`), `find_program_address`,
   and `create_with_seed` hold simultaneously under ONE deterministic PDA oracle;
7. All witness-only liveness rows (`stackHeight`, `clearReturnData`, `sysvar`,
   `Environment`, `TokenCalls`, `PageCalls`, `Creation`, `VerifierLiveness`,
   `RegistryAuthCalls`, `SplWitness`, `CpiWitness`, `Operations`) hold
   simultaneously, including the two distinct SPL `TransferChecked` calls.
-/

/-- Parametric account record matching `solana_account_info.AccountInfo`. -/
structure MAccountInfo (PK : Type) (RC : Type → Type) (Cell : Type → Type) where
  key : PK
  lamports : RC (Cell U64)
  data : RC (Cell (Slice U8))
  owner : PK
  rent_epoch : U64
  is_signer : Bool
  is_writable : Bool
  executable : Bool

/-- Parametric instruction metadata matching `solana_instruction.account_meta.AccountMeta`. -/
structure MAccountMeta (PK : Type) where
  pubkey : PK
  is_signer : Bool
  is_writable : Bool

/-- Parametric instruction matching `solana_instruction.Instruction`. -/
structure MInstruction (PK : Type) where
  program_id : PK
  accounts : alloc.vec.Vec (MAccountMeta PK)
  data : alloc.vec.Vec U8

/-- Parametric account copy matching `account_write.AccountCopyV1`. -/
structure MAccountCopy (PK : Type) where
  copied_owner : PK
  copied_lamports : U64
  copied_data : alloc.vec.Vec U8

/-- Parametric external runtime interface covering every opaque type and
external operation referenced by `jointWithdrawalClosed` across both
`AspisV2Pool` and `AspisV2`. -/
structure ExternalRuntime where
  -- Opaque carriers
  PK : Type
  RC : Type → Type
  Cell : Type → Type
  RefT : Type → Type
  RentT : Type
  HashT : Type
  Utf8Err : Type
  -- Borrow projection maps (`PoolCellBytes24`, `PoolRefBytes24`, `PoolCellLamports24`)
  cb : RC (Cell (Slice U8)) → Slice U8
  rb : RefT (Slice U8) → Slice U8
  cl : RC (Cell U64) → U64
  -- Concrete 19-slot borrow handles (`Handles`)
  hData : Slot → RC (Cell (Slice U8))
  hCoins : Slot → RC (Cell U64)
  -- Shared / Pool & Verifier SDK operations
  pkEqP : PK → PK → Result Bool
  pkEqV : PK → PK → Result Bool
  pkToBytesP : PK → Result B32
  pkToBytesV : PK → Result B32
  pkFromArrP : B32 → Result PK
  pkFromArrV : B32 → Result PK
  pkAsRefP : PK → Result (Slice U8)
  pkAsRefV : PK → Result (Slice U8)
  tryBorrowP : MAccountInfo PK RC Cell →
    Result (core.result.Result (RefT (Slice U8)) Unit × (core.result.Result (RefT (Slice U8)) Unit → Unit))
  tryBorrowV : MAccountInfo PK RC Cell →
    Result (core.result.Result (RefT (Slice U8)) Unit × (core.result.Result (RefT (Slice U8)) Unit → Unit))
  derefP : RefT (Slice U8) → Result (Slice U8)
  derefV : RefT (Slice U8) → Result (Slice U8)
  dataLen : MAccountInfo PK RC Cell → Result Usize
  tryDataLen : MAccountInfo PK RC Cell → Result (core.result.Result Usize Unit)
  lamports : MAccountInfo PK RC Cell → Result U64
  dataIsEmpty : MAccountInfo PK RC Cell → Result Bool
  aiClone : MAccountInfo PK RC Cell →
    Result (MAccountInfo PK RC Cell × (MAccountInfo PK RC Cell → Unit))
  -- Program IDs & syscalls
  systemId : Result PK
  nativeLoaderId : Result PK
  bpfLoaderUpgrP : Result PK
  bpfLoaderUpgrV : Result PK
  bpfLoaderId : Result PK
  sysvarIxId : Result PK
  legacyTokenId : Result PK
  poolProgIdV : Result B32
  regProgIdV : Result B32
  stackHeight : Result Usize
  txLevelHeight : Result Usize
  setReturnP : Slice U8 → Result Unit
  setReturnV : Slice U8 → Result Unit
  clockGetP : Result (core.result.Result AspisV2Pool.solana_clock.Clock Unit)
  clockGetV : Result (core.result.Result AspisV2.solana_clock.Clock Unit)
  rentGet : Result (core.result.Result RentT Unit)
  rentMinBal : RentT → Usize → Result U64
  rentIsExempt : RentT → U64 → Usize → Result Bool
  -- SHA-256 & UTF-8
  hashvP : Slice (Slice U8) → Result HashT
  hashvV : Slice (Slice U8) → Result HashT
  hashToBytesP : HashT → Result B32
  hashToBytesV : HashT → Result B32
  fromUtf8P : Slice U8 → Result (core.result.Result Str Utf8Err)
  fromUtf8V : Slice U8 → Result (core.result.Result Str Utf8Err)
  -- PDAs & seeds
  createPdaP : Slice (Slice U8) → PK → Result (core.result.Result PK Unit)
  createPdaV : Slice (Slice U8) → PK → Result (core.result.Result PK Unit)
  findPda : Slice (Slice U8) → PK → Result (PK × U8)
  createWithSeed : PK → Str → PK → Result (core.result.Result PK Unit)
  -- Instruction constructors, CPI, account writes, verifier allocations
  metaNew : PK → Bool → Result (MAccountMeta PK)
  metaReadonly : PK → Bool → Result (MAccountMeta PK)
  createAcctWithSeedIx : PK → PK → PK → Str → U64 → U64 → PK → Result (MInstruction PK)
  invokeSignedCopy1 : MInstruction PK → Slice (MAccountInfo PK RC Cell) →
    Slice (Slice (Slice U8)) → Usize → Result (core.result.Result (MAccountCopy PK) Unit)
  invokeSignedCopy2 : MInstruction PK → Slice (MAccountInfo PK RC Cell) →
    Slice (Slice (Slice U8)) → Usize → Usize →
    Result (core.result.Result (MAccountCopy PK × MAccountCopy PK) Unit)
  invokeForReturn : MInstruction PK → Slice (MAccountInfo PK RC Cell) →
    Result (core.result.Result (Option (PK × alloc.vec.Vec U8)) Unit)
  writeAcctData : MAccountInfo PK RC Cell → Usize → Usize → Slice U8 →
    Result (core.result.Result Unit Unit)
  tryReserveExact : Usize → Result (core.result.Result Unit Unit)

namespace ExternalRuntime

/-- Canonical key mapping induced by a total `pkFromArrP`. -/
def mInfo (M : ExternalRuntime) (pkOf : B32 → M.PK) (i : Slot) :
    MAccountInfo M.PK M.RC M.Cell :=
  ⟨pkOf (address i), M.hCoins i, M.hData i, pkOf (owner i),
    rentEpoch i, signer i, writable i, executable i⟩

def mReadonly (M : ExternalRuntime) (pkOf : B32 → M.PK) (i : Slot) :
    MAccountInfo M.PK M.RC M.Cell :=
  ⟨pkOf (address i), M.hCoins i, M.hData i, pkOf (owner i),
    rentEpoch i, false, false, executable i⟩

/-- Parametric conjunction of ALL owner-adopted runtime rows, `Handles`,
`JointExternalAgreement24`, `VerifierAllocations`, `SHA (extendLog poolContinuation)`,
and ALL witness-only liveness rows required by `jointWithdrawalClosed`. -/
structure JointObligations (M : ExternalRuntime) (pkOf : B32 → M.PK)
    (clk : AspisV2Pool.solana_clock.Clock) (rent : M.RentT) (seed : Str) : Prop where
  -- (A) Handles projections
  handlesBytes : ∀ i : Slot, M.cb (M.hData i) = contents i
  handlesCoins : ∀ i : Slot, M.cl (M.hCoins i) = amount i
  -- (B) Owner-adopted SDK rows (`AdoptedV1SdkRows24`)
  systemIdOk : M.systemId = .ok (pkOf (address 6))
  poolNeSys : pkOf program ≠ pkOf (address 6)
  pubkeyEq : ∀ a b, ∃ r : Bool, M.pkEqP a b = .ok r ∧ (r = true ↔ a = b)
  pubkeyBytesLeft : ∀ k, ∃ bs : B32, M.pkToBytesP k = .ok bs ∧ M.pkFromArrP bs = .ok k
  pubkeyBytesRight : ∀ bs : B32, M.pkFromArrP bs = .ok (pkOf bs) ∧ M.pkToBytesP (pkOf bs) = .ok bs
  borrowCarried1 : ∀ a r back, M.tryBorrowP a = .ok (.Ok r, back) → M.rb r = M.cb a.data
  borrowCarried2 : ∀ r s, M.derefP r = .ok s → s = M.rb r
  borrowCarried3 : ∀ a n, M.dataLen a = .ok n → n.val = (M.cb a.data).val.length
  lamportsCarried : ∀ a l, M.lamports a = .ok l → l = M.cl a.lamports
  dataIsEmptyRow : ∀ a b, M.dataIsEmpty a = .ok b → (b = true ↔ (M.cb a.data).val.length = 0)
  accountCloneRow : ∀ a a' back, M.aiClone a = .ok (a', back) → a' = a
  -- (C) Cross-crate agreement (`JointExternalAgreement24`)
  agreeBorrow : ∀ a, M.tryBorrowP a = M.tryBorrowV a
  agreeDeref : ∀ r, M.derefP r = M.derefV r
  agreeUtf8 : ∀ s, M.fromUtf8P s = M.fromUtf8V s
  agreeHashBytes : ∀ h, M.hashToBytesP h = M.hashToBytesV h
  agreeSetRet : ∀ s, M.setReturnP s = M.setReturnV s
  agreePkEq : ∀ a b, M.pkEqP a b = M.pkEqV a b
  agreePkAsRef : ∀ k, M.pkAsRefP k = M.pkAsRefV k
  agreePkFromArr : ∀ b, M.pkFromArrP b = M.pkFromArrV b
  agreePkToBytes : ∀ k, M.pkToBytesP k = M.pkToBytesV k
  agreeLoaderUpgr : M.bpfLoaderUpgrP = M.bpfLoaderUpgrV
  agreeHashv : ∀ s, M.hashvP s = M.hashvV s
  -- (D) Verifier allocations (`VerifierAllocations`)
  allocs : ∀ n : Usize, n.val ∈ [120, 64, 60] → M.tryReserveExact n = .ok (.Ok ())
  -- (E) SHA-256 contract (`SHA (extendLog poolContinuation)`) covering all 1,263
  --     verifier queries AND CarrierHash, SeedHash, and digestRow simultaneously
  shaSpec : ∀ parts, (do let d ← M.hashvV parts; M.hashToBytesV d) =
    .ok (extendLog poolContinuation (V2.Refine.keyBytes parts))
  carrierHash : ∃ d, M.hashvP carrierParts = .ok d ∧ M.hashToBytesP d = .ok Capture.payment.delivery_digest
  seedHash : ∃ d, M.hashvP seedParts = .ok d ∧ M.hashToBytesP d = .ok seedDigest
  bindingHash : ∃ d, M.hashvP bindingParts = .ok d ∧ M.hashToBytesP d = .ok binding
  -- (F) Witness-only liveness rows (16 Dec rule): stack, return clear, sysvars, IDs
  stackOk : M.stackHeight = .ok 1#usize ∧ M.txLevelHeight = .ok 1#usize
  clearRetOk : M.setReturnP (Array.to_slice (Std.Array.empty U8)) = .ok ()
  publishRetOk : M.setReturnP response.to_slice = .ok ()
  verRetOk : M.setReturnV response.to_slice = .ok ()
  clockP : M.clockGetP = .ok (.Ok clk)
  clockV : M.clockGetV = .ok (.Ok (verifierClock clk))
  rentOk : M.rentGet = .ok (.Ok rent)
  rentMin48 : M.rentMinBal rent 48#usize = .ok 1224960#u64
  rentExempt48 : M.rentIsExempt rent 1224960#u64 48#usize = .ok true
  nativeOk : M.nativeLoaderId = .ok (pkOf (owner 6))
  loaderOk : M.bpfLoaderUpgrP = .ok (pkOf (owner 9))
  otherLoaderOk : ∃ k, M.bpfLoaderId = .ok k
  ixSysvarOk : M.sysvarIxId = .ok (pkOf (address 18))
  tokenProgOk : M.legacyTokenId = .ok (pkOf pk_token)
  poolProgVOk : M.poolProgIdV = .ok program
  regProgVOk : M.regProgIdV = .ok (owner 7)
  -- (G) Account reads, lengths, empty checks, lamports, clones
  readAll : ∀ i : Slot, ∃ r back, M.tryBorrowP (M.mInfo pkOf i) = .ok (.Ok r, back) ∧
    M.derefP r = .ok (contents i)
  readVer : ∀ i ∈ ([0, 1, 2, 7, 8, 10] : List Slot),
    ∃ r back, M.tryBorrowV (M.mReadonly pkOf i) = .ok (.Ok r, back) ∧
      M.derefV r = .ok (contents i)
  len17P : M.dataLen (M.mInfo pkOf 17) = .ok 1768#usize
  len17V : M.tryDataLen (M.mReadonly pkOf 17) = .ok (.Ok 1768#usize)
  empty4 : M.dataIsEmpty (M.mInfo pkOf 4) = .ok true
  lamports4 : M.lamports (M.mInfo pkOf 4) = .ok 0#u64
  empty14 : M.dataIsEmpty (M.mInfo pkOf 14) = .ok true
  cloneAll : ∀ i : Slot, ∃ back, M.aiClone (M.mInfo pkOf i) = .ok (M.mInfo pkOf i, back)
  asRefKeys : ∀ b : B32, M.pkAsRefP (pkOf b) = .ok b.to_slice
  -- (H) All 9 PDA derivations (both Pool and Verifier), find_program_address, create_with_seed
  pdaMasterP : M.createPdaP seeds0 (pkOf program) = .ok (.Ok (pkOf (address 0)))
  pdaCheckpointP : M.createPdaP seeds1 (pkOf program) = .ok (.Ok (pkOf (address 1)))
  pdaLaneP : M.createPdaP seeds2 (pkOf program) = .ok (.Ok (pkOf (address 2)))
  pdaPageP : M.createPdaP pageSeeds (pkOf program) = .ok (.Ok (pkOf (address 3)))
  pdaVaultP : M.createPdaP vaultSeeds (pkOf program) = .ok (.Ok (pkOf (address 12)))
  pdaRegP : M.createPdaP pRegSeeds (pkOf (owner 7)) = .ok (.Ok (pkOf (address 7)))
  pdaRegPdP : M.createPdaP pRegPdSeeds (pkOf (owner 9)) = .ok (.Ok (pkOf Codec.r184))
  pdaEntP : M.createPdaP pEntrySeeds (pkOf (owner 7)) = .ok (.Ok (pkOf (address 8)))
  pdaVerPdP : M.createPdaP pVerPdSeeds (pkOf (owner 9)) = .ok (.Ok (pkOf Codec.e168))
  pdaMasterV : M.createPdaV vSeeds0 (pkOf program) = .ok (.Ok (pkOf (address 0)))
  pdaCheckpointV : M.createPdaV vSeeds1 (pkOf program) = .ok (.Ok (pkOf (address 1)))
  pdaLaneV : M.createPdaV laneSeeds (pkOf program) = .ok (.Ok (pkOf (address 2)))
  pdaRegV : M.createPdaV vRegSeeds (pkOf (owner 7)) = .ok (.Ok (pkOf (address 7)))
  pdaRegPdV : M.createPdaV vRegPdSeeds (pkOf (owner 9)) = .ok (.Ok (pkOf Codec.r184))
  pdaEntV : M.createPdaV vEntrySeeds (pkOf (owner 7)) = .ok (.Ok (pkOf (address 8)))
  pdaVerPdV : M.createPdaV vVerPdSeeds (pkOf (owner 9)) = .ok (.Ok (pkOf Codec.e168))
  findAuth : M.findPda authSeeds (pkOf program) = .ok (pkOf (address 14), 254#u8)
  utf8Seed : M.fromUtf8P markerSeed.to_slice = .ok (.Ok seed)
  withSeed4 : M.createWithSeed (pkOf (address 0)) seed (pkOf program) = .ok (.Ok (pkOf (address 4)))
  -- (I) Instruction builders, CPIs (marker, two distinct SPL transfers, verifier), and 4 writes
  metaNewOk : ∀ k b, M.metaNew k b = .ok ⟨k, b, true⟩
  metaRoOk : ∀ k b, M.metaReadonly k b = .ok ⟨k, b, false⟩
  createIxOk : ∃ ix, M.createAcctWithSeedIx (pkOf (address 5)) (pkOf (address 4))
    (pkOf (address 0)) seed 1224960#u64 48#u64 (pkOf program) = .ok ix ∧
    M.invokeSignedCopy1 ix
      (Array.make 4#usize [M.mInfo pkOf 5, M.mInfo pkOf 4, M.mInfo pkOf 0, M.mInfo pkOf 6]).to_slice
      (Array.make 1#usize [seeds0]).to_slice 1#usize =
      .ok (.Ok ⟨pkOf program, 1224960#u64, alloc.slice.Slice.into_vec (zeroData 48#usize)⟩)
  splTwoTransfers :
    let ix1 : MInstruction M.PK :=
      ⟨pkOf pk_token, alloc.slice.Slice.into_vec (Array.make 4#usize
        [⟨pkOf pk_vault, false, true⟩, ⟨pkOf pk_mint, false, false⟩,
         ⟨pkOf pk_dest, false, true⟩, ⟨pkOf pk_authority, true, false⟩]).to_slice,
        alloc.slice.Slice.into_vec (Array.make 10#usize
          [12#u8, 160#u8, 208#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8]).to_slice⟩
    let ix2 : MInstruction M.PK :=
      ⟨pkOf pk_token, alloc.slice.Slice.into_vec (Array.make 4#usize
        [⟨pkOf pk_vault, false, true⟩, ⟨pkOf pk_mint, false, false⟩,
         ⟨pkOf pk_payout, false, true⟩, ⟨pkOf pk_authority, true, false⟩]).to_slice,
        alloc.slice.Slice.into_vec (Array.make 10#usize
          [12#u8, 136#u8, 144#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8]).to_slice⟩
    let leg1 := (Array.make 5#usize [M.mInfo pkOf 12, M.mInfo pkOf 11, M.mInfo pkOf 13,
      M.mInfo pkOf 14, M.mInfo pkOf 15]).to_slice
    let leg2 := (Array.make 5#usize [M.mInfo pkOf 12, M.mInfo pkOf 11, M.mInfo pkOf 16,
      M.mInfo pkOf 14, M.mInfo pkOf 15]).to_slice
    M.invokeSignedCopy2 ix1 leg1 seeds 0#usize 2#usize =
      .ok (.Ok (⟨pkOf pk_token, 2039280#u64, alloc.slice.Slice.into_vec midVault.to_slice⟩,
                ⟨pkOf pk_token, 10000000#u64, alloc.slice.Slice.into_vec after_dest.to_slice⟩)) ∧
    M.invokeSignedCopy2 ix2 leg2 seeds 0#usize 2#usize =
      .ok (.Ok (⟨pkOf pk_token, 2039280#u64, alloc.slice.Slice.into_vec after_vault.to_slice⟩,
                ⟨pkOf pk_token, 10000000#u64, alloc.slice.Slice.into_vec after_payout.to_slice⟩))
  cpiVerifierOk :
    let vix : MInstruction M.PK :=
      ⟨pkOf (address 9), alloc.slice.Slice.into_vec (Array.make 7#usize
        [⟨pkOf (address 10), false, false⟩, ⟨pkOf (address 0), false, false⟩,
         ⟨pkOf (address 1), false, false⟩, ⟨pkOf (address 2), false, false⟩,
         ⟨pkOf (address 7), false, false⟩, ⟨pkOf (address 8), false, false⟩,
         ⟨pkOf (address 17), false, false⟩]).to_slice,
        alloc.slice.Slice.into_vec request.to_slice⟩
    let passed := (Array.make 8#usize [M.mInfo pkOf 10, M.mInfo pkOf 0, M.mInfo pkOf 1,
      M.mInfo pkOf 2, M.mInfo pkOf 7, M.mInfo pkOf 8, M.mInfo pkOf 17, M.mInfo pkOf 9]).to_slice
    M.invokeForReturn vix passed = .ok (.Ok (some (pkOf (address 9), responseVec)))
  writesOk :
    M.writeAcctData (M.mInfo pkOf 2) 0#usize 928#usize laneImage.to_slice = .ok (.Ok ()) ∧
    M.writeAcctData (M.mInfo pkOf 3) 144#usize 184#usize newRoot.to_slice = .ok (.Ok ()) ∧
    M.writeAcctData (M.mInfo pkOf 3) 56#usize 58#usize count.to_slice = .ok (.Ok ()) ∧
    M.writeAcctData (M.mInfo pkOf 4) 0#usize 48#usize markerBytes = .ok (.Ok ())

end ExternalRuntime

/-- Canonical raw-byte list representation of a PDA seed slice and 32-byte key
for computable deterministic dispatch across all nine distinct PDA calls. -/
private def raw32 (b : B32) : List Nat :=
  b.val.map UScalar.val

private theorem raw32_inj {a b : B32} (h : raw32 a = raw32 b) : a = b := by
  apply (Array.eq_iff a b).mpr
  have go : ∀ {xs ys : List U8}, xs.map UScalar.val = ys.map UScalar.val → xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp at h ⊢
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact congrArg₂ List.cons (by apply UScalar.val_eq_imp; exact h.1) (ih h.2)
  exact go h

private def rawSeeds (s : Slice (Slice U8)) : List (List Nat) :=
  s.val.map (fun x => x.val.map UScalar.val)

private def concretePda (seeds : Slice (Slice U8)) (prog : B32) :
    Result (core.result.Result B32 Unit) :=
  let k := (rawSeeds seeds, raw32 prog)
  if k = (rawSeeds seeds0, raw32 program) then .ok (.Ok (address 0))
  else if k = (rawSeeds seeds1, raw32 program) then .ok (.Ok (address 1))
  else if k = (rawSeeds seeds2, raw32 program) then .ok (.Ok (address 2))
  else if k = (rawSeeds pageSeeds, raw32 program) then .ok (.Ok (address 3))
  else if k = (rawSeeds vaultSeeds, raw32 program) then .ok (.Ok (address 12))
  else if k = (rawSeeds pRegSeeds, raw32 (owner 7)) then .ok (.Ok (address 7))
  else if k = (rawSeeds pRegPdSeeds, raw32 (owner 9)) then .ok (.Ok Codec.r184)
  else if k = (rawSeeds pEntrySeeds, raw32 (owner 7)) then .ok (.Ok (address 8))
  else if k = (rawSeeds pVerPdSeeds, raw32 (owner 9)) then .ok (.Ok Codec.e168)
  else .ok (.Err ())

private def concreteClk : AspisV2Pool.solana_clock.Clock :=
  ⟨0#u64, 0#i64, 0#u64, 0#u64, 0#i64⟩

private def concreteHashv (parts : Slice (Slice U8)) : Result B32 :=
  .ok (extendLog poolContinuation (V2.Refine.keyBytes parts))

private def concreteIx1Data : List Nat :=
  [12, 160, 208, 3, 0, 0, 0, 0, 0, 6]

/-- Concrete Lean interpretation of every opaque carrier and external operation:
`Pubkey := B32`, `Rc := id`, `RefCell := id`, `Ref := id`, `Rent := Unit`, `Hash := B32`. -/
def concreteModel : ExternalRuntime where
  PK := B32
  RC := id
  Cell := id
  RefT := id
  RentT := Unit
  HashT := B32
  Utf8Err := Unit
  cb := id
  rb := id
  cl := id
  hData := contents
  hCoins := amount
  pkEqP := fun a b => .ok (decide (raw32 a = raw32 b))
  pkEqV := fun a b => .ok (decide (raw32 a = raw32 b))
  pkToBytesP := fun k => .ok k
  pkToBytesV := fun k => .ok k
  pkFromArrP := fun b => .ok b
  pkFromArrV := fun b => .ok b
  pkAsRefP := fun k => .ok k.to_slice
  pkAsRefV := fun k => .ok k.to_slice
  tryBorrowP := fun a => .ok (.Ok a.data, fun _ => ())
  tryBorrowV := fun a => .ok (.Ok a.data, fun _ => ())
  derefP := fun r => .ok r
  derefV := fun r => .ok r
  dataLen := fun a => .ok a.data.len
  tryDataLen := fun a => .ok (.Ok a.data.len)
  lamports := fun a => .ok a.lamports
  dataIsEmpty := fun a => .ok (decide (a.data.val.length = 0))
  aiClone := fun a => .ok (a, fun _ => ())
  systemId := .ok (address 6)
  nativeLoaderId := .ok (owner 6)
  bpfLoaderUpgrP := .ok (owner 9)
  bpfLoaderUpgrV := .ok (owner 9)
  bpfLoaderId := .ok (owner 9)
  sysvarIxId := .ok (address 18)
  legacyTokenId := .ok pk_token
  poolProgIdV := .ok program
  regProgIdV := .ok (owner 7)
  stackHeight := .ok 1#usize
  txLevelHeight := .ok 1#usize
  setReturnP := fun _ => .ok ()
  setReturnV := fun _ => .ok ()
  clockGetP := .ok (.Ok concreteClk)
  clockGetV := .ok (.Ok (verifierClock concreteClk))
  rentGet := .ok (.Ok ())
  rentMinBal := fun _ _ => .ok 1224960#u64
  rentIsExempt := fun _ _ _ => .ok true
  hashvP := concreteHashv
  hashvV := concreteHashv
  hashToBytesP := fun h => .ok h
  hashToBytesV := fun h => .ok h
  fromUtf8P := fun s => .ok (.Ok s)
  fromUtf8V := fun s => .ok (.Ok s)
  createPdaP := concretePda
  createPdaV := concretePda
  findPda := fun _ _ => .ok (address 14, 254#u8)
  createWithSeed := fun _ _ _ => .ok (.Ok (address 4))
  metaNew := fun k b => .ok ⟨k, b, true⟩
  metaReadonly := fun k b => .ok ⟨k, b, false⟩
  createAcctWithSeedIx := fun payer marker master _ _ _ prog =>
    .ok ⟨address 6, alloc.slice.Slice.into_vec (Array.make 3#usize
      [⟨payer, true, true⟩, ⟨marker, false, true⟩, ⟨master, true, false⟩]).to_slice,
      alloc.slice.Slice.into_vec createData.to_slice⟩
  invokeSignedCopy1 := fun _ _ _ _ =>
    .ok (.Ok ⟨program, 1224960#u64, alloc.slice.Slice.into_vec (zeroData 48#usize)⟩)
  invokeSignedCopy2 := fun ix _ _ _ _ =>
    if ix.data.val.map UScalar.val = concreteIx1Data then
      .ok (.Ok (⟨pk_token, 2039280#u64, alloc.slice.Slice.into_vec midVault.to_slice⟩,
                ⟨pk_token, 10000000#u64, alloc.slice.Slice.into_vec after_dest.to_slice⟩))
    else
      .ok (.Ok (⟨pk_token, 2039280#u64, alloc.slice.Slice.into_vec after_vault.to_slice⟩,
                ⟨pk_token, 10000000#u64, alloc.slice.Slice.into_vec after_payout.to_slice⟩))
  invokeForReturn := fun _ _ => .ok (.Ok (some (address 9, responseVec)))
  writeAcctData := fun _ _ _ _ => .ok (.Ok ())
  tryReserveExact := fun _ => .ok (.Ok ())

private theorem pda_keys_cross_eq :
    rawSeeds vSeeds0 = rawSeeds seeds0 ∧
    rawSeeds vSeeds1 = rawSeeds seeds1 ∧
    rawSeeds laneSeeds = rawSeeds seeds2 ∧
    rawSeeds vRegSeeds = rawSeeds pRegSeeds ∧
    rawSeeds vRegPdSeeds = rawSeeds pRegPdSeeds ∧
    rawSeeds vEntrySeeds = rawSeeds pEntrySeeds ∧
    rawSeeds vVerPdSeeds = rawSeeds pVerPdSeeds := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rawSeeds vSeeds0 seeds0
      AspisV2.r1_pool_adapter_w24.PAIR_FOREST_MASTER_SEED
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED
    rfl
  · unfold rawSeeds vSeeds1 seeds1
      AspisV2.r1_pool_adapter_w24.PAIR_FOREST_CHECKPOINT_SEED
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED
    rfl
  · unfold rawSeeds laneSeeds seeds2
      AspisV2.r1_pool_adapter_w24.PAIR_FOREST_LANE_SEED
      AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED
    rfl
  · unfold rawSeeds vRegSeeds pRegSeeds
      AspisV2.r1_pool_adapter_w24.VERIFIER_REGISTRY_V2_SEED
      AspisV2Pool.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED
    rfl
  · rfl
  · unfold rawSeeds vEntrySeeds pEntrySeeds
      AspisV2.r1_pool_adapter_w24.VERIFIER_ENTRY_V2_SEED
      AspisV2Pool.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED
    rw [← profile_eq, ← release_eq]
  · rfl

private theorem head_ne_imp {a b : Slice (Slice U8)} {p : B32}
    (h : (rawSeeds a).head? ≠ (rawSeeds b).head?) :
    (rawSeeds a, raw32 p) ≠ (rawSeeds b, raw32 p) := fun heq =>
  h (congrArg (fun x => x.1.head?) heq)

private theorem pda_all_ok :
    concretePda seeds0 program = .ok (.Ok (address 0)) ∧
    concretePda seeds1 program = .ok (.Ok (address 1)) ∧
    concretePda seeds2 program = .ok (.Ok (address 2)) ∧
    concretePda pageSeeds program = .ok (.Ok (address 3)) ∧
    concretePda vaultSeeds program = .ok (.Ok (address 12)) ∧
    concretePda pRegSeeds (owner 7) = .ok (.Ok (address 7)) ∧
    concretePda pRegPdSeeds (owner 9) = .ok (.Ok Codec.r184) ∧
    concretePda pEntrySeeds (owner 7) = .ok (.Ok (address 8)) ∧
    concretePda pVerPdSeeds (owner 9) = .ok (.Ok Codec.e168) := by
  have ne1 : (rawSeeds seeds1, raw32 program) ≠ (rawSeeds seeds0, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds seeds1 seeds0
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED
      decide)
  have ne20 : (rawSeeds seeds2, raw32 program) ≠ (rawSeeds seeds0, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds seeds2 seeds0
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED
      decide)
  have ne21 : (rawSeeds seeds2, raw32 program) ≠ (rawSeeds seeds1, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds seeds2 seeds1
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED
      decide)
  have ne30 : (rawSeeds pageSeeds, raw32 program) ≠ (rawSeeds seeds0, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds pageSeeds seeds0
        AspisV2Pool.aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED
      decide)
  have ne31 : (rawSeeds pageSeeds, raw32 program) ≠ (rawSeeds seeds1, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds pageSeeds seeds1
        AspisV2Pool.aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED
      decide)
  have ne32 : (rawSeeds pageSeeds, raw32 program) ≠ (rawSeeds seeds2, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds pageSeeds seeds2
        AspisV2Pool.aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED
      decide)
  have ne40 : (rawSeeds vaultSeeds, raw32 program) ≠ (rawSeeds seeds0, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds vaultSeeds seeds0
        AspisV2Pool.vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_MASTER_SEED
      decide)
  have ne41 : (rawSeeds vaultSeeds, raw32 program) ≠ (rawSeeds seeds1, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds vaultSeeds seeds1
        AspisV2Pool.vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_CHECKPOINT_SEED
      decide)
  have ne42 : (rawSeeds vaultSeeds, raw32 program) ≠ (rawSeeds seeds2, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds vaultSeeds seeds2
        AspisV2Pool.vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
        AspisV2Pool.pair_forest.POOL_V1_PAIR_FOREST_LANE_SEED
      decide)
  have ne43 : (rawSeeds vaultSeeds, raw32 program) ≠ (rawSeeds pageSeeds, raw32 program) :=
    head_ne_imp (by
      unfold rawSeeds vaultSeeds pageSeeds
        AspisV2Pool.vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED
        AspisV2Pool.aspis_statement.pool_v1.root_history.POOL_V1_ROOT_HISTORY_PAGE_SEED
      decide)
  have neProg7 : raw32 (owner 7) ≠ raw32 program := by decide
  have neProg9 : raw32 (owner 9) ≠ raw32 program := by decide
  have ne79 : raw32 (owner 9) ≠ raw32 (owner 7) := by decide
  have neEntReg : (rawSeeds pEntrySeeds, raw32 (owner 7)) ≠ (rawSeeds pRegSeeds, raw32 (owner 7)) :=
    head_ne_imp (by
      unfold rawSeeds pEntrySeeds pRegSeeds
        AspisV2Pool.registry.POOL_V1_VERIFIER_ENTRY_V2_SEED
        AspisV2Pool.registry.POOL_V1_VERIFIER_REGISTRY_V2_SEED
      decide)
  have neVerReg : (rawSeeds pVerPdSeeds, raw32 (owner 9)) ≠ (rawSeeds pRegPdSeeds, raw32 (owner 9)) :=
    head_ne_imp (by unfold rawSeeds pVerPdSeeds pRegPdSeeds; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold concretePda; simp
  · unfold concretePda; simp [ne1]
  · unfold concretePda; simp [ne20, ne21]
  · unfold concretePda; simp [ne30, ne31, ne32]
  · unfold concretePda; simp [ne40, ne41, ne42, ne43]
  · unfold concretePda; simp [neProg7]
  · unfold concretePda; simp [neProg9, ne79]
  · unfold concretePda; simp [neProg7, ne79.symm, neEntReg]
  · unfold concretePda; simp [neProg9, ne79, neVerReg]

/-- **Joint realisability theorem (Obligation 3).** There exists ONE concrete
interpretation of all opaque SDK/borrow carriers (`Pubkey`, `Rc`, `RefCell`,
`Ref`, `Rent`, `Hash`, `Utf8Error`) and external operations realizing
simultaneously:
- the 19-slot borrow handles (`Handles`) matching the real PIN-5 ELF snapshot;
- all 8 owner-adopted rows of `AdoptedV1SdkRows24`;
- all 10 cross-crate rows of `JointExternalAgreement24`;
- `VerifierAllocations` (`120`, `64`, `60`);
- `SHA (extendLog poolContinuation)` together with `CarrierHash`, `SeedHash`,
  and `digestRow` on the same deterministic `hashv`;
- all 16 Pool and Verifier PDA checks on the same deterministic PDA function;
- all witness-only liveness rows required by `jointWithdrawalClosed`. -/
theorem joint_external_realisable :
    ∃ (M : ExternalRuntime) (pkOf : B32 → M.PK)
      (clk : AspisV2Pool.solana_clock.Clock) (rent : M.RentT) (seed : Str),
      M.JointObligations pkOf clk rent seed := by
  refine ⟨concreteModel, id, concreteClk, (), markerSeed.to_slice, ?_⟩
  have hpda := pda_all_ok
  have hcross := pda_keys_cross_eq
  have hlen17 : (contents 17).len = 1768#usize := by
    apply UScalar.val_eq_imp
    rw [Slice.len_val]
    change data17.to_slice.val.length = 1768
    rw [Array.val_to_slice, data17.property]; rfl
  have hempty4 : (contents 4).val.length = 0 := by
    change data4.to_slice.val.length = 0
    rw [Array.val_to_slice, data4.property]; rfl
  have hempty14 : (contents 14).val.length = 0 := by
    change data14.to_slice.val.length = 0
    rw [Array.val_to_slice, data14.property]; rfl
  have hcarrier : extendLog poolContinuation (V2.Refine.keyBytes carrierParts) = Capture.payment.delivery_digest := by
    change extendLog poolContinuation carrierKey = _
    rw [extendLog, frozenTrace_lookup_none_of_len (.inr (.inl carrierKey_length)),
      poolContinuation, ite_eq_left rfl]
  have hseed : extendLog poolContinuation (V2.Refine.keyBytes seedParts) = seedDigest := by
    change extendLog poolContinuation seedKey = _
    have hne : seedKey ≠ carrierKey := by
      intro h; have := congrArg List.length h
      rw [seedKey_length, carrierKey_length] at this; omega
    rw [extendLog, frozenTrace_lookup_none_of_len (.inl seedKey_length),
      poolContinuation, ite_eq_right hne, ite_eq_left rfl]
  have hbind : extendLog poolContinuation (V2.Refine.keyBytes bindingParts) = binding := by
    change extendLog poolContinuation bindingKey = _
    have hne1 : bindingKey ≠ carrierKey := by
      intro h; have := congrArg List.length h
      rw [bindingKey_length, carrierKey_length] at this; omega
    have hne2 : bindingKey ≠ seedKey := by
      intro h; have := congrArg List.length h
      rw [bindingKey_length, seedKey_length] at this; omega
    rw [extendLog, frozenTrace_lookup_none_of_len (.inr (.inr bindingKey_length)),
      poolContinuation, ite_eq_right hne1, ite_eq_right hne2, ite_eq_left rfl]
  refine
    { handlesBytes := fun _ => rfl
      handlesCoins := fun _ => rfl
      systemIdOk := rfl
      poolNeSys := fun h => by
        have h' : raw32 program = raw32 (address 6) := congrArg raw32 h
        exact (by decide : raw32 program ≠ raw32 (address 6)) h'
      pubkeyEq := fun a b => ⟨decide (raw32 a = raw32 b), rfl,
        ⟨fun h => raw32_inj (of_decide_eq_true h), fun h => by subst h; exact decide_eq_true rfl⟩⟩
      pubkeyBytesLeft := fun k => ⟨k, rfl, rfl⟩
      pubkeyBytesRight := fun bs => ⟨rfl, rfl⟩
      borrowCarried1 := fun a r back h => by
        have h' := Prod.mk.inj (Result.ok_injective h)
        exact (core.result.Result.Ok.inj h'.1).symm
      borrowCarried2 := fun r s h => (Result.ok_injective h).symm
      borrowCarried3 := fun a n h => by
        have hn := (Result.ok_injective h).symm
        rw [hn, Slice.len_val]; rfl
      lamportsCarried := fun a l h => (Result.ok_injective h).symm
      dataIsEmptyRow := fun a b h => by
        have hb := (Result.ok_injective h).symm
        rw [hb]; exact decide_eq_true_iff
      accountCloneRow := fun a a' back h => (Prod.mk.inj (Result.ok_injective h)).1.symm
      agreeBorrow := fun _ => rfl
      agreeDeref := fun _ => rfl
      agreeUtf8 := fun _ => rfl
      agreeHashBytes := fun _ => rfl
      agreeSetRet := fun _ => rfl
      agreePkEq := fun _ _ => rfl
      agreePkAsRef := fun _ => rfl
      agreePkFromArr := fun _ => rfl
      agreePkToBytes := fun _ => rfl
      agreeLoaderUpgr := rfl
      agreeHashv := fun _ => rfl
      allocs := fun _ _ => rfl
      shaSpec := fun parts => by simp [concreteModel, concreteHashv]
      carrierHash := ⟨Capture.payment.delivery_digest, by simp [concreteModel, concreteHashv, hcarrier], rfl⟩
      seedHash := ⟨seedDigest, by simp [concreteModel, concreteHashv, hseed], rfl⟩
      bindingHash := ⟨binding, by simp [concreteModel, concreteHashv, hbind], rfl⟩
      stackOk := ⟨rfl, rfl⟩
      clearRetOk := rfl
      publishRetOk := rfl
      verRetOk := rfl
      clockP := rfl
      clockV := rfl
      rentOk := rfl
      rentMin48 := rfl
      rentExempt48 := rfl
      nativeOk := rfl
      loaderOk := rfl
      otherLoaderOk := ⟨owner 9, rfl⟩
      ixSysvarOk := rfl
      tokenProgOk := rfl
      poolProgVOk := rfl
      regProgVOk := rfl
      readAll := fun i => ⟨contents i, fun _ => (), rfl, rfl⟩
      readVer := fun i _ => ⟨contents i, fun _ => (), rfl, rfl⟩
      len17P := by simp only [concreteModel, ExternalRuntime.mInfo, hlen17]
      len17V := by simp only [concreteModel, ExternalRuntime.mReadonly, hlen17]
      empty4 := by simp [concreteModel, ExternalRuntime.mInfo, hempty4]
      lamports4 := rfl
      empty14 := by simp [concreteModel, ExternalRuntime.mInfo, hempty14]
      cloneAll := fun i => ⟨fun _ => (), rfl⟩
      asRefKeys := fun _ => rfl
      pdaMasterP := hpda.1
      pdaCheckpointP := hpda.2.1
      pdaLaneP := hpda.2.2.1
      pdaPageP := hpda.2.2.2.1
      pdaVaultP := hpda.2.2.2.2.1
      pdaRegP := hpda.2.2.2.2.2.1
      pdaRegPdP := hpda.2.2.2.2.2.2.1
      pdaEntP := hpda.2.2.2.2.2.2.2.1
      pdaVerPdP := hpda.2.2.2.2.2.2.2.2
      pdaMasterV := by change concretePda vSeeds0 program = _; unfold concretePda; rw [hcross.1]; exact hpda.1
      pdaCheckpointV := by change concretePda vSeeds1 program = _; unfold concretePda; rw [hcross.2.1]; exact hpda.2.1
      pdaLaneV := by change concretePda laneSeeds program = _; unfold concretePda; rw [hcross.2.2.1]; exact hpda.2.2.1
      pdaRegV := by change concretePda vRegSeeds (owner 7) = _; unfold concretePda; rw [hcross.2.2.2.1]; exact hpda.2.2.2.2.2.1
      pdaRegPdV := by change concretePda vRegPdSeeds (owner 9) = _; unfold concretePda; rw [hcross.2.2.2.2.1]; exact hpda.2.2.2.2.2.2.1
      pdaEntV := by change concretePda vEntrySeeds (owner 7) = _; unfold concretePda; rw [hcross.2.2.2.2.2.1]; exact hpda.2.2.2.2.2.2.2.1
      pdaVerPdV := by change concretePda vVerPdSeeds (owner 9) = _; unfold concretePda; rw [hcross.2.2.2.2.2.2]; exact hpda.2.2.2.2.2.2.2.2
      findAuth := rfl
      utf8Seed := rfl
      withSeed4 := rfl
      metaNewOk := fun _ _ => rfl
      metaRoOk := fun _ _ => rfl
      createIxOk := ⟨_, rfl, rfl⟩
      splTwoTransfers := by
        have h1 : (alloc.slice.Slice.into_vec (Array.make 10#usize
            [12#u8, 160#u8, 208#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8]).to_slice).val.map UScalar.val =
            concreteIx1Data := by decide
        have h2 : (alloc.slice.Slice.into_vec (Array.make 10#usize
            [12#u8, 136#u8, 144#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8]).to_slice).val.map UScalar.val ≠
            concreteIx1Data := by decide
        exact ⟨by simp [concreteModel, h1], by simp [concreteModel, h2]⟩
      cpiVerifierOk := rfl
      writesOk := ⟨rfl, rfl, rfl, rfl⟩ }

#print axioms joint_external_realisable
end V2.Compose.Realisability
