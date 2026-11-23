import AspisDepositClass45
import AspisThreading43

/-! Round 45, part 7d. The ExistingSamePage deposit of round 42, in the kind class of `TxClass45`, followed by
a fee-paying failed transaction, as one tuple through `Transactions13`, and `sequence_solvency45` applied.

`history_deposit_witness45` takes the hypotheses of `tx_class45_existing` and, for the vault image
`initial` (named domain facts `Initial11`, width 165, `start`: the vault's image in the deposit
transaction's `before` state), a fee payer `fp2` System-owned in the deposit's post state. Its conclusion is
`SolvencyConclusion4` for the two observed transactions `[deposit, failed]` between the deposit's `before` state and
the failed transaction's rolled-back state. The kind class's three fields are the ones proved by
`tx_class45_existing`.

Scope: deposit then failed transaction; the withdrawal is not part of the tuple. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix45
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix18m
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix43
attribute [local instance] Classical.propDecidable

theorem history_deposit_witness45
    (pool token loader vaultAuthority : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump pageBump vaultBump authorityBump : U8)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (g : Fin 8 → Guard14) (r : Fin 8 → Release14)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (adoptedBytes : PubkeyBytesTotality14)
    (programsDifferent : pool ≠ token) (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token) (nonzeroKeys : NonzeroKeyDomain14 token raw)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23
      (Accounts13 pool token loader raw) g)
    (nonzeroBindings : ∀ bytes ∈ [deployment,registry,authority,binding], bytes.val ≠ List.replicate 32 (0#u8))
    (chunks : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12)
    (system : solana_pubkey.Pubkey) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct) :
    let a := Accounts13 pool token loader raw
    ∃ (zero : solana_pubkey.Pubkey) (bytes : Fin 7 → Array U8 32#usize)
      (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize) (pageImage : Array U8 8256#usize),
    inputs.master = MasterValue12 (bytes 0) (bytes 3) (bytes 2) deployment registry authority binding (1#u32) masterBump ∧
    let images := EntryImages14 token base bytes masterImage laneImage pageImage
    let cells := Cells14 a images
    let root := WitnessRoot10 pool token a cells lamports base rest (Head14 (bytes 3) (bytes 4))
      (Head14 (bytes 3) (bytes 5)) inputs.next_lane_image rootBytes
    ObsConsistent13 pool token loader vaultAuthority zero a bytes images g r lamports back inputs rootBytes
      (SourceCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 4)))
      (VaultCopy10 token a cells lamports base (Head14 (bytes 3) (bytes 5))) pageBump vaultBump authorityBump ∧
    (∀ i, cells (a i).data = images i) ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (KeyRoles14 token vaultAuthority zero a i) = .ok (bytes i)) ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells →
     AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
     Obs14 pool token loader vaultAuthority a (bytes 0) (bytes 1) (bytes 3) (bytes 2) (bytes 4) (bytes 5)
       pageBump vaultBump authorityBump masterImage laneImage pageImage rootBytes inputs cells lamports base g r back →
     HandlerSuccess10 pool a rent runtime runtime ∧ HypothesesExceptHandler10 pool token a cells lamports root ∧
     Antecedent16 pool token a OneData10 rent runtime runtime cells lamports root
       (EntryInstruction10 pool a) 1#usize 1#usize 1 ∧ TokenFrame17m root ∧
     WritePhysicalAdmission16 pool a OneData10 root ∧
     ∀ (fp : solana_pubkey.Pubkey) (prior : U64) (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)),
     (∀ nk d, nonce = some (nk, d) → (root.pre nk).copied_owner = system) →
     ∀ (mint pda : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
       (init : Initial11 token mint pda initial)
       (width : initial.copied_data.deref.val.length = 165)
       (start : Preimage42 root.pre fp prior nonce (a 6).key = initial)
       (fp2 : solana_pubkey.Pubkey) (bal2 : U64)
       (payerSystem : (root.post fp2).copied_owner = system)
       (le : bal2.val ≤ (root.post fp2).copied_lamports.val),
     SolvencyConclusion4 pool token (a 6).key [Rss42 token root, []] (Preimage42 root.pre fp prior nonce)
       (FeeRollback43 root.post fp2 bal2 none)) := by
  have w := AspisRefine.BorrowFix23.relative_whole_and_consistent23 pool token loader vaultAuthority raw deployment registry
    authority binding masterBump laneBump pageBump vaultBump authorityBump base rest rent runtime lamports g r
    back fixed adoptedBytes programsDifferent unique tokenKey nonzeroKeys separation nonzeroBindings chunks
  dsimp only at w ⊢
  obtain ⟨zero, bytes, masterImage, laneImage, inputs, rootBytes, pageImage, hm, consistent, cellsEq, keysEq,
    final⟩ := w
  refine ⟨zero, bytes, masterImage, laneImage, inputs, rootBytes, pageImage, hm, consistent, cellsEq, keysEq, ?_⟩
  intro carried clone obs
  obtain ⟨handler, hyp, ant, frame, write⟩ := final carried clone obs
  refine ⟨handler, hyp, ant, frame, write, ?_⟩
  intro fp prior nonce nonceSystem mint pda initial init width start fp2 bal2 payerSystem le
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩ := ant
    exact tokenId
  have chosen := (chosen_wire10 pool token (Accounts13 pool token loader raw) unique inputs.next_lane_image rootBytes
    fixed.1 fixed.2.2.1 tokenId).1
  let x := Tx41.existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ ant frame
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_witnessRoot42 pool token _ _ _ _ _ _ _ _ _ programsDifferent chosen))
  have c4 : Cells14 (Accounts13 pool token loader raw) (EntryImages14 token base bytes masterImage laneImage pageImage)
      ((Accounts13 pool token loader raw) 4).data =
      (TokenImage10 base token (Head14 (bytes 3) (bytes 4)) 1#u8).copied_data.deref := by
    have := cellsEq 4
    simpa [EntryImages14] using this
  have c6 : Cells14 (Accounts13 pool token loader raw) (EntryImages14 token base bytes masterImage laneImage pageImage)
      ((Accounts13 pool token loader raw) 6).data =
      (TokenImage10 base token (Head14 (bytes 3) (bytes 5)) 0#u8).copied_data.deref := by
    have := cellsEq 6
    simpa [EntryImages14] using this
  obtain ⟨writes, exec, trace, rules, spl⟩ := deposit_shape45 pool token programsDifferent
    (EntryInstruction10 pool (Accounts13 pool token loader raw))
    (Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1 rfl chosen
    (EntrySlice10 (Accounts13 pool token loader raw)) (SettlementSlice10 (Accounts13 pool token loader raw))
    [((Accounts13 pool token loader raw) 5).key] _ _ _ _ _
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    (fun key => cpi_pack45 token (Accounts13 pool token loader raw) _ lamports base rest
      (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) unique c4 c6 key)
  have sysDiff : system ≠ token := systemTokenRow system token systemId tokenId
  refine sequence_solvency45 pool token _ mint pda initial
    [TxOf42 (kindRoot45 x) (Preimage42 (kindRoot45 x).pre fp prior nonce),
      FailedTx43 (kindRoot45 x).post fp2 bal2 none]
    [Rss42 token (kindRoot45 x), []] _ _ init width start ?_
    (List.Forall₂.cons (TxClass45.kind x rfl writes exec trace rules spl)
      (List.Forall₂.cons (TxClass45.failed system rfl rfl
        (fee_rollback_row43 system [] _ _ _ fp2 bal2 none payerSystem le (by intro nk d h; simp at h))
        ⟨systemId, fun k => ⟨rfl, Or.inl rfl⟩⟩ sysDiff) List.Forall₂.nil))
  refine ⟨rfl, ?_, ?_⟩
  · simp [Transaction21.after, TxOf42, FailedTx43]
  · show (FailedTx43 (kindRoot45 x).post fp2 bal2 none).1.after = _
    simp [Transaction21.after, FailedTx43]
    try rfl

#print axioms history_deposit_witness45
end AspisRefine.BorrowFix45
end
