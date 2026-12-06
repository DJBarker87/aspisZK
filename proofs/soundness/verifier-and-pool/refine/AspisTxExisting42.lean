import AspisTxPreimage42
import AspisTxKind42
import AspisDepositRelativeWitness23

/-! Round 42, kind 0. A transaction-level inhabitant of `Tx41` for the ExistingSamePage deposit.

`tx_witness42_existing` takes the hypotheses of the round 23 witness `relative_whole_and_consistent23`
unchanged, plus the System program identity `systemId` and the adopted row
`poolSystemTokenDistinct`. Its conclusion is the round 23 conclusion with one more conjunct under
the same carried/clone/Obs14 hypotheses: for every fee payer, prior balance and optional
durable-nonce account (System-owned in the root's entry state), the committed one-root transaction
`TxOf42 root (Preimage42 root.pre fp prior nonce)` with receipts `Rss42 token root` is inhabited by
an `existingSamePage` value of `Tx41`, built from the round 23 antecedent, token frame and
`TxFacts41`; the composed theorem `layer2_all_kinds41` then applies to it. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix42
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix18m
open AspisRefine.BorrowFix41
attribute [local instance] Classical.propDecidable

/-- The witness root contains exactly one Pool call: the entry itself; the settlement call is to
the Token program. -/
theorem poolCalls_witnessRoot42 (pool token : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (rest : PhysicalAccountState)
    (sourceHead vaultHead : Array U8 64#usize) (lane : Array U8 768#usize) (pageRoot : Array U8 32#usize)
    (different : pool ≠ token)
    (tokenProgram : (Chosen10 pool token a lane pageRoot).1.program_id = token) :
    AspisRefine.BorrowFix11.PoolCalls11 pool
      (WitnessRoot10 pool token a cells lamports base rest sourceHead vaultHead lane pageRoot) = 1 := by
  have h2 : token ≠ pool := fun h => different h.symm
  simp [WitnessRoot10, Body10, AspisRefine.BorrowFix11.PoolCalls11, EntryInstruction10, tokenProgram, h2]

theorem tx_witness42_existing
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
     ∃ x : Tx41 pool token (TxOf42 root (Preimage42 root.pre fp prior nonce)) (Rss42 token root),
       x.kind42 = 0 ∧ x.vault = (a 6).key ∧
       PhysicalTransaction pool token (a 6).key (TxOf42 root (Preimage42 root.pre fp prior nonce))
         (Rss42 token root) ∧
       SolvencyConclusion4 pool token (a 6).key [Rss42 token root]
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.before
         (TxOf42 root (Preimage42 root.pre fp prior nonce)).1.after) := by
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
  intro fp prior nonce nonceSystem
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩ := ant
    exact tokenId
  have chosen := (chosen_wire10 pool token (Accounts13 pool token loader raw) unique inputs.next_lane_image rootBytes fixed.1 fixed.2.2.1
    tokenId).1
  let x := Tx41.existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ ant frame
    (txFacts42 pool token system _ _ (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId _ fp prior nonce nonceSystem)
      (poolCalls_witnessRoot42 pool token _ _ _ _ _ _ _ _ _ programsDifferent chosen))
  exact ⟨x, rfl, rfl, (layer2_all_kinds41 x).1, (layer2_all_kinds41 x).2⟩

#print axioms poolCalls_witnessRoot42
#print axioms tx_witness42_existing
end AspisRefine.BorrowFix42
end
