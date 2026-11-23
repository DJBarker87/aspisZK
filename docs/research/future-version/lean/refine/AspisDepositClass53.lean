import AspisDepositClass45
import AspisKindWitness51
import AspisTx49
import AspisWeakDeposit49

/-! Round 53, part 2e. The ExistingSamePage deposit in the class `kind` of `TxClass51`.

`deposit_shape53` is `deposit_shape45` (AspisDepositShape45.lean:48) with the two changes of `owned_shape51` (AspisKindWitness51.lean:63): the Token clause is `tag12Packs47`
and the constructed `exec` satisfies row F (`frozenRefuses49`) at its admitted calls, given that the Token call's decoded transfer or burn touches no frozen image of the
pre-state (`hFt`, `hFb`). `tx_class53_existing` takes exactly the hypotheses of `tx_class45_existing` (AspisDepositClass45.lean:37) and concludes `TxClass51` for every
`initial`: the weak antecedent is `weak_of_full16 ant`; the Token call is `(Chosen10 ..).1`, whose decoded operation is the one-unit transfer from account 4 to account 6
(`chosen_wire10`; `instructionOp3` reads only the instruction, so the decoding holds for every ancestor list); the entry images of accounts 4 and 6 are the `TokenImage10`
images of `c4` (amount byte 1) and `c6` (amount byte 0), both with state byte 1, which are not frozen (`entry_notFrozen51`). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix14 AspisRefine.BorrowFix15 AspisRefine.BorrowFix18m
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.BorrowFix48 AspisRefine.BorrowFix49 AspisRefine.BorrowFix51
attribute [local instance] Classical.propDecidable

theorem deposit_shape53 (pool token : solana_pubkey.Pubkey) (different : pool ≠ token)
    (entryIx tokIx : solana_instruction.Instruction) (hE : entryIx.program_id = pool)
    (hT : tokIx.program_id = token)
    (infos infos2 : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (b c w1 w2 w3 : PhysicalAccountState)
    (own1 : OwnerRow44 pool c w1) (own2 : OwnerRow44 pool w1 w2) (own3 : OwnerRow44 pool w2 w3)
    (hFt : ∀ (anc : List solana_pubkey.Pubkey) (sd d : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.transfer sd d n) →
      ¬ FrozenAccount48 token (b sd) ∧ ¬ FrozenAccount48 token (b d))
    (hFb : ∀ (anc : List solana_pubkey.Pubkey) (sd : solana_pubkey.Pubkey) (n : Nat),
      instructionOp3 (tokIx, anc) = some (AmountOp3.burn sd n) → ¬ FrozenAccount48 token (b sd))
    (pack : ∀ key, transferBytes4 (b key) (c key)) :
    ∃ (writes : Writes6) (exec : Exec6),
      Raw6 writes exec (Execution21.call entryIx infos [] b w3 true
        (Body10 tokIx infos2 signers b c w1 w2 w3 (.atom b c))) ∧
      PoolRules45 token pool (Execution21.call entryIx infos [] b w3 true
        (Body10 tokIx infos2 signers b c w1 w2 w3 (.atom b c))) ∧
      AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token ∧
      AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token := by
  have hne : entryIx ≠ tokIx := by
    intro h; apply different; rw [← hE, h, hT]
  have hne' : tokIx ≠ entryIx := fun h => hne h.symm
  let exec : Exec6 := fun ix st =>
    if ix = tokIx ∧ st = b then some c else if ix = entryIx ∧ st = b then some w3 else none
  refine ⟨fun _ _ => True, exec, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, rfl, ?_⟩
    · simp [Invoke6, exec, hne]
    · simp [Execution21.Valid, Body10, Invoke6, exec, Execution21.post, Execution21.pre]
    · simp [Body10, Execution21.post]
  · intro _
    simp only [PoolRules45, Body10, hE]
    exact ⟨fun h => absurd hT h, own1, own2, own3⟩
  · intro mint pda initial init ix b' a' key hex hprog _ live _
    simp only [exec] at hex
    split_ifs at hex with h1 h2
    · injection hex with hex
      obtain ⟨hix, hb⟩ := h1
      subst hb
      subst hex
      exact ⟨live_len45 _ live, pack key⟩
    · obtain ⟨hix, _⟩ := h2
      rw [hix, hE] at hprog
      exact absurd hprog different
  · intro r before after sd d n hprog hex
    obtain ⟨ix, anc⟩ := r
    simp only [exec] at hex
    split_ifs at hex with h1 h2
    · obtain ⟨hix, hb⟩ := h1
      subst hix hb
      exact ⟨fun h => hFt anc sd d n h, fun h => hFb anc sd n h⟩
    · obtain ⟨hix, _⟩ := h2
      have : ix.program_id = token := hprog
      rw [hix, hE] at this
      exact absurd this different

theorem tx_class53_existing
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
     ∀ (initial : account_write.AccountCopyV1),
     TxClass51 pool token (a 6).key initial (TxOf42 root (Preimage42 root.pre fp prior nonce))
       (Rss42 token root)) := by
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
  intro fp prior nonce nonceSystem initial
  have tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, tokenId, -⟩ := ant
    exact tokenId
  have chosenBoth := chosen_wire10 pool token (Accounts13 pool token loader raw) unique inputs.next_lane_image rootBytes
    fixed.1 fixed.2.2.1 tokenId
  have chosen := chosenBoth.1
  let x := Tx49.existingSamePage _ _ _ _ _ _ _ _ _ _ _ _ _ (weak_of_full16 ant) frame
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
  have hFt : ∀ (anc : List solana_pubkey.Pubkey) (sd d : solana_pubkey.Pubkey) (m : Nat),
      instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, anc) =
        some (AmountOp3.transfer sd d m) →
      ¬ FrozenAccount48 token (EntryWorld10 (Accounts13 pool token loader raw) (Cells14 (Accounts13 pool token loader raw)
        (EntryImages14 token base bytes masterImage laneImage pageImage)) lamports rest sd) ∧
      ¬ FrozenAccount48 token (EntryWorld10 (Accounts13 pool token loader raw) (Cells14 (Accounts13 pool token loader raw)
        (EntryImages14 token base bytes masterImage laneImage pageImage)) lamports rest d) := by
    intro anc sd d m h
    have h0 : instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, anc) =
        instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, []) := rfl
    rw [h0, chosenBoth.2] at h
    injection h with h
    injection h with h1 h2 h3
    subst h1 h2
    exact ⟨entry_notFrozen51 token ((Accounts13 pool token loader raw) 4) _ lamports base (Head14 (bytes 3) (bytes 4)) 1#u8 _ _
        (entry_world_at10 (Accounts13 pool token loader raw) unique _ lamports rest 4) c4,
      entry_notFrozen51 token ((Accounts13 pool token loader raw) 6) _ lamports base (Head14 (bytes 3) (bytes 5)) 0#u8 _ _
        (entry_world_at10 (Accounts13 pool token loader raw) unique _ lamports rest 6) c6⟩
  have hFb : ∀ (anc : List solana_pubkey.Pubkey) (sd : solana_pubkey.Pubkey) (m : Nat),
      instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, anc) =
        some (AmountOp3.burn sd m) →
      ¬ FrozenAccount48 token (EntryWorld10 (Accounts13 pool token loader raw) (Cells14 (Accounts13 pool token loader raw)
        (EntryImages14 token base bytes masterImage laneImage pageImage)) lamports rest sd) := by
    intro anc sd m h
    have h0 : instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, anc) =
        instructionOp3 ((Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1, []) := rfl
    rw [h0, chosenBoth.2] at h
    cases h
  obtain ⟨writes, exec, trace, rules, spl, rowF⟩ := deposit_shape53 pool token programsDifferent
    (EntryInstruction10 pool (Accounts13 pool token loader raw))
    (Chosen10 pool token (Accounts13 pool token loader raw) inputs.next_lane_image rootBytes).1 rfl chosen
    (EntrySlice10 (Accounts13 pool token loader raw)) (SettlementSlice10 (Accounts13 pool token loader raw))
    [((Accounts13 pool token loader raw) 5).key] _ _ _ _ _
    (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _) (splice_owner_row45 pool _ _ _ _ _)
    hFt hFb
    (fun key => cpi_pack45 token (Accounts13 pool token loader raw) _ lamports base rest
      (Head14 (bytes 3) (bytes 4)) (Head14 (bytes 3) (bytes 5)) unique c4 c6 key)
  exact TxClass51.kind x rfl writes exec rowF trace rules spl

#print axioms deposit_shape53
#print axioms tx_class53_existing
end AspisRefine.BorrowFix53
end
