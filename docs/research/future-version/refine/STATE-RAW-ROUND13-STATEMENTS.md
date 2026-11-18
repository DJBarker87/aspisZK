# STATE-RAW round 13 — Spend1: F6/F8/F9 and final theorem: full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
def AspisRefine.State.RawSpend13.Published13 : (pool : solana_pubkey.Pubkey) →
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
    (data : Aeneas.Std.Slice Aeneas.Std.U8) →
      (nf : AspisRefine.State.RawDesign1.Nullifier1) →
        (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) → Prop :=
fun pool accounts data nf decoded =>
  ∃ inputs requestPub layout slot verified common statement ix infos dc lc returned bytes s pub proof mpub,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public = requestPub ∧
        requestPub.nullifier = Aeneas.Std.Result.ok nf ∧
          AspisX2.pair_forest.verify_terminal_v1
                AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
                pool accounts inputs layout slot () =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, ()) ∧
            AspisRefine.Pool.terminalStatement common inputs.request.public = Aeneas.Std.Result.ok statement ∧
              AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
                    statement verified.authenticated.value =
                  Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
                      returned.slice =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified.authenticated.value) ∧
                  AspisX2.account_write.invoke_for_return_data_v1 ix infos =
                      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (ix.program_id, returned))) ∧
                    ↑returned.slice = ↑bytes ∧
                      AspisX1.r1_pool_adapter.process ix.program_id (AspisRefine.Payment.paymentCpiEntry dc lc infos)
                            ix.data.slice =
                          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)) ∧
                        AspisX1.process_r1_cost_probe_instruction ix.program_id
                              (AspisRefine.Payment.paymentCpiEntry dc lc infos) ix.data.slice =
                            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                          s.semantic_public = Aeneas.Std.Result.ok pub ∧
                            AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (Option.some mpub) ∧
                              AspisR1.SemanticPublicWire.parsePublic mpub.pubBytes = Option.some decoded ∧
                                AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
                                      (AspisRefine.Adapter.statementResult s) =
                                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok bytes) ∧
                                  AspisX1.set_return_data_v1 bytes.to_slice = Aeneas.Std.Result.ok () ∧
                                    (AspisRefine.Adapter.statementResult s).nullifier = nf ∧
                                      AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧
                                        (∀ x ∈ ↑nf, AspisRefine.CanonM31 x) ∧
                                          ∀ (input : AspisR1.OraclePortStoredExperimentC4.Input),
                                            AspisRefine.Stage2.InputImage pub proof input → input.statement = mpub
def AspisRefine.State.RawSpend13.PublishedRoot13 : (pool : solana_pubkey.Pubkey) →
  (root : AspisRefine.Payment.Execution21) →
    (nf : AspisRefine.State.RawDesign1.Nullifier1) → (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) → Prop :=
fun pool root nf decoded =>
  match root with
  | AspisRefine.Payment.Execution21.call ix accounts signers before tentative Bool.true body =>
    match root with
    | AspisRefine.Payment.Execution21.call ix accounts_1 signers before tentative success body =>
      AspisRefine.State.RawSpend13.Published13 pool accounts ix.data.slice nf decoded
    | x => False
  | x => False
def AspisRefine.State.RawDesign1.Domain1 : (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6) →
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) →
    (pool system token mint pda key : solana_pubkey.Pubkey) →
      (initial : AspisX2.account_write.AccountCopyV1) →
        (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
          (observations : AspisRefine.Pool.VaultCons.Observations1) →
            (before after : AspisX2.PhysicalAccountState) → Prop :=
fun writes exec pool system token mint pda key initial ts observations before after =>
  AspisRefine.Pool.VaultConfig.Split11.Initial11 token mint pda initial ∧
    AspisRefine.Pool.VaultConfig.Split11.Canonical11 pool pda ∧
      token ≠ system ∧
        (∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda key initial t) ∧
          List.Forall₂
              (AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 pool system token mint pda key initial) ts
              observations ∧
            AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after ∧
              before key = initial ∧
                ∀ t ∈ ts,
                  ∀ root ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root
def AspisRefine.State.RawSpend13.Target13 : (pool token key : solana_pubkey.Pubkey) →
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
    (observations : AspisRefine.Pool.VaultCons.Observations1) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool token key ts observations before after =>
  AspisRefine.State.RawSpend13.MarkerSafety13 pool ts ∧
    AspisRefine.State.RawDesign1.Solvency1 pool token key observations before after
def AspisRefine.State.RawSpend13.MarkerSafety13 : (pool : solana_pubkey.Pubkey) →
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) → Prop :=
fun pool ts =>
  (∀ t ∈ ts,
      ∀ root ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool root key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf) ∧
    List.Pairwise
      (fun earlier later =>
        ∀ (key : solana_pubkey.Pubkey) (first second : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool earlier key first →
            AspisRefine.State.RawSpend13.Spend1 pool later key second → False)
      (List.flatMap (fun t => t.1.instructions) ts)
def AspisRefine.State.RawDesign1.Solvency1 : (pool token key : solana_pubkey.Pubkey) →
  (observations : AspisRefine.Pool.VaultCons.Observations1) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool token key observations before after =>
  ∃ aBase aEnd,
    AspisRefine.Pool.VaultCons.vaultAmount1 (before key) = Option.some aBase ∧
      AspisRefine.Pool.VaultCons.vaultAmount1 (after key) = Option.some aEnd ∧
        aBase +
            AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
              (AspisRefine.Pool.VaultCons.Hybrid16.deposits16 pool token key) observations ≤
          aEnd +
            AspisRefine.Pool.VaultCons.Sequence17.sequenceSum17
              (AspisRefine.Pool.VaultCons.Hybrid16.debits16 pool token key) observations
def AspisRefine.State.RawSequence11.RootRows11 : (pool system : solana_pubkey.Pubkey) →
  AspisRefine.Payment.Execution21 → Prop :=
fun pool system x =>
  match x with
  | root@h:(AspisRefine.Payment.Execution21.call ix accounts signers b a Bool.true body) =>
    if ix.program_id = pool then AspisRefine.State.RawSequence11.PoolRows11 pool system ix accounts signers b a body
    else AspisRefine.State.RawForeign10.Rules10 pool ix.program_id root
  | x => True
def AspisRefine.State.RawSequence11.PoolRows11 : (pool system : solana_pubkey.Pubkey) →
  (ix : AspisX2.solana_instruction.Instruction) →
    (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
      (signers : List solana_pubkey.Pubkey) →
        (before after : AspisX2.PhysicalAccountState) → (body : AspisRefine.Payment.Execution21) → Prop :=
fun pool system ix accounts signers before after body =>
  ∃ (_ : AspisContracts.SdkTypeModels.poolPubkeyEq) (_ : AspisContracts.SdkTypeModels.poolPubkeyBytes) (_ :
    AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone) (_ :
    AspisContracts.SdkInstructionBuilders.unseededWritable6) (_ : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (_ : AspisContracts.SdkInstructionBuilders.createWithSeedWritable) (_ :
    AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable) (_ :
    AspisContracts.SdkInstructionBuilders.assignWithSeedWritable) (_ :
    AspisContracts.SdkInstructionBuilders.transferWritable),
    ∃ createExecute,
      ∃ (_ : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute),
        ∃ u s v w,
          ∃ (_ : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame u) (_ :
            AspisContracts.RuntimeCpi.poolInvokeSignedFrame s) (_ :
            AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6 s) (_ :
            AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6 s) (_ :
            AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6 u) (_ :
            AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute s) (_ :
            AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute s),
            ∃ VerifierAccepts response,
              ∃ (_ :
                AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
                  (AspisRefine.Pool.verifierInvocation VerifierAccepts response))
                (_ :
                AspisContracts.RuntimeCpi.poolInvokeFrame (AspisRefine.Pool.verifierInvocation VerifierAccepts response)
                  v),
                ∃ tokenExecute,
                  ∃ (_ : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo tokenExecute) (_ :
                    AspisContracts.RuntimeCpi.poolFrame tokenExecute s) (_ :
                    AspisContracts.AccountWriteBoundary.poolWriteData w) (_ :
                    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
                    (_ :
                    AspisContracts.RuntimePoolOutcome3 pool
                      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
                    (_ :
                    AspisContracts.RuntimeFaithfulPool6 pool accounts ix.data.slice u s v w
                      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
                    (_ : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (_ :
                    AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (_ :
                    AspisRefine.Pool.VaultConfig.Handlers12.SystemBuilders12) (_ :
                    AspisContracts.RUNTIME_CUSTODY21.poolForeign12 u s) (_ : AspisContracts.RuntimeCpi.readonly16 u) (_
                    :
                    ∀ (seeds : Aeneas.Std.Slice (Aeneas.Std.Slice (Aeneas.Std.Slice Aeneas.Std.U8))),
                      AspisContracts.RuntimeCpi.readonly16 fun ix infos => s ix infos seeds)
                    (_ : AspisContracts.RuntimeCpi.readonly16 v) (_ :
                    AspisX2.solana_sdk_ids.system_program.id = Aeneas.Std.Result.ok system) (_ :
                    AspisContracts.EntryOwner accounts
                      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)),
                    True
def AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16 : (pool system token mint pda key :
    solana_pubkey.Pubkey) →
  (initial : AspisX2.account_write.AccountCopyV1) →
    (t : AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
      (rss : List (List AspisRefine.Pool.VaultCons.Receipt1)) → Prop :=
fun pool system token mint pda key initial t rss =>
  List.Forall₂
    (fun r rs => AspisRefine.Pool.VaultCons.Hybrid16.AmountEvidence16 pool system token mint pda key initial r.1 rs) t.2
    rss
def AspisRefine.Payment.ConcreteVerifierAccepts : (dc : AspisRefine.Payment.DataCells) →
  (lc : AspisRefine.Payment.LamportCells) → AspisRefine.Pool.VerifierAcceptance :=
fun dc lc instruction accounts returned =>
  ∃ owned slot bytes resultData,
    AspisRefine.Payment.paymentOwnedEntry (AspisRefine.Payment.paymentCpiEntry dc lc accounts) =
        Aeneas.Std.Result.ok (owned, slot) ∧
      AspisX1.r1_pool_adapter.owned.stage2_owned instruction.program_id owned instruction.data.slice slot =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok bytes) ∧
        AspisX1.r1_pool_adapter.process instruction.program_id (AspisRefine.Payment.paymentCpiEntry dc lc accounts)
              instruction.data.slice =
            Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some bytes)) ∧
          AspisX1.process_r1_cost_probe_instruction instruction.program_id
                (AspisRefine.Payment.paymentCpiEntry dc lc accounts) instruction.data.slice =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
            returned = Option.some (instruction.program_id, resultData) ∧ ↑resultData.slice = ↑bytes
def AspisCampaign.Nullifier.Extracted : (D : AspisR1.LiteralByteProtocol.Decoder) →
  (item : AspisCampaign.Submission) →
    (coin : AspisR1.GSConcreteByteDecoderBank.RawCoins) →
      (p : AspisCampaign.Nullifier.Public) → (w : AspisR1.SpendRelation.Wspend) → Prop :=
fun D item coin p w =>
  AspisR1.RawCutWordsFromRunPublicValidBin.runDecodedPublic (AspisCampaign.extractionView D item) = Option.some p ∧
    AspisR1.RawRecordedPublicSpendExtractorBin.extract (AspisCampaign.extractionView D item) coin = Option.some w
def AspisCampaign.Nullifier.NoteCommitmentCollision : (p q : AspisCampaign.Nullifier.Public) →
  (w z : AspisR1.SpendRelation.Wspend) → Prop :=
fun p q w z =>
  AspisCampaign.Nullifier.note p w = AspisCampaign.Nullifier.note q z ∧
    ¬(R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧ ↑↑w.inputValue = ↑↑z.inputValue ∧ p.assetId = q.assetId ∧ w.salt = z.salt)
def AspisCampaign.Nullifier.OwnerKeyCollision : (w z : AspisR1.SpendRelation.Wspend) → Prop :=
fun w z => w.sk ≠ z.sk ∧ R0P.ownerKey w.sk = R0P.ownerKey z.sk
AspisRefine.State.RawSpend13.withdrawal_is_spend13 : ∀ (pool : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (h : AspisRefine.State.RawDesign1.Withdrawal1 pool root key nf), AspisRefine.State.RawSpend13.Spend1 pool root key nf
'AspisRefine.State.RawSpend13.withdrawal_is_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawSpend13.transfer_is_spend13 : ∀ (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21) (program : ix.program_id = pool)
  (tag : List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8]) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (a : AspisX2.solana_account_info.AccountInfo)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (request :
    inputs.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer pub)
  (plan :
    AspisX2.pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok layout))
  (index : accounts.index_usize layout.marker_index = Aeneas.Std.Result.ok a),
  AspisRefine.State.RawSpend13.Spend1 pool
    (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) a.key pub.nullifier
'AspisRefine.State.RawSpend13.transfer_is_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawSpend13.f8_from_domain13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r),
  AspisRefine.State.RawSpend13.MarkerSafety13 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf → AspisRefine.State.RawDesign1.Recorded1 pool after key nf
'AspisRefine.State.RawSpend13.f8_from_domain13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.attempts_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows :
    ∀ t ∈ ts,
      t.1.committed = Bool.true → ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (atomic : ∀ t ∈ ts, t.1.committed = Bool.false → AspisContracts.RuntimeAtomic6 t.1)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.Interval13 pool (AspisRefine.State.RawSpend13.committedRoots13 ts) before after
'AspisRefine.State.RawSpend13.attempts_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.primitives13 : ∀ (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (spend : AspisRefine.State.RawSpend13.Spend1 pool root key nf), AspisRefine.State.RawFinal12.Primitives12 pool root
'AspisRefine.State.RawSpend13.primitives13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.publication13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (spend : AspisRefine.State.RawSpend13.Spend1 pool root key nf),
  ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool root nf decoded
'AspisRefine.State.RawSpend13.publication13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.state_solvency13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  AspisRefine.State.RawSpend13.Target13 pool token vault ts observations before after ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
              ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool r nf decoded
'AspisRefine.State.RawSpend13.state_solvency13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.extracted_same_nullifier13 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (item₁ item₂ : AspisCampaign.Submission) (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
  (p q : AspisCampaign.Nullifier.Public) (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1)
  (published₁ : AspisRefine.State.RawSpend13.PublishedRoot13 pool first nf₁ p)
  (published₂ : AspisRefine.State.RawSpend13.PublishedRoot13 pool second nf₂ q)
  (extracted₁ : AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w)
  (extracted₂ : AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z)
  (same : AspisRefine.State.RawFinal12.SameNote12 p q w z)
  (binding :
    ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨ AspisCampaign.Nullifier.OwnerKeyCollision w z)),
  nf₁ = nf₂
'AspisRefine.State.RawSpend13.extracted_same_nullifier13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.State.RawSpend13.equal_marker13 : ∀ (pool system : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21)
  (rows₁ : AspisRefine.State.RawSequence11.RootRows11 pool system first)
  (rows₂ : AspisRefine.State.RawSequence11.RootRows11 pool system second)
  (scope : AspisRefine.State.RawFinal12.SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (spend₁ : AspisRefine.State.RawSpend13.Spend1 pool first key₁ nf)
  (spend₂ : AspisRefine.State.RawSpend13.Spend1 pool second key₂ nf), key₁ = key₂
'AspisRefine.State.RawSpend13.equal_marker13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.no_double_spend_solvency13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  AspisRefine.State.RawSpend13.Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts,
        ∀ r ∈ t.1.instructions,
          ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
            AspisRefine.State.RawSpend13.Spend1 pool r key nf →
              AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
                ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool r nf decoded) ∧
      ∀ (prior between suffix : List AspisRefine.Payment.Execution21) (first second : AspisRefine.Payment.Execution21),
        List.flatMap (fun t => t.1.instructions) ts = prior ++ first :: (between ++ second :: suffix) →
          AspisRefine.State.RawFinal12.SameScope12 first second →
            ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawSpend13.Spend1 pool first key₁ nf₁ →
                AspisRefine.State.RawSpend13.Spend1 pool second key₂ nf₂ →
                  ∃ p q,
                    AspisRefine.State.RawSpend13.PublishedRoot13 pool first nf₁ p ∧
                      AspisRefine.State.RawSpend13.PublishedRoot13 pool second nf₂ q ∧
                        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
                          (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
                          (w z : AspisR1.SpendRelation.Wspend),
                          AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w →
                            AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z →
                              AspisRefine.State.RawFinal12.SameNote12 p q w z →
                                ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨
                                      AspisCampaign.Nullifier.OwnerKeyCollision w z) →
                                  False
'AspisRefine.State.RawSpend13.no_double_spend_solvency13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.empty_interval13 : ∀ (pool : solana_pubkey.Pubkey)
  (before after : AspisX2.PhysicalAccountState)
  (preserve :
    ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool after key nf),
  AspisRefine.State.RawSpend13.Interval13 pool [] before after
'AspisRefine.State.RawSpend13.empty_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawSpend13.compose_interval13 : ∀ (pool : solana_pubkey.Pubkey)
  (xs ys : List AspisRefine.Payment.Execution21) (a b c : AspisX2.PhysicalAccountState)
  (left : AspisRefine.State.RawSpend13.Interval13 pool xs a b)
  (right : AspisRefine.State.RawSpend13.Interval13 pool ys b c),
  AspisRefine.State.RawSpend13.Interval13 pool (xs ++ ys) a c
'AspisRefine.State.RawSpend13.compose_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawSpend13.root_interval13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (r : AspisRefine.Payment.Execution21) (success : r.RootSuccess)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : AspisRefine.State.RawSequence11.RootRows11 pool system r),
  AspisRefine.State.RawSpend13.Interval13 pool [r] r.pre r.post
'AspisRefine.State.RawSpend13.root_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.roots_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (roots : List AspisRefine.Payment.Execution21) (success : ∀ r ∈ roots, r.RootSuccess)
  (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ r ∈ roots, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState) (thread : AspisRefine.Payment.Thread21 roots before after),
  AspisRefine.State.RawSpend13.Interval13 pool roots before after
'AspisRefine.State.RawSpend13.roots_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.committed_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.Interval13 pool (List.flatMap (fun t => t.1.instructions) ts) before after
'AspisRefine.State.RawSpend13.committed_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.f8_marker_safety13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.MarkerSafety13 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf → AspisRefine.State.RawDesign1.Recorded1 pool after key nf
'AspisRefine.State.RawSpend13.f8_marker_safety13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.failed_interval13 : ∀ (pool : solana_pubkey.Pubkey) (t : AspisRefine.Payment.Transaction21)
  (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = Bool.false),
  AspisRefine.State.RawSpend13.Interval13 pool [] t.before t.after
'AspisRefine.State.RawSpend13.failed_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
AspisRefine.State.RawSpend13.published_projection13 : ∀ (pool : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
  (h : AspisRefine.State.RawSpend13.PublishedRoot13 pool root nf decoded),
  AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧ ∀ x ∈ ↑nf, AspisRefine.CanonM31 x
'AspisRefine.State.RawSpend13.published_projection13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.State.RawSpend13.terminal_published13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (neRow : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (slot : Aeneas.Std.U64)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1)
  (pub : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
  (request : inputs.request.public = pub) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (nullEq : pub.nullifier = Aeneas.Std.Result.ok nf)
  (h :
    AspisX2.pair_forest.verify_terminal_v1
        AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1 pool
        accounts inputs layout slot () =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, ())),
  ∃ decoded, AspisRefine.State.RawSpend13.Published13 pool accounts data nf decoded
'AspisRefine.State.RawSpend13.terminal_published13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
AspisRefine.State.RawSpend13.raw_published13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ∃ decoded, AspisRefine.State.RawSpend13.Published13 pool accounts ix.data.slice nf decoded
'AspisRefine.State.RawSpend13.raw_published13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.result_transfer13 : ∀
  (common : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
  (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
  (h :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.PrivateTransfer common
          pub)
        result =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  result.nullifier = pub.nullifier
'AspisRefine.State.RawSpend13.result_transfer13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
AspisRefine.State.RawSpend13.checked_spend_nullifier13 : ∀
  (common : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
  (payment : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
  (statement : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1)
  (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
  (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (hs : AspisRefine.Pool.terminalStatement common payment = Aeneas.Std.Result.ok statement)
  (hn : payment.nullifier = Aeneas.Std.Result.ok nf)
  (checked :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        statement result =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  result.nullifier = nf
'AspisRefine.State.RawSpend13.checked_spend_nullifier13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
AspisRefine.State.RawSpend13.f6_spend13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (complete :
    AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body)
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (rows :
    AspisRefine.State.RawSequence11.RootRows11 pool system
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (spend :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ¬AspisRefine.State.Occupied pool before key ∧
    AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
      ∃ master,
        accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
          AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
'AspisRefine.State.RawSpend13.f6_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.spend_selection13 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ¬AspisRefine.State.Occupied pool before key ∧
    ∃ master,
      accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
        AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
'AspisRefine.State.RawSpend13.spend_selection13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.equal_spends13 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (master₁ master₂ : AspisX2.solana_account_info.AccountInfo)
  (index₁ : accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁)
  (index₂ : accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂) (scope : master₁.key = master₂.key)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawSpend13.equal_spends13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
AspisRefine.State.RawSpend13.root_step13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (root : AspisRefine.Payment.Execution21) (success : root.RootSuccess)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
  (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root),
  (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool root.pre key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf) ∧
    ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawSpend13.Spend1 pool root key nf →
        ¬AspisRefine.State.Occupied pool root.pre key ∧ AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf
'AspisRefine.State.RawSpend13.root_step13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

## Source and axiom ledger

### AspisStateRawSpendScope13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendScope13.lean`, SHA256 `d96dd4e7371b3f617a48813ab24d594967fd53854d75ec712b86a2f90a98754d`, attempt `STATE-RAW-r13-AspisStateRawSpendScope13-1795003461474638000`.

Declarations: `f6_spend13` :11.

Compiled output / axiom audit:

```text
f6_spend13 : ∀ (writes : Writes6) (exec : Exec6) (pool system : solana_pubkey.Pubkey),
  pool ≠ system →
    ∀ (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
      (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState) (body : Execution21),
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
          (Execution21.call ix accounts signers before after true body)
          (Execution21.call ix accounts signers before after true body) →
        RootRows11 pool system (Execution21.call ix accounts signers before after true body) →
          ∀ (key : solana_pubkey.Pubkey) (nf : Nullifier1),
            Spend1 pool (Execution21.call ix accounts signers before after true body) key nf →
              ¬Occupied pool before key ∧
                Recorded1 pool after key nf ∧
                  ∃ master,
                    accounts.index_usize 0#usize = Result.ok master ∧ RawAdmission9.Address9 pool master.key nf key
'AspisRefine.State.RawSpend13.f6_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 account_write.invoke_copy_two_v1,
 account_write.invoke_copy_v1,
 account_write.invoke_for_return_data_v1,
 account_write.invoke_signed_copy_owner_and_account_v1,
 account_write.invoke_signed_copy_two_v1,
 account_write.invoke_signed_copy_v1,
 account_write.write_account_data_v1,
 processor.runtime_stack_height_v1,
 solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_is_empty,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_hash.Hash.to_bytes,
 solana_program.program.invoke,
 solana_program.program.invoke_signed,
 solana_program.program.set_return_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.create_with_seed,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.from_str_const,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 solana_rent.Rent.is_exempt,
 solana_rent.Rent.minimum_balance,
 solana_sdk_ids.bpf_loader.id,
 solana_sdk_ids.loader_v4.id,
 solana_sdk_ids.native_loader.id,
 solana_sdk_ids.system_program.id,
 solana_system_interface.instruction.allocate,
 solana_system_interface.instruction.allocate_with_seed,
 solana_system_interface.instruction.assign,
 solana_system_interface.instruction.assign_with_seed,
 solana_system_interface.instruction.create_account,
 solana_system_interface.instruction.create_account_with_seed,
 solana_system_interface.instruction.transfer,
 BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 Slice.Insts.CoreCmpPartialEqArray.eq,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 alloc.vec.Vec.into_boxed_slice,
 core.array.Array.each_ref,
 core.array.Array.map,
 core.bool.Bool.then_some,
 core.option.Option.as_ref,
 core.option.Option.unwrap_or_default,
 core.result.Result.and_then,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 core.result.Result.ok,
 core.slice.Slice.chunks,
 core.slice.iter.Chunks,
 core.str.converts.from_utf8,
 core.str.error.Utf8Error,
 solana_account_info.AccountInfo.impl.lamports,
 solana_instruction.account_meta.AccountMeta.new,
 solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendFinal13

/-! F6's admission/address/physical-record conjunction for any Spend1 tuple.
The complete trace and RootRows11 are unchanged; no endpoint fact is assumed. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open RawDesign1 RawSequence11

theorem f6_spend13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (ix : solana_instruction.Instruction) (accounts : Slice solana_account_info.AccountInfo)
    (signers : List solana_pubkey.Pubkey) (before after : PhysicalAccountState) (body : Execution21)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec
      (.call ix accounts signers before after true body) (.call ix accounts signers before after true body))
    (rows : RootRows11 pool system (.call ix accounts signers before after true body))
    (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ Recorded1 pool after key nf ∧
    ∃ master, Slice.index_usize accounts 0#usize = .ok master ∧
      RawAdmission9.Address9 pool master.key nf key := by
  have step := root_step13 writes exec pool system distinct
    (.call ix accounts signers before after true body) (by trivial) complete rows
  obtain ⟨eqRow,bytesRow,sliceEq,borrow,outcome,owners,_⟩ :=
    primitives13 pool system _ rows key nf spend
  have address := spend_selection13 eqRow bytesRow sliceEq pool ix accounts signers before after body
    outcome owners borrow key nf spend
  exact ⟨(step.2 key nf spend).1,(step.2 key nf spend).2,address.2⟩

#check @f6_spend13
#print axioms f6_spend13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendCases13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendCases13.lean`, SHA256 `6f8382aa63b050b61d140a2a15291dc1cf4663522aa263ec3eefca530e288e54`, attempt `STATE-RAW-r13-AspisStateRawSpendCases13-1795003427867749000`.

Declarations: `withdrawal_is_spend13` :11, `transfer_is_spend13` :28.

Compiled output / axiom audit:

```text
withdrawal_is_spend13 : ∀ (pool : solana_pubkey.Pubkey) (root : Execution21) (key : solana_pubkey.Pubkey)
  (nf : Nullifier1), Withdrawal1 pool root key nf → Spend1 pool root key nf
transfer_is_spend13 : ∀ (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
  (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
  (before after : PhysicalAccountState) (body : Execution21),
  ix.program_id = pool →
    List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8] →
      ∀ (inputs : pair_forest.TerminalInputsV1)
        (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
        (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo),
        pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = Result.ok (core.result.Result.Ok inputs) →
          inputs.request.public =
              aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.PrivateTransfer pub →
            pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
                Result.ok (core.result.Result.Ok layout) →
              accounts.index_usize layout.marker_index = Result.ok a →
                Spend1 pool (Execution21.call ix accounts signers before after true body) a.key pub.nullifier
'AspisRefine.State.RawSpend13.withdrawal_is_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.bool.Bool.then_some,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawSpend13.transfer_is_spend13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 alloc.rc.Rc,
 core.cell.Ref,
 core.cell.RefCell,
 solana_account_info.AccountInfo.data_len,
 solana_account_info.AccountInfo.try_borrow_data,
 solana_pubkey.Pubkey.create_program_address,
 solana_pubkey.Pubkey.find_program_address,
 solana_pubkey.Pubkey.new_from_array,
 solana_pubkey.Pubkey.to_bytes,
 Slice.Insts.CoreCmpPartialEqArray.ne,
 core.bool.Bool.then_some,
 core.option.Option.unwrap_or_default,
 core.result.Result.is_err,
 core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpend13

/-! Constructor coverage of the observation predicate, not the next round's
classification of arbitrary successful raw ASQ8 calls. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open RawDesign1

/-- The accepted withdrawal-only predicate embeds without changing its trace. -/
theorem withdrawal_is_spend13 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (h : Withdrawal1 pool root key nf) : Spend1 pool root key nf := by
  cases root with
  | atom b a => cases h
  | seq a b => cases h
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases h
    | true =>
      obtain ⟨program,tag,inputs,pub,layout,a,load,request,nfeq,plan,index,keyeq⟩ := h
      refine ⟨program,tag,inputs,layout,a,load,?_,plan,index,keyeq⟩
      rw [request]
      exact congrArg Result.ok nfeq

/-- Transfers use the same source loader/planner and actual selected marker.
No equality with a withdrawal payload, output or publication is required. -/
theorem transfer_is_spend13
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (program : ix.program_id = pool)
    (tag : ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8])
    (inputs : pair_forest.TerminalInputsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs))
    (request : inputs.request.public = .PrivateTransfer pub)
    (plan : pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints = .ok (.Ok layout))
    (index : Slice.index_usize accounts layout.marker_index = .ok a) :
    Spend1 pool (.call ix accounts signers before after true body) a.key pub.nullifier := by
  refine ⟨program,tag,inputs,layout,a,load,?_,plan,index,rfl⟩
  rw [request]
  rfl

#check @withdrawal_is_spend13
#check @transfer_is_spend13
#print axioms withdrawal_is_spend13
#print axioms transfer_is_spend13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendPublished13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendPublished13.lean`, SHA256 `eb5dff0e0e673ba51a94643408dbe0b3d9b7d0dc0879f3858a15fca4b3c38927`, attempt `STATE-RAW-r13-AspisStateRawSpendPublished13-1795003380819873000`.

Declarations: `published_projection13` :60, `terminal_published13` :78, `raw_published13` :124.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSpend13.published_projection13 : ∀ (pool : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
  (h : AspisRefine.State.RawSpend13.PublishedRoot13 pool root nf decoded),
  AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧ ∀ x ∈ ↑nf, AspisRefine.CanonM31 x
AspisRefine.State.RawSpend13.terminal_published13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (neRow : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (pool : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (data : Aeneas.Std.Slice Aeneas.Std.U8) (inputs : AspisX2.pair_forest.TerminalInputsV1)
  (load :
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs))
  (layout : AspisX2.pair_forest.PairForestSpendLayoutV1) (slot : Aeneas.Std.U64)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1)
  (pub : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1)
  (request : inputs.request.public = pub) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (nullEq : pub.nullifier = Aeneas.Std.Result.ok nf)
  (h :
    AspisX2.pair_forest.verify_terminal_v1 hostInst pool accounts inputs layout slot () =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, ())),
  ∃ decoded, AspisRefine.State.RawSpend13.Published13 pool accounts data nf decoded
AspisRefine.State.RawSpend13.raw_published13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ∃ decoded, AspisRefine.State.RawSpend13.Published13 pool accounts ix.data.slice nf decoded
'AspisRefine.State.RawSpend13.published_projection13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
'AspisRefine.State.RawSpend13.terminal_published13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
'AspisRefine.State.RawSpend13.raw_published13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendResult13
import AspisSemanticPublicDomains

noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open RawNullifier12
open aspis_statement.pool_v1.pair_forest_terminal
open AspisRefine.Pool.VaultCons.Trace6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostInst" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1

/-- Outputs retain the exact emitted return-buffer run and its InputImage,
not a supplied model public or nullifier join. -/
def Published13 (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) : Prop :=
  ∃ (inputs : pair_forest.TerminalInputsV1)
    (requestPub : PoolV1PairForestTerminalPaymentV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64)
    (verified : pair_forest.TerminalVerifiedV1) (common : PoolV1PairForestTerminalCommonV1)
    (statement : PoolV1PairForestTerminalStatementV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (dc : DataCells) (lc : LamportCells) (returned : alloc.vec.Vec U8)
    (bytes : Array U8 792#usize)
    (s : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1)
    (pub : AspisRefine.Semantic.EmittedPublic) (proof : Slice U8)
    (mpub : AspisRefine.Semantic.ModelPublic),
    pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) ∧
    inputs.request.public = requestPub ∧ requestPub.nullifier = .ok nf ∧
    pair_forest.verify_terminal_v1 hostInst pool accounts inputs layout slot () = .ok (.Ok verified,()) ∧
    terminalStatement common inputs.request.public = .ok statement ∧
    validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement verified.authenticated.value = .ok (.Ok ()) ∧
    decode_pool_v1_pair_forest_terminal_result_v1 returned.slice = .ok (.Ok verified.authenticated.value) ∧
    account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (ix.program_id,returned))) ∧
    returned.slice.val = bytes.val ∧
    AspisX1.r1_pool_adapter.process ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok (some bytes)) ∧
    AspisX1.process_r1_cost_probe_instruction ix.program_id (paymentCpiEntry dc lc infos) ix.data.slice = .ok (.Ok ()) ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub ∧
    AspisRefine.Semantic.absPublic pub = .ok (some mpub) ∧
    AspisR1.SemanticPublicWire.parsePublic mpub.pubBytes = some decoded ∧
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_result_v1
      (AspisRefine.Adapter.statementResult s) = .ok (.Ok bytes) ∧
    AspisX1.set_return_data_v1 (Array.to_slice bytes) = .ok () ∧
    (AspisRefine.Adapter.statementResult s).nullifier = nf ∧
    AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧
    (∀ x ∈ nf.val, AspisRefine.CanonM31 x) ∧
    ∀ input, AspisRefine.Stage2.InputImage pub proof input → input.statement = mpub

/-- Bind the publication to the accounts/data FROM this original raw root. -/
def PublishedRoot13 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) : Prop :=
  match root with
  | .call _ accounts _ _ _ true _ =>
    match root with
    | .call ix _ _ _ _ _ _ => Published13 pool accounts ix.data.slice nf decoded
    | _ => False
  | _ => False

/-- Projection of a proved publication, used only after F9 is applied. -/
theorem published_projection13 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (h : PublishedRoot13 pool root nf decoded) :
    AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧
      ∀ x ∈ nf.val, AspisRefine.CanonM31 x := by
  cases root with
  | atom b a => cases h
  | seq a b => cases h
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases h
    | true =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,join,canon,_⟩ := h
      exact ⟨join,canon⟩

/-- Same checked buffer: decoder determinism identifies the Pool result with
NULLIFIER round 3's native result; actual validation binds its nullifier to
THIS loaded request. No nullifier equality is a premise. -/
theorem terminal_published13
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neRow : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (pub : PoolV1PairForestTerminalPaymentV1)
    (request : inputs.request.public = pub)
    (nf : RawDesign1.Nullifier1) (nullEq : pub.nullifier = .ok nf)
    (h : pair_forest.verify_terminal_v1 hostInst pool accounts inputs layout slot () = .ok (.Ok verified,())) :
    ∃ decoded, Published13 pool accounts data nf decoded := by
  obtain ⟨_,b,selected,metas,infos,sent,returned,common,statement,_,_,_,invoked,statementEq,checked,decodedPool⟩ :=
    terminal_decoded12 (verifierInvocation (ConcreteVerifierAccepts dc lc) response) boundary eqRow neRow
      pool accounts inputs layout slot () () verified h
  have accepted := verifierInvocation_accepts (ConcreteVerifierAccepts dc lc) response _ _ none _ invoked
  obtain ⟨owned,current,bytes,resultData,_,_,hp,success,visible,byteEq⟩ := accepted
  have retEq := congrArg Prod.snd (Option.some.inj visible)
  change returned = resultData at retEq
  subst resultData
  obtain ⟨s,nativePub,proof,mpub,decoded,hs,_,encoded,set,ha,parse,_,nullifier,image⟩ :=
    AspisRefine.PublishedNullifier.returned_nullifier_model selected (paymentCpiEntry dc lc infos) sent.slice bytes hp success
  have views : returned.slice = Array.to_slice bytes := by
    apply Slice.ext
    simpa only [Array.to_slice,Slice.from_val] using byteEq
  have decodedSame := decodedPool
  rw [views] at decodedPool
  have resultEq := core.result.Result.Ok.inj (Result.ok_injective
    (decodedPool.symm.trans (Codecs.result_codec_roundtrip neRow _ bytes encoded)))
  have nfChecked := checked_spend_nullifier13 common pub statement verified.authenticated.value nf
    (by rw [← request]; exact statementEq) nullEq checked
  have nativeNf : (AspisRefine.Adapter.statementResult s).nullifier = nf := by
    rw [resultEq] at nfChecked
    exact nfChecked
  have canon := statement_canonical12 s nativePub mpub hs ha
  refine ⟨decoded,inputs,pub,layout,slot,verified,common,statement,_,infos,dc,lc,returned,bytes,s,nativePub,proof,mpub,
    load,request,nullEq,h,statementEq,checked,decodedSame,?_,byteEq,hp,success,hs,ha,parse,encoded,set,nativeNf,?_,?_,image⟩
  · rw [boundary]; exact invoked
  · rw [← nativeNf]; exact nullifier
  · rw [← nativeNf]; exact canon

/-- F9 at the original F6 raw root. Source success is obtained from the
adopted same-frame outcome, never supplied as an independent observation. -/
theorem raw_published13
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (withdrawal : Spend1 pool (.call ix accounts signers before after true body) key nf) :
    ∃ decoded, Published13 pool accounts ix.data.slice nf decoded := by
  obtain ⟨program,tag,inputs,layout,a,load,nullEq,_,_,_⟩ := withdrawal
  obtain ⟨_,log,computed⟩ := outcome program rfl
  obtain ⟨slot,rent,runSource⟩ := RawPool8.terminal_dispatch8 sliceEq pool accounts ix.data.slice log computed tag
  have simulation := AspisRefine.Pool.Combined30.run_simulation solana pool accounts ix.data.slice slot rent () []
  unfold AspisRefine.Pool.Logged28.Projects at simulation
  rw [runSource] at simulation
  simp only [bind_ok] at simulation
  have plain : pair_forest.process_pair_forest_terminal_v1 solana pool accounts ix.data.slice slot rent () = .ok (.Ok (),()) := simulation.symm
  obtain ⟨hostOut,hh⟩ := terminal_process_call solana pool accounts ix.data.slice slot rent () () plain
  obtain ⟨i,l,m,p,c,r1,r2,h1,v,master,image,load',_,verify,_,_,_,_⟩ :=
    terminal_handler_calls solana hostInst pool accounts ix.data.slice slot rent () () () hostOut hh
  have ie := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans load))
  subst i
  cases h1
  obtain ⟨decoded,published⟩ := terminal_published13 dc lc response boundary eqRow sliceNe pool accounts ix.data.slice inputs load l slot v inputs.request.public rfl nf nullEq verify
  exact ⟨decoded,published⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @published_projection13
#check @terminal_published13
#check @raw_published13
#print axioms published_projection13
#print axioms terminal_published13
#print axioms raw_published13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendSelection13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendSelection13.lean`, SHA256 `f7f4d008918f741515f16265a8b54223e98d0063ded0f83222ba84c79892a940`, attempt `STATE-RAW-r13-AspisStateRawSpendSelection13-1795003205074628000`.

Declarations: `spend_selection13` :13, `equal_spends13` :45.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSpend13.spend_selection13 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix : AspisX2.solana_instruction.Instruction) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers : List solana_pubkey.Pubkey) (before after : AspisX2.PhysicalAccountState)
  (body : AspisRefine.Payment.Execution21)
  (outcome :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (entryOwner :
    AspisContracts.EntryOwner accounts
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body))
  (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before key).copied_data.deref)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ¬AspisRefine.State.Occupied pool before key ∧
    ∃ master,
      accounts.index_usize 0#usize = Aeneas.Std.Result.ok master ∧
        AspisRefine.State.RawAdmission9.Address9 pool master.key nf key
AspisRefine.State.RawSpend13.equal_spends13 : ∀ (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq) (pool : solana_pubkey.Pubkey)
  (ix₁ ix₂ : AspisX2.solana_instruction.Instruction)
  (accounts₁ accounts₂ : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (signers₁ signers₂ : List solana_pubkey.Pubkey) (before₁ after₁ before₂ after₂ : AspisX2.PhysicalAccountState)
  (body₁ body₂ : AspisRefine.Payment.Execution21)
  (outcome₁ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (outcome₂ :
    AspisContracts.RuntimePoolOutcome3 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (owners₁ :
    AspisContracts.EntryOwner accounts₁
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁))
  (owners₂ :
    AspisContracts.EntryOwner accounts₂
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂))
  (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₁ key).copied_data.deref)
  (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes fun key => (before₂ key).copied_data.deref)
  (master₁ master₂ : AspisX2.solana_account_info.AccountInfo)
  (index₁ : accounts₁.index_usize 0#usize = Aeneas.Std.Result.ok master₁)
  (index₂ : accounts₂.index_usize 0#usize = Aeneas.Std.Result.ok master₂) (scope : master₁.key = master₂.key)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
  (withdrawal₁ :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix₁ accounts₁ signers₁ before₁ after₁ Bool.true body₁) key₁ nf)
  (withdrawal₂ :
    AspisRefine.State.RawSpend13.Spend1 pool
      (AspisRefine.Payment.Execution21.call ix₂ accounts₂ signers₂ before₂ after₂ Bool.true body₂) key₂ nf),
  key₁ = key₂
'AspisRefine.State.RawSpend13.spend_selection13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.equal_spends13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpend13

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
/-- Any Withdrawal1 tuple on this successful raw frame is the tuple selected
by the source, with admission and address provenance at its actual entry. -/
theorem spend_selection13
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey) (ix : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (signers : List solana_pubkey.Pubkey)
    (before after : PhysicalAccountState) (body : Execution21)
    (outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
    (entryOwner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body))
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (key : solana_pubkey.Pubkey) (nf : RawDesign1.Nullifier1)
    (withdrawal : Spend1 pool (.call ix accounts signers before after true body) key nf) :
    ¬ Occupied pool before key ∧ ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧ RawAdmission9.Address9 pool master.key nf key := by
  obtain ⟨program,tag,inputs,layout,account,load,nullifier,plan,index,keyEq⟩ := withdrawal
  obtain ⟨i,l,a,n,m,load',plan',index',null',masterIndex,admission,address⟩ :=
    RawAdmission9.raw_selection9 eqRow bytesRow sliceEq pool ix accounts signers before after body program tag outcome entryOwner borrow
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (load'.symm.trans load))
  subst i
  have layoutEq := core.result.Result.Ok.inj (Result.ok_injective (plan'.symm.trans plan))
  subst l
  have accountEq := Result.ok_injective (index'.symm.trans index)
  subst a
  have nfEq := Result.ok_injective (null'.symm.trans nullifier)
  subst n
  subst key
  exact ⟨admission,m,masterIndex,address⟩

/-- Equal request nullifiers at two actual successful raw withdrawals with
the same authenticated index-zero master and program select the SAME key.
Address determinism is stronger than requiring deployment equality:
deployment is not an extra marker seed. -/
theorem equal_spends13
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (pool : solana_pubkey.Pubkey)
    (ix₁ ix₂ : solana_instruction.Instruction)
    (accounts₁ accounts₂ : Slice solana_account_info.AccountInfo)
    (signers₁ signers₂ : List solana_pubkey.Pubkey)
    (before₁ after₁ before₂ after₂ : PhysicalAccountState) (body₁ body₂ : Execution21)
    (outcome₁ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (outcome₂ : AspisContracts.RuntimePoolOutcome3 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (owners₁ : AspisContracts.EntryOwner accounts₁ (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁))
    (owners₂ : AspisContracts.EntryOwner accounts₂ (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂))
    (borrow₁ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₁ key).copied_data.deref))
    (borrow₂ : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before₂ key).copied_data.deref))
    (master₁ master₂ : solana_account_info.AccountInfo)
    (index₁ : Slice.index_usize accounts₁ 0#usize = .ok master₁)
    (index₂ : Slice.index_usize accounts₂ 0#usize = .ok master₂)
    (scope : master₁.key = master₂.key)
    (nf : RawDesign1.Nullifier1) (key₁ key₂ : solana_pubkey.Pubkey)
    (withdrawal₁ : Spend1 pool (.call ix₁ accounts₁ signers₁ before₁ after₁ true body₁) key₁ nf)
    (withdrawal₂ : Spend1 pool (.call ix₂ accounts₂ signers₂ before₂ after₂ true body₂) key₂ nf) :
    key₁ = key₂ := by
  obtain ⟨_,m₁,hm₁,a₁⟩ := spend_selection13 eqRow bytesRow sliceEq pool ix₁ accounts₁ signers₁ before₁ after₁ body₁ outcome₁ owners₁ borrow₁ key₁ nf withdrawal₁
  obtain ⟨_,m₂,hm₂,a₂⟩ := spend_selection13 eqRow bytesRow sliceEq pool ix₂ accounts₂ signers₂ before₂ after₂ body₂ outcome₂ owners₂ borrow₂ key₂ nf withdrawal₂
  have same₁ := Result.ok_injective (hm₁.symm.trans index₁)
  have same₂ := Result.ok_injective (hm₂.symm.trans index₂)
  subst m₁
  subst m₂
  rw [← scope] at a₂
  exact RawAdmission9.same_address9 pool master₁.key nf key₁ key₂ a₁ a₂

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @spend_selection13
#check @equal_spends13
#print axioms spend_selection13
#print axioms equal_spends13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendFinal13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendFinal13.lean`, SHA256 `c63ab9a1a036c727554e7e05ce94942bd020b4ff7fab6abfa4c9e938eab33b44`, attempt `STATE-RAW-r13-AspisStateRawSpendFinal13-1795003405928374000`.

Declarations: `primitives13` :17, `publication13` :33, `state_solvency13` :57, `extracted_same_nullifier13` :83, `equal_marker13` :100, `no_double_spend_solvency13` :129.

Compiled output / axiom audit:

```text
def AspisRefine.State.RawFinal12.openedNote12 : (p : AspisCampaign.Nullifier.Public) →
  (w : AspisR1.SpendRelation.Wspend) →
    R0P.Digest AspisV8R15.ExactTowerBase.M31Exact ×
      AspisV8R15.ExactTowerBase.M31Exact ×
        AspisV8R15.ExactTowerBase.M31Exact × R0P.Digest AspisV8R15.ExactTowerBase.M31Exact :=
fun p w => (R0P.ownerKey w.sk, ↑↑w.inputValue, p.assetId, w.salt)
def AspisRefine.State.RawFinal12.SameNote12 : (p q : AspisCampaign.Nullifier.Public) →
  (w z : AspisR1.SpendRelation.Wspend) → Prop :=
fun p q w z => AspisRefine.State.RawFinal12.openedNote12 p w = AspisRefine.State.RawFinal12.openedNote12 q z
def AspisRefine.State.RawFinal12.SameScope12 : AspisRefine.Payment.Execution21 →
  AspisRefine.Payment.Execution21 → Prop :=
fun x x_1 =>
  match x, x_1 with
  | AspisRefine.Payment.Execution21.call ix a signers before tentative Bool.true body,
    AspisRefine.Payment.Execution21.call ix_1 b signers_1 before_1 tentative_1 Bool.true body_1 =>
    ∃ m n,
      a.index_usize 0#usize = Aeneas.Std.Result.ok m ∧ b.index_usize 0#usize = Aeneas.Std.Result.ok n ∧ m.key = n.key
  | x, x_2 => False
AspisRefine.State.RawSpend13.primitives13 : ∀ (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (spend : AspisRefine.State.RawSpend13.Spend1 pool root key nf), AspisRefine.State.RawFinal12.Primitives12 pool root
AspisRefine.State.RawSpend13.publication13 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (spend : AspisRefine.State.RawSpend13.Spend1 pool root key nf),
  ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool root nf decoded
AspisRefine.State.RawSpend13.state_solvency13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  AspisRefine.State.RawSpend13.Target13 pool token vault ts observations before after ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
              ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool r nf decoded
AspisRefine.State.RawSpend13.extracted_same_nullifier13 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (item₁ item₂ : AspisCampaign.Submission) (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
  (p q : AspisCampaign.Nullifier.Public) (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1)
  (published₁ : AspisRefine.State.RawSpend13.PublishedRoot13 pool first nf₁ p)
  (published₂ : AspisRefine.State.RawSpend13.PublishedRoot13 pool second nf₂ q)
  (extracted₁ : AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w)
  (extracted₂ : AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z)
  (same : AspisRefine.State.RawFinal12.SameNote12 p q w z)
  (binding :
    ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨ AspisCampaign.Nullifier.OwnerKeyCollision w z)),
  nf₁ = nf₂
AspisRefine.State.RawSpend13.equal_marker13 : ∀ (pool system : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21)
  (rows₁ : AspisRefine.State.RawSequence11.RootRows11 pool system first)
  (rows₂ : AspisRefine.State.RawSequence11.RootRows11 pool system second)
  (scope : AspisRefine.State.RawFinal12.SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1) (spend₁ : AspisRefine.State.RawSpend13.Spend1 pool first key₁ nf)
  (spend₂ : AspisRefine.State.RawSpend13.Spend1 pool second key₂ nf), key₁ = key₂
AspisRefine.State.RawSpend13.no_double_spend_solvency13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (dc : AspisRefine.Payment.DataCells) (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe),
  AspisRefine.State.RawSpend13.Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts,
        ∀ r ∈ t.1.instructions,
          ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
            AspisRefine.State.RawSpend13.Spend1 pool r key nf →
              AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
                ∃ decoded, AspisRefine.State.RawSpend13.PublishedRoot13 pool r nf decoded) ∧
      ∀ (prior between suffix : List AspisRefine.Payment.Execution21) (first second : AspisRefine.Payment.Execution21),
        List.flatMap (fun t => t.1.instructions) ts = prior ++ first :: (between ++ second :: suffix) →
          AspisRefine.State.RawFinal12.SameScope12 first second →
            ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawSpend13.Spend1 pool first key₁ nf₁ →
                AspisRefine.State.RawSpend13.Spend1 pool second key₂ nf₂ →
                  ∃ p q,
                    AspisRefine.State.RawSpend13.PublishedRoot13 pool first nf₁ p ∧
                      AspisRefine.State.RawSpend13.PublishedRoot13 pool second nf₂ q ∧
                        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
                          (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
                          (w z : AspisR1.SpendRelation.Wspend),
                          AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w →
                            AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z →
                              AspisRefine.State.RawFinal12.SameNote12 p q w z →
                                ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨
                                      AspisCampaign.Nullifier.OwnerKeyCollision w z) →
                                  False
'AspisRefine.State.RawSpend13.primitives13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.publication13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.state_solvency13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.extracted_same_nullifier13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
'AspisRefine.State.RawSpend13.equal_marker13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.no_double_spend_solvency13' depends on axioms: [propext,
 AspisX1.set_return_data_v1,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX1.r1_pool_adapter.write_lamports,
 AspisX1.r1_pool_adapter.write_zero_data,
 AspisX1.solana_msg.sol_log,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX1.alloc.collections.TryReserveError,
 AspisX1.alloc.rc.Rc,
 AspisX1.core.cell.Ref,
 AspisX1.core.cell.RefCell,
 AspisX1.core.hint.black_box,
 AspisX1.solana_account_info.AccountInfo.try_borrow_data,
 AspisX1.solana_account_info.AccountInfo.try_lamports,
 AspisX1.solana_hash.Hash.to_bytes,
 AspisX1.solana_pubkey.Pubkey.create_program_address,
 AspisX1.solana_pubkey.Pubkey.create_with_seed,
 AspisX1.solana_pubkey.Pubkey.new_from_array,
 AspisX1.solana_pubkey.Pubkey.to_bytes,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX1.alloc.vec.Vec.into_boxed_slice,
 AspisX1.alloc.vec.Vec.try_reserve_exact,
 AspisX1.core.array.Array.map,
 AspisX1.core.option.OptionShared0T.copied,
 AspisX1.core.result.Result.unwrap_or_else,
 AspisX1.core.slice.Slice.first,
 AspisX1.core.slice.Slice.starts_with,
 AspisX1.core.str.Str.as_bytes,
 AspisX1.core.str.converts.from_utf8,
 AspisX1.core.str.error.Utf8Error,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX1.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone,
 AspisX1.solana_program_error.ProgramError.Insts.CoreConvertFromPubkeyError.from,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendPublished13
import AspisCampaignNullifier

/-! Round 13. Spend1 marker safety, F9 and unchanged physical solvency.
Both terminal variants are quantified independently, including mixed pairs.
The same-note result is conditional on successful extraction of those joined
publics and absence of the adopted Poseidon2 binding failure. No probability
or deployment-artifact claim is made. RR and privacy are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11 RawNullifier12 RawFinal12
open AspisCampaign.Nullifier
open AspisR1

theorem primitives13 (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool root key nf) : Primitives12 pool root := by
  cases root with
  | atom b a => cases spend
  | seq a b => cases spend
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases spend
    | true =>
      have program := spend.1
      simp only [RootRows11,program,ite_true] at rows
      obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
      exact ⟨eqRow,bytesRow,sliceEq,borrow,outcome,entryOwner,True.intro⟩

/-- F9 is derived for EVERY selected spend of the SAME committed list. -/
theorem publication13
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend : Spend1 pool root key nf) :
    ∃ decoded, PublishedRoot13 pool root nf decoded := by
  have prim := primitives13 pool system root rows key nf spend
  cases root with
  | atom b a => cases spend
  | seq a b => cases spend
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases spend
    | true =>
      obtain ⟨_,_,_,_,outcome,_,_⟩ := prim
      exact raw_published13 dc lc response boundary eqRow sliceEq sliceNe pool ix accounts signers before after body outcome key nf spend

/-- Full compiled Spend1 target, plus final marker retention and F9.
Domain1 and RootRows11 retain their existing complete definitions. -/
theorem state_solvency13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1)
    (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot13 pool r nf decoded) := by
  obtain ⟨safety,retained⟩ := f8_from_domain13 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows
  exact ⟨⟨safety,solvency_from_domain1 writes exec pool system token mint pda vault initial ts observations before after domain⟩,
    fun t ht r hr key nf spend => ⟨retained t ht r hr key nf spend,
      publication13 dc lc response boundary eqRow sliceEq sliceNe pool system r (rows t ht r hr) key nf spend⟩⟩

/-- Under the existing NULLIFIER extraction domain and adopted binding row,
the two native request nullifiers coincide. The witnesses come from actual
successful extractor outputs on exactly these joined parsed public values.
No effectiveness or probability guarantee is inferred from successful extraction. -/
theorem extracted_same_nullifier13
    (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
    (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins) (p q : Public)
    (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
    (first second : Execution21) (nf₁ nf₂ : Nullifier1)
    (published₁ : PublishedRoot13 pool first nf₁ p) (published₂ : PublishedRoot13 pool second nf₂ q)
    (extracted₁ : Extracted D item₁ coin₁ p w) (extracted₂ : Extracted D item₂ coin₂ q z)
    (same : SameNote12 p q w z)
    (binding : ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z)) : nf₁ = nf₂ := by
  have equal : p.nullifier = q.nullifier := by
    by_contra different
    exact binding (reuse_collision p q w z (extracted_relation D item₁ coin₁ p w extracted₁)
      (extracted_relation D item₂ coin₂ q z extracted₂) (same_note_commitment12 p q w z same) different)
  obtain ⟨join₁,canon₁⟩ := published_projection13 pool first nf₁ p published₁
  obtain ⟨join₂,canon₂⟩ := published_projection13 pool second nf₂ q published₂
  exact canonical_digest_injective12 nf₁ nf₂ canon₁ canon₂ (join₁.trans (equal.trans join₂.symm))

theorem equal_marker13 (pool system : solana_pubkey.Pubkey) (first second : Execution21)
    (rows₁ : RootRows11 pool system first) (rows₂ : RootRows11 pool system second)
    (scope : SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey) (nf : Nullifier1)
    (spend₁ : Spend1 pool first key₁ nf) (spend₂ : Spend1 pool second key₂ nf) : key₁ = key₂ := by
  have prim₁ := primitives13 pool system first rows₁ key₁ nf spend₁
  have prim₂ := primitives13 pool system second rows₂ key₂ nf spend₂
  cases first with
  | atom b a => cases spend₁
  | seq a b => cases spend₁
  | call ix₁ accounts₁ signers₁ before₁ after₁ ok₁ body₁ =>
    cases ok₁ with
    | false => cases spend₁
    | true =>
      cases second with
      | atom b a => cases spend₂
      | seq a b => cases spend₂
      | call ix₂ accounts₂ signers₂ before₂ after₂ ok₂ body₂ =>
        cases ok₂ with
        | false => cases spend₂
        | true =>
          obtain ⟨eqRow,bytesRow,sliceEq,borrow₁,outcome₁,owner₁,_⟩ := prim₁
          obtain ⟨_,_,_,borrow₂,outcome₂,owner₂,_⟩ := prim₂
          obtain ⟨m,n,mi,ni,same⟩ := scope
          exact equal_spends13 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂ before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owner₁ owner₂ borrow₁ borrow₂ m n mi ni same nf key₁ key₂ spend₁ spend₂

/-- Positional no-double-spend, on the SAME committed sequence and exact
round-1 solvency domain. Splitting the original list identifies two positions,
even when the root values happen to be equal. All operational hypotheses are
those of state_solvency13; extraction and binding are separately visible. -/
theorem no_double_spend_solvency13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system) (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    Target13 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot13 pool r nf decoded) ∧
    ∀ (prior between suffix : List Execution21) (first second : Execution21),
      ts.flatMap (fun t => t.1.instructions) = prior ++ first :: (between ++ second :: suffix) →
      SameScope12 first second →
      ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : Nullifier1),
      Spend1 pool first key₁ nf₁ → Spend1 pool second key₂ nf₂ →
      ∃ p q : Public, PublishedRoot13 pool first nf₁ p ∧ PublishedRoot13 pool second nf₂ q ∧
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
        (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins)
        (w z : AspisR1.SpendRelation.Wspend),
      Extracted D item₁ coin₁ p w → Extracted D item₂ coin₂ q z →
      SameNote12 p q w z →
      ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) → False := by
  have final := state_solvency13 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows dc lc response boundary eqRow sliceEq sliceNe
  refine ⟨final.1,final.2,?_⟩
  intro prior between suffix first second positions scope key₁ key₂ nf₁ nf₂ spend₁ spend₂
  have rootRows : ∀ r ∈ ts.flatMap (fun t => t.1.instructions), RootRows11 pool system r := by
    intro r hr
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
    exact rows t ht r hr
  have firstMember : first ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  have secondMember : second ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  obtain ⟨p,published₁⟩ := publication13 dc lc response boundary eqRow sliceEq sliceNe pool system first (rootRows first firstMember) key₁ nf₁ spend₁
  obtain ⟨q,published₂⟩ := publication13 dc lc response boundary eqRow sliceEq sliceNe pool system second (rootRows second secondMember) key₂ nf₂ spend₂
  refine ⟨p,q,published₁,published₂,?_⟩
  intro D item₁ item₂ coin₁ coin₂ w z extracted₁ extracted₂ same binding
  have nfEq := extracted_same_nullifier13 D item₁ item₂ coin₁ coin₂ p q w z pool first second nf₁ nf₂ published₁ published₂ extracted₁ extracted₂ same binding
  subst nf₂
  have firstRows : RootRows11 pool system first := rootRows first (by rw [positions]; simp)
  have secondRows : RootRows11 pool system second := rootRows second (by rw [positions]; simp)
  have keyEq := equal_marker13 pool system first second firstRows secondRows scope key₁ key₂ nf₁ spend₁ spend₂
  subst key₂
  have pairwise := final.1.1.2
  rw [positions] at pairwise
  have tail := (List.pairwise_append.mp pairwise).2.1
  exact (List.pairwise_cons.mp tail).1 second (by simp) key₁ nf₁ nf₁ spend₁ spend₂

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print openedNote12
#print SameNote12
#print SameScope12
#check @primitives13
#check @publication13
#check @state_solvency13
#check @extracted_same_nullifier13
#check @equal_marker13
#check @no_double_spend_solvency13
#print axioms primitives13
#print axioms publication13
#print axioms state_solvency13
#print axioms extracted_same_nullifier13
#print axioms equal_marker13
#print axioms no_double_spend_solvency13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendStep13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendStep13.lean`, SHA256 `34b02099f2d56929ddb3529517cdde112db73b2ebe05f999effe0d16565e2e11`, attempt `STATE-RAW-r13-AspisStateRawSpendStep13-1795003231297029000`.

Declarations: `root_step13` :15.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSpend13.root_step13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (root : AspisRefine.Payment.Execution21) (success : root.RootSuccess)
  (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
  (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root),
  (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool root.pre key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf) ∧
    ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawSpend13.Spend1 pool root key nf →
        ¬AspisRefine.State.Occupied pool root.pre key ∧ AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf
'AspisRefine.State.RawSpend13.root_step13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendSelection13

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
open RawSequence11 Logged28 Combined30 Faithful31 VaultCons.Trace6
open AspisRefine.State.Fold9 AspisRefine.State.Log5
open AspisRefine.Pool.VaultConfig.Write6
/-- F5 and F6 are applied, not assumed as root summaries. -/
theorem root_step13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (root : Execution21) (success : root.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec root root)
    (rows : RootRows11 pool system root) :
    (∀ key nf, Recorded1 pool root.pre key nf → Recorded1 pool root.post key nf) ∧
    (∀ key nf, Spend1 pool root key nf →
      ¬ Occupied pool root.pre key ∧ Recorded1 pool root.post key nf) := by
  cases root with
  | atom b a => exact False.elim success
  | seq a b => exact False.elim success
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases success
    | true =>
      by_cases program : ix.program_id = pool
      · simp only [RootRows11,ite_eq_left program] at rows
        obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
        have scope := RawPool8.f5_same_frame8 eqRow clone builders metas createMeta allocateMeta assignMeta transfer createExecute createBoundary u s v w ur sr ownerFrame ownerVisible unsignedCopy createFrame createVisible VerifierAccepts response verifierBoundary verifierFrame tokenExecute tokenBoundary tokenFrame writeBoundary before borrow pool writes exec ix program accounts signers after body complete outcome faithful sliceEq sliceNe systemBuilders foreign unsignedReadonly signedReadonly verifierReadonly system distinct systemId entryOwner
        refine ⟨scope.2.1,?_⟩
        intro key nf withdrawal
        have admitted := spend_selection13 eqRow bytesRow sliceEq pool ix accounts
          signers before after body outcome entryOwner borrow key nf withdrawal
        obtain ⟨_,tag,inputs,layout,account,load,nullifier,plan,index,keyeq⟩ := withdrawal
        have recorded := (scope.2.2 tag).2 inputs layout account nf load plan index nullifier
        rw [keyeq] at recorded
        exact ⟨admitted.1,recorded⟩
      · simp only [RootRows11,ite_eq_right program] at rows
        refine ⟨RawForeign10.f7_same_trace10 writes exec pool ix.program_id _ complete program rows,?_⟩
        intro key nf withdrawal
        exact False.elim (program withdrawal.1)

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @root_step13
#print axioms root_step13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpend13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpend13.lean`, SHA256 `10f86e9c5f22e92949b25a43591407beee4397d59b4c591353ed6ce355e31089`, attempt `STATE-RAW-r13-AspisStateRawSpend13-1795003191225517000`.

Declarations: .

Compiled output / axiom audit:

```text
def AspisRefine.State.RawSpend13.Spend1 : solana_pubkey.Pubkey →
  Execution21 → solana_pubkey.Pubkey → Nullifier1 → Prop :=
fun pool root key nf =>
  match root with
  | Execution21.call ix accounts signers before tentative true body =>
    ix.program_id = pool ∧
      List.take 4 ↑ix.data.slice = [65#u8, 83#u8, 81#u8, 56#u8] ∧
        ∃ inputs layout a,
          pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = Result.ok (core.result.Result.Ok inputs) ∧
            inputs.request.public.nullifier = Result.ok nf ∧
              pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal inputs.hints =
                  Result.ok (core.result.Result.Ok layout) ∧
                accounts.index_usize layout.marker_index = Result.ok a ∧ a.key = key
  | x => False
def AspisRefine.State.RawSpend13.MarkerSafety13 : solana_pubkey.Pubkey → List ObservedTransaction13 → Prop :=
fun pool ts =>
  (∀ t ∈ ts,
      ∀ root ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : Nullifier1), Spend1 pool root key nf → Recorded1 pool root.post key nf) ∧
    List.Pairwise
      (fun earlier later =>
        ∀ (key : solana_pubkey.Pubkey) (first second : Nullifier1),
          Spend1 pool earlier key first → Spend1 pool later key second → False)
      (List.flatMap (fun t => t.1.instructions) ts)
def AspisRefine.State.RawSpend13.Target13 : solana_pubkey.Pubkey →
  solana_pubkey.Pubkey →
    solana_pubkey.Pubkey →
      List ObservedTransaction13 → VaultCons.Observations1 → PhysicalAccountState → PhysicalAccountState → Prop :=
fun pool token key ts observations before after =>
  MarkerSafety13 pool ts ∧ Solvency1 pool token key observations before after
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFinal12

/-! Every ASQ8 terminal variant: emitted `.PrivateTransfer` (brief: Transfer)
and `.Withdrawal`. The enum has exactly these two constructors. Classification
completeness from raw success is reserved for round 14. -/
noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1
def Spend1 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (key : solana_pubkey.Pubkey) (nf : Nullifier1) : Prop :=
  match root with
  | .call ix accounts _ _ _ true _ =>
    ix.program_id = pool ∧ ix.data.slice.val.take 4 = [65#u8,83#u8,81#u8,56#u8] ∧
    ∃ (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1) (a : solana_account_info.AccountInfo),
      pair_forest.load_terminal_inputs_v1 pool accounts ix.data.slice = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok nf ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool accounts inputs.lane inputs.withdrawal
        inputs.hints = .ok (.Ok layout) ∧
      Slice.index_usize accounts layout.marker_index = .ok a ∧ a.key = key
  | _ => False

def MarkerSafety13 (pool : solana_pubkey.Pubkey) (ts : List ObservedTransaction13) : Prop :=
  (∀ t ∈ ts, ∀ root ∈ t.1.instructions, ∀ key nf,
    Spend1 pool root key nf → Recorded1 pool root.post key nf) ∧
  (ts.flatMap (fun t => t.1.instructions)).Pairwise (fun earlier later =>
    ∀ key first second, Spend1 pool earlier key first →
      Spend1 pool later key second → False)

def Target13 (pool token key : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : PhysicalAccountState) : Prop :=
  MarkerSafety13 pool ts ∧ Solvency1 pool token key observations before after

#print Spend1
#print MarkerSafety13
#print Target13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendAudit13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendAudit13.lean`, SHA256 `9245287fafe2d8ec016ac8e5e37be1bb794e518afa0ad6e7bbd5f0e470ce16c7`, attempt `STATE-RAW-r13-AspisStateRawSpendAudit13-1795003528550983000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendScope13
import AspisStateRawSpendCases13

/-! Statement and premise inventory only; no unchanged gate replay. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawSpend13.Published13
#print AspisRefine.State.RawSpend13.PublishedRoot13
#print AspisRefine.State.RawDesign1.Domain1
#print AspisRefine.State.RawSpend13.Target13
#print AspisRefine.State.RawSpend13.MarkerSafety13
#print AspisRefine.State.RawDesign1.Solvency1
#print AspisRefine.State.RawSequence11.RootRows11
#print AspisRefine.State.RawSequence11.PoolRows11
#print AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16
#print AspisRefine.Payment.ConcreteVerifierAccepts
#print AspisCampaign.Nullifier.Extracted
#print AspisCampaign.Nullifier.NoteCommitmentCollision
#print AspisCampaign.Nullifier.OwnerKeyCollision

#check @AspisRefine.State.RawSpend13.withdrawal_is_spend13
#print axioms AspisRefine.State.RawSpend13.withdrawal_is_spend13

#check @AspisRefine.State.RawSpend13.transfer_is_spend13
#print axioms AspisRefine.State.RawSpend13.transfer_is_spend13

#check @AspisRefine.State.RawSpend13.f8_from_domain13
#print axioms AspisRefine.State.RawSpend13.f8_from_domain13

#check @AspisRefine.State.RawSpend13.attempts_induction13
#print axioms AspisRefine.State.RawSpend13.attempts_induction13

#check @AspisRefine.State.RawSpend13.primitives13
#print axioms AspisRefine.State.RawSpend13.primitives13

#check @AspisRefine.State.RawSpend13.publication13
#print axioms AspisRefine.State.RawSpend13.publication13

#check @AspisRefine.State.RawSpend13.state_solvency13
#print axioms AspisRefine.State.RawSpend13.state_solvency13

#check @AspisRefine.State.RawSpend13.extracted_same_nullifier13
#print axioms AspisRefine.State.RawSpend13.extracted_same_nullifier13

#check @AspisRefine.State.RawSpend13.equal_marker13
#print axioms AspisRefine.State.RawSpend13.equal_marker13

#check @AspisRefine.State.RawSpend13.no_double_spend_solvency13
#print axioms AspisRefine.State.RawSpend13.no_double_spend_solvency13

#check @AspisRefine.State.RawSpend13.empty_interval13
#print axioms AspisRefine.State.RawSpend13.empty_interval13

#check @AspisRefine.State.RawSpend13.compose_interval13
#print axioms AspisRefine.State.RawSpend13.compose_interval13

#check @AspisRefine.State.RawSpend13.root_interval13
#print axioms AspisRefine.State.RawSpend13.root_interval13

#check @AspisRefine.State.RawSpend13.roots_induction13
#print axioms AspisRefine.State.RawSpend13.roots_induction13

#check @AspisRefine.State.RawSpend13.committed_induction13
#print axioms AspisRefine.State.RawSpend13.committed_induction13

#check @AspisRefine.State.RawSpend13.f8_marker_safety13
#print axioms AspisRefine.State.RawSpend13.f8_marker_safety13

#check @AspisRefine.State.RawSpend13.failed_interval13
#print axioms AspisRefine.State.RawSpend13.failed_interval13

#check @AspisRefine.State.RawSpend13.published_projection13
#print axioms AspisRefine.State.RawSpend13.published_projection13

#check @AspisRefine.State.RawSpend13.terminal_published13
#print axioms AspisRefine.State.RawSpend13.terminal_published13

#check @AspisRefine.State.RawSpend13.raw_published13
#print axioms AspisRefine.State.RawSpend13.raw_published13

#check @AspisRefine.State.RawSpend13.result_transfer13
#print axioms AspisRefine.State.RawSpend13.result_transfer13

#check @AspisRefine.State.RawSpend13.checked_spend_nullifier13
#print axioms AspisRefine.State.RawSpend13.checked_spend_nullifier13

#check @AspisRefine.State.RawSpend13.f6_spend13
#print axioms AspisRefine.State.RawSpend13.f6_spend13

#check @AspisRefine.State.RawSpend13.spend_selection13
#print axioms AspisRefine.State.RawSpend13.spend_selection13

#check @AspisRefine.State.RawSpend13.equal_spends13
#print axioms AspisRefine.State.RawSpend13.equal_spends13

#check @AspisRefine.State.RawSpend13.root_step13
#print axioms AspisRefine.State.RawSpend13.root_step13
```

### AspisStateRawSpendInduction13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendInduction13.lean`, SHA256 `28589f2994afce64975bc0c077abc0155375330031c0e407223ec8d3caf689d3`, attempt `STATE-RAW-r13-AspisStateRawSpendInduction13-1795003254415236000`.

Declarations: `empty_interval13` :29, `compose_interval13` :36, `root_interval13` :59, `roots_induction13` :81, `committed_induction13` :107, `f8_marker_safety13` :148, `failed_interval13` :172.

Compiled output / axiom audit:

```text
def AspisRefine.State.RawSpend13.Interval13 : (pool : solana_pubkey.Pubkey) →
  (roots : List AspisRefine.Payment.Execution21) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool roots before after =>
  (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
      AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
        AspisRefine.State.RawDesign1.Recorded1 pool after key nf) ∧
    (∀ r ∈ roots,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf) ∧
      (∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Recorded1 pool before key nf →
            ∀ r ∈ roots,
              ∀ (later : AspisRefine.State.RawDesign1.Nullifier1),
                AspisRefine.State.RawSpend13.Spend1 pool r key later → False) ∧
        (∀ r ∈ roots,
            ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawSpend13.Spend1 pool r key nf →
                AspisRefine.State.RawDesign1.Recorded1 pool r.post key nf) ∧
          List.Pairwise (AspisRefine.State.RawSpend13.NoReselect13 pool) roots
AspisRefine.State.RawSpend13.roots_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
  (roots : List AspisRefine.Payment.Execution21) (success : ∀ r ∈ roots, r.RootSuccess)
  (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ r ∈ roots, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState) (thread : AspisRefine.Payment.Thread21 roots before after),
  AspisRefine.State.RawSpend13.Interval13 pool roots before after
AspisRefine.State.RawSpend13.committed_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.Interval13 pool (List.flatMap (fun t => t.1.instructions) ts) before after
AspisRefine.State.RawSpend13.f8_marker_safety13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts, AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.MarkerSafety13 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf → AspisRefine.State.RawDesign1.Recorded1 pool after key nf
AspisRefine.State.RawSpend13.failed_interval13 : ∀ (pool : solana_pubkey.Pubkey) (t : AspisRefine.Payment.Transaction21)
  (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = Bool.false),
  AspisRefine.State.RawSpend13.Interval13 pool [] t.before t.after
'AspisRefine.State.RawSpend13.empty_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawSpend13.compose_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawSpend13.root_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.roots_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.committed_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.f8_marker_safety13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.failed_interval13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendStep13

noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11

/-- Positional relation in round 1, with arbitrary original/later nullifiers. -/
def NoReselect13 (pool : solana_pubkey.Pubkey) (earlier later : Execution21) : Prop :=
  ∀ key first second, Spend1 pool earlier key first → Spend1 pool later key second → False

/-- Outputs: incoming and newly recorded markers persist with their original
nullifiers; incoming records cannot be selected; each write is nonvacuous;
ordered positions never reselect a key. -/
def Interval13 (pool : solana_pubkey.Pubkey) (roots : List Execution21)
    (before after : PhysicalAccountState) : Prop :=
  (∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) ∧
  (∀ r ∈ roots, ∀ key nf, Spend1 pool r key nf → Recorded1 pool after key nf) ∧
  (∀ key nf, Recorded1 pool before key nf →
    ∀ r ∈ roots, ∀ later, Spend1 pool r key later → False) ∧
  (∀ r ∈ roots, ∀ key nf, Spend1 pool r key nf → Recorded1 pool r.post key nf) ∧
  roots.Pairwise (NoReselect13 pool)

/-- Empty intervals include preprocessing-only intervals. Only this helper
consumes a derived field-preservation implication; the operational theorem
discharges it with F1, reflexivity or adopted rollback. -/
theorem empty_interval13 (pool : solana_pubkey.Pubkey) (before after : PhysicalAccountState)
    (preserve : ∀ key nf, Recorded1 pool before key nf → Recorded1 pool after key nf) :
    Interval13 pool [] before after := by
  exact ⟨preserve,by simp,by simp,by simp,List.Pairwise.nil⟩

/-- Pure composition of proved intervals, including the cross-position
contradiction. No runtime interpretation or new trace is constructed. -/
theorem compose_interval13 (pool : solana_pubkey.Pubkey) (xs ys : List Execution21)
    (a b c : PhysicalAccountState) (left : Interval13 pool xs a b)
    (right : Interval13 pool ys b c) : Interval13 pool (xs ++ ys) a c := by
  refine ⟨fun key nf h => right.1 key nf (left.1 key nf h),?_,?_,?_,?_⟩
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | later
    · exact right.1 key nf (left.2.1 r first key nf withdrawal)
    · exact right.2.1 r later key nf withdrawal
  · intro key nf marker r member later withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.1 key nf marker r first later withdrawal
    · exact right.2.2.1 key nf (left.1 key nf marker) r last later withdrawal
  · intro r member key nf withdrawal
    rcases List.mem_append.mp member with first | last
    · exact left.2.2.2.1 r first key nf withdrawal
    · exact right.2.2.2.1 r last key nf withdrawal
  · apply List.pairwise_append.mpr
    refine ⟨left.2.2.2.2,right.2.2.2.2,?_⟩
    intro earlier he later hl key first second hw₁ hw₂
    exact right.2.2.1 key first (left.2.1 earlier he key first hw₁) later hl second hw₂

/-- The root step's admission excludes a marker that is already recorded.
This is F6's no-recreation contradiction, not an assumed freshness field. -/
theorem root_interval13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (r : Execution21) (success : r.RootSuccess)
    (complete : AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : RootRows11 pool system r) : Interval13 pool [r] r.pre r.post := by
  have step := root_step13 writes exec pool system distinct r success complete rows
  refine ⟨step.1,?_,?_,?_,by simp⟩
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2
  · intro key nf marker x hx later hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key later hw).1 marker.1
  · intro x hx key nf hw
    have eq : x = r := List.mem_singleton.mp hx
    subst x
    exact (step.2 key nf hw).2

/-- Structural induction over ordered raw roots, retaining every original
nullifier at the interval endpoint and all positional cross-root exclusions. -/
theorem roots_induction13 (writes : Writes6) (exec : Exec6)
    (pool system : solana_pubkey.Pubkey) (distinct : pool ≠ system)
    (roots : List Execution21)
    (success : ∀ r ∈ roots, r.RootSuccess)
    (complete : ∀ r ∈ roots, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ r ∈ roots, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Thread21 roots before after) :
    Interval13 pool roots before after := by
  induction roots generalizing before after with
  | nil =>
    cases thread
    exact empty_interval13 pool _ _ (fun _ _ h => h)
  | cons r rs ih =>
    cases thread with
    | cons _ _ _ _ first tail =>
      have one := root_interval13 writes exec pool system distinct r
        (success r List.mem_cons_self) (complete r List.mem_cons_self) (rows r List.mem_cons_self)
      rw [first] at one
      have rest := ih (fun x hx => success x (List.mem_cons_of_mem _ hx))
        (fun x hx => complete x (List.mem_cons_of_mem _ hx))
        (fun x hx => rows x (List.mem_cons_of_mem _ hx)) r.post after tail
      exact compose_interval13 pool [r] rs before r.post after one rest

/-- The existing committed_sequence13 / VAULT-CONS domain. No Root13
observation is transported into a source call; only its existing success,
root order, preprocessing and transaction endpoints are projected. -/
theorem committed_induction13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval13 pool (ts.flatMap (fun t => t.1.instructions)) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval13 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    obtain ⟨committed,roots,rootThread,evidence,preprocess⟩ := source t List.mem_cons_self
    have success : ∀ r ∈ t.1.instructions, r.RootSuccess := by
      intro r member
      rw [roots] at member
      obtain ⟨observed,hm,eq⟩ := List.mem_map.mp member
      subst r
      exact (evidence observed hm).2
    have pre := empty_interval13 pool t.1.before t.1.entry
      (fun key nf h => preprocessing_recorded1 pool system key t.1 nf preprocess distinct h)
    have one := roots_induction13 writes exec pool system distinct t.1.instructions success
      (complete t List.mem_cons_self) (rows t List.mem_cons_self) _ _ rootThread
    have endpoint : t.1.tentative = t.1.after := by simp [Transaction21.after,committed]
    rw [endpoint] at one
    have localResult := compose_interval13 pool [] t.1.instructions _ _ _ pre one
    simp only [List.nil_append] at localResult
    rw [first] at localResult
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    exact compose_interval13 pool t.1.instructions _ _ _ _ localResult rest

/-- F8: round 1's exact nonvacuous marker safety and positional Pairwise
conjunct, on arbitrary finite committed sequences with the adopted primitive
rows instantiated at the SAME complete raw roots. F9 is not used. -/
theorem f8_marker_safety13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    MarkerSafety13 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf) := by
  have result := committed_induction13 writes exec pool system token mint pda vault initial distinct
    ts source complete rows before after thread
  have member : ∀ t ∈ ts, ∀ r ∈ t.1.instructions,
      r ∈ ts.flatMap (fun t => t.1.instructions) := by
    intro t ht r hr
    exact List.mem_flatMap.mpr ⟨t,ht,hr⟩
  exact ⟨⟨fun t ht r hr => result.2.2.2.1 r (member t ht r hr),result.2.2.2.2⟩,
    fun t ht r hr => result.2.1 r (member t ht r hr)⟩

/-- Failed transactions do not contribute attempted Spend1 roots to the
committed list. The separate ADOPTED atomic row preserves every prior record,
including its original nullifier, through an arbitrary failed transaction. -/
theorem failed_interval13 (pool : solana_pubkey.Pubkey) (t : Transaction21)
    (atomic : AspisContracts.RuntimeAtomic6 t) (failed : t.committed = false) :
    Interval13 pool [] t.before t.after := by
  apply empty_interval13
  intro key nf marker
  exact (failed_recorded1 pool key t atomic failed nf).2 marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#print Interval13
#check @roots_induction13
#check @committed_induction13
#check @f8_marker_safety13
#check @failed_interval13
#print axioms empty_interval13
#print axioms compose_interval13
#print axioms root_interval13
#print axioms roots_induction13
#print axioms committed_induction13
#print axioms f8_marker_safety13
#print axioms failed_interval13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendResult13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendResult13.lean`, SHA256 `baab83214cda94b974bbb816b49ffd76b0aecea374d11c2ed2f6f6ec70b3bf3a`, attempt `STATE-RAW-r13-AspisStateRawSpendResult13-1795003346029161000`.

Declarations: `result_transfer13` :9, `checked_spend_nullifier13` :43.

Compiled output / axiom audit:

```text
result_transfer13 : ∀ (common : PoolV1PairForestTerminalCommonV1)
  (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
  (result : PoolV1PairForestTerminalResultV1),
  validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        (PoolV1PairForestTerminalStatementV1.PrivateTransfer common pub) result =
      Result.ok (core.result.Result.Ok ()) →
    result.nullifier = pub.nullifier
checked_spend_nullifier13 : ∀ (common : PoolV1PairForestTerminalCommonV1) (payment : PoolV1PairForestTerminalPaymentV1)
  (statement : PoolV1PairForestTerminalStatementV1) (result : PoolV1PairForestTerminalResultV1) (nf : Nullifier1),
  terminalStatement common payment = Result.ok statement →
    payment.nullifier = Result.ok nf →
      validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement result =
          Result.ok (core.result.Result.Ok ()) →
        result.nullifier = nf
'AspisRefine.State.RawSpend13.result_transfer13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
'AspisRefine.State.RawSpend13.checked_spend_nullifier13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendCommitted13
import AspisStateRawReturnJoin12

noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
open RawDesign1 RawNullifier12
theorem result_transfer13 (common : PoolV1PairForestTerminalCommonV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (result : PoolV1PairForestTerminalResultV1)
    (h : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 (.PrivateTransfer common pub) result = .ok (.Ok ())) :
    result.nullifier = pub.nullifier := by
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1 at h
  pool_try
  pool_try
  simp only [PoolV1PairForestTerminalStatementV1.common,
    PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,bind_ok] at h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | true => simp at h
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true,ite_false] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true => simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        split at h
        · simp at h
        · obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
          cases b with
          | true => simp at h
          | false => exact digest_eq12 _ _ hb

/-- Actual result validation selects the request nullifier in either variant. -/
theorem checked_spend_nullifier13 (common : PoolV1PairForestTerminalCommonV1)
    (payment : PoolV1PairForestTerminalPaymentV1) (statement : PoolV1PairForestTerminalStatementV1)
    (result : PoolV1PairForestTerminalResultV1) (nf : Nullifier1)
    (hs : terminalStatement common payment = .ok statement)
    (hn : payment.nullifier = .ok nf)
    (checked : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement result = .ok (.Ok ())) :
    result.nullifier = nf := by
  cases payment with
  | PrivateTransfer pub =>
    have st : statement = .PrivateTransfer common pub := by
      exact (Result.ok_injective hs).symm
    rw [st] at checked
    exact (result_transfer13 common pub result checked).trans (Result.ok_injective hn)
  | Withdrawal pub =>
    have st : statement = .Withdrawal common pub := by
      exact (Result.ok_injective hs).symm
    rw [st] at checked
    exact (result_request12 common pub result checked).trans (Result.ok_injective hn)

#check @result_transfer13
#check @checked_spend_nullifier13
#print axioms result_transfer13
#print axioms checked_spend_nullifier13
end AspisRefine.State.RawSpend13
end
```

### AspisStateRawSpendCommitted13.lean

Source `docs/research/future-version/lean/refine/AspisStateRawSpendCommitted13.lean`, SHA256 `6e5662c3bd4ed1fdd0dfa04461f27da2bf1ebf27d856418c6584df632c899307`, attempt `STATE-RAW-r13-AspisStateRawSpendCommitted13-1795003306468139000`.

Declarations: `f8_from_domain13` :13, `attempts_induction13` :39.

Compiled output / axiom audit:

```text
AspisRefine.State.RawSpend13.f8_from_domain13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (observations : AspisRefine.Pool.VaultCons.Observations1) (before after : AspisX2.PhysicalAccountState)
  (domain :
    AspisRefine.State.RawDesign1.Domain1 writes exec pool system token mint pda vault initial ts observations before
      after)
  (distinct : pool ≠ system)
  (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r),
  AspisRefine.State.RawSpend13.MarkerSafety13 pool ts ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawSpend13.Spend1 pool r key nf → AspisRefine.State.RawDesign1.Recorded1 pool after key nf
AspisRefine.State.RawSpend13.attempts_induction13 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
  (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6) (pool system token mint pda vault : solana_pubkey.Pubkey)
  (initial : AspisX2.account_write.AccountCopyV1) (distinct : pool ≠ system)
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13)
  (source :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        AspisRefine.Pool.VaultConfig.Sequence13.CommittedTrace13 pool system token mint pda vault initial t)
  (complete :
    ∀ t ∈ ts,
      t.1.committed = Bool.true →
        ∀ r ∈ t.1.instructions, AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
  (rows :
    ∀ t ∈ ts,
      t.1.committed = Bool.true → ∀ r ∈ t.1.instructions, AspisRefine.State.RawSequence11.RootRows11 pool system r)
  (atomic : ∀ t ∈ ts, t.1.committed = Bool.false → AspisContracts.RuntimeAtomic6 t.1)
  (before after : AspisX2.PhysicalAccountState)
  (thread : AspisRefine.Pool.VaultConfig.Sequence13.Transactions13 ts before after),
  AspisRefine.State.RawSpend13.Interval13 pool (AspisRefine.State.RawSpend13.committedRoots13 ts) before after
'AspisRefine.State.RawSpend13.f8_from_domain13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
'AspisRefine.State.RawSpend13.attempts_induction13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_hash.Hash,
 solana_pubkey.Pubkey,
 solana_sha256_hasher.hashv,
 AspisX2.account_write.invoke_copy_two_v1,
 AspisX2.account_write.invoke_copy_v1,
 AspisX2.account_write.invoke_for_return_data_v1,
 AspisX2.account_write.invoke_signed_copy_owner_and_account_v1,
 AspisX2.account_write.invoke_signed_copy_two_v1,
 AspisX2.account_write.invoke_signed_copy_v1,
 AspisX2.account_write.write_account_data_v1,
 AspisX2.processor.runtime_stack_height_v1,
 AspisX2.solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT,
 AspisX2.solana_rent.Rent,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.data_is_empty,
 AspisX2.solana_account_info.AccountInfo.data_len,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_hash.Hash.to_bytes,
 AspisX2.solana_program.program.invoke,
 AspisX2.solana_program.program.invoke_signed,
 AspisX2.solana_program.program.set_return_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.create_with_seed,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.from_str_const,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_rent.Rent.is_exempt,
 AspisX2.solana_rent.Rent.minimum_balance,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.solana_sdk_ids.native_loader.id,
 AspisX2.solana_sdk_ids.system_program.id,
 AspisX2.solana_system_interface.instruction.allocate,
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
 AspisX2.solana_system_interface.instruction.create_account,
 AspisX2.solana_system_interface.instruction.create_account_with_seed,
 AspisX2.solana_system_interface.instruction.transfer,
 AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from,
 AspisX2.Shared0Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.eq,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.array.Array.each_ref,
 AspisX2.core.array.Array.map,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.and_then,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.core.slice.Slice.chunks,
 AspisX2.core.slice.iter.Chunks,
 AspisX2.core.str.converts.from_utf8,
 AspisX2.core.str.error.Utf8Error,
 AspisX2.solana_account_info.AccountInfo.impl.lamports,
 AspisX2.solana_instruction.account_meta.AccountMeta.new,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get,
 AspisX2.solana_rent.Rent.Insts.Solana_sysvarSysvar.get,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX2.core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawSpendInduction13

noncomputable section
namespace AspisRefine.State.RawSpend13
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6
open AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11

/-- Exact round-1 domain specialization. Primitive row instances and F2's
Pool/System distinction are the retained physical application obligations.
No assumption of marker preservation or no-reselection is introduced. -/
theorem f8_from_domain13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (ts : List ObservedTransaction13)
    (observations : AspisRefine.Pool.VaultCons.Observations1)
    (before after : PhysicalAccountState)
    (domain : Domain1 writes exec pool system token mint pda vault initial ts observations before after)
    (distinct : pool ≠ system)
    (rows : ∀ t ∈ ts, ∀ r ∈ t.1.instructions, RootRows11 pool system r) :
    MarkerSafety13 pool ts ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Spend1 pool r key nf →
      Recorded1 pool after key nf) := by
  obtain ⟨_,_,_,source,_,thread,_,complete⟩ := domain
  exact f8_marker_safety13 writes exec pool system token mint pda vault initial distinct ts
    source complete rows before after thread

/-- Ordered effective roots select the original instructions only when the
transaction commits. Attempted roots of a rolled-back transaction contribute
no committed withdrawal; the physical sequence still includes that attempt. -/
def committedRoots13 (ts : List ObservedTransaction13) : List Execution21 :=
  ts.flatMap (fun t => if t.1.committed then t.1.instructions else [])

/-- Sequence induction including arbitrary failed transactions between
committed ones. Atomicity is consumed ONLY in the failed branch. Successful
branches reuse the existing committed_sequence13 domain and F1/F5/F6/F7.
This proves preservation and positional no-reselection across failures rather
than merely stating a standalone rollback lemma. -/
theorem attempts_induction13 (writes : Writes6) (exec : Exec6)
    (pool system token mint pda vault : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (distinct : pool ≠ system)
    (ts : List ObservedTransaction13)
    (source : ∀ t ∈ ts, t.1.committed = true →
      CommittedTrace13 pool system token mint pda vault initial t)
    (complete : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      AspisContracts.RUNTIME_CUSTODY21.traceComplete6 writes exec r r)
    (rows : ∀ t ∈ ts, t.1.committed = true → ∀ r ∈ t.1.instructions,
      RootRows11 pool system r)
    (atomic : ∀ t ∈ ts, t.1.committed = false → AspisContracts.RuntimeAtomic6 t.1)
    (before after : PhysicalAccountState) (thread : Transactions13 ts before after) :
    Interval13 pool (committedRoots13 ts) before after := by
  induction ts generalizing before after with
  | nil =>
    change before = after at thread
    subst after
    exact empty_interval13 pool _ _ (fun _ _ h => h)
  | cons t ts ih =>
    obtain ⟨first,tail⟩ := thread
    have rest := ih (fun x hx => source x (List.mem_cons_of_mem _ hx))
      (fun x hx => complete x (List.mem_cons_of_mem _ hx))
      (fun x hx => rows x (List.mem_cons_of_mem _ hx))
      (fun x hx => atomic x (List.mem_cons_of_mem _ hx)) t.1.after after tail
    cases committed : t.1.committed with
    | false =>
      have one := failed_interval13 pool t.1 (atomic t List.mem_cons_self committed) committed
      rw [first] at one
      have result := compose_interval13 pool [] (committedRoots13 ts) before t.1.after after one rest
      simpa only [committedRoots13,List.flatMap_cons,committed,Bool.false_eq_true,ite_false,
        List.nil_append] using result
    | true =>
      have one := committed_induction13 writes exec pool system token mint pda vault initial distinct [t]
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact source t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact complete t List.mem_cons_self committed)
        (by intro x hx; have eq := List.mem_singleton.mp hx; subst x; exact rows t List.mem_cons_self committed)
        before t.1.after ⟨first,rfl⟩
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at one
      have result := compose_interval13 pool t.1.instructions (committedRoots13 ts)
        before t.1.after after one rest
      simpa only [committedRoots13,List.flatMap_cons,committed,ite_true] using result

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @f8_from_domain13
#check @attempts_induction13
#print axioms f8_from_domain13
#print axioms attempts_induction13
end AspisRefine.State.RawSpend13
end
```
