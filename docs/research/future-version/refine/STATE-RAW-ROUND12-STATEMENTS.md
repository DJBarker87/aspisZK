# STATE-RAW round 12 — F9 and final theorem: full statements, contracts and proofs

All new elaborated theorem signatures, expanded target predicates, actual source selection and SDK bytes boundary:

```text
def AspisRefine.State.RawNullifier12.Published12 : (pool : solana_pubkey.Pubkey) →
  (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) →
    (data : Aeneas.Std.Slice Aeneas.Std.U8) →
      (nf : AspisRefine.State.RawDesign1.Nullifier1) →
        (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) → Prop :=
fun pool accounts data nf decoded =>
  ∃ inputs requestPub layout slot verified common statement ix infos dc lc returned bytes s pub proof mpub,
    AspisX2.pair_forest.load_terminal_inputs_v1 pool accounts data =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok inputs) ∧
      inputs.request.public =
          AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal requestPub ∧
        requestPub.nullifier = nf ∧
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
def AspisRefine.State.RawNullifier12.PublishedRoot12 : (pool : solana_pubkey.Pubkey) →
  (root : AspisRefine.Payment.Execution21) →
    (nf : AspisRefine.State.RawDesign1.Nullifier1) → (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) → Prop :=
fun pool root nf decoded =>
  match root with
  | AspisRefine.Payment.Execution21.call ix accounts signers before tentative Bool.true body =>
    match root with
    | AspisRefine.Payment.Execution21.call ix accounts_1 signers before tentative success body =>
      AspisRefine.State.RawNullifier12.Published12 pool accounts ix.data.slice nf decoded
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
def AspisRefine.State.RawDesign1.Target1 : (pool token key : solana_pubkey.Pubkey) →
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) →
    (observations : AspisRefine.Pool.VaultCons.Observations1) → (before after : AspisX2.PhysicalAccountState) → Prop :=
fun pool token key ts observations before after =>
  AspisRefine.State.RawDesign1.MarkerSafety1 pool ts ∧
    AspisRefine.State.RawDesign1.Solvency1 pool token key observations before after
def AspisRefine.State.RawDesign1.MarkerSafety1 : (pool : solana_pubkey.Pubkey) →
  (ts : List AspisRefine.Pool.VaultConfig.Sequence13.ObservedTransaction13) → Prop :=
fun pool ts =>
  (∀ t ∈ ts,
      ∀ root ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool root key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool root.post key nf) ∧
    List.Pairwise
      (fun earlier later =>
        ∀ (key : solana_pubkey.Pubkey) (first second : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool earlier key first →
            AspisRefine.State.RawDesign1.Withdrawal1 pool later key second → False)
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
AspisRefine.State.RawNullifier12.digest_eq12 : ∀ (a b : AspisRefine.State.RawDesign1.Nullifier1)
  (h :
    Aeneas.Std.core.array.equality.PartialEqArray.ne AspisX2.aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b =
      Aeneas.Std.Result.ok Bool.false),
  a = b
'AspisRefine.State.RawNullifier12.digest_eq12' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Source and axiom ledger

### AspisStateRawReturn12.lean

Source `docs/research/future-version/lean/refine/AspisStateRawReturn12.lean`, SHA256 `50e2985c3033409cd192897d7f323aee28a9857f6c3d3d660a0786011913df3f`, attempt `STATE-RAW-r12-AspisStateRawReturn12-1795002115377801000`.

Declarations: `runtime_decoded12` :12, `digest_eq12` :107, `result_request12` :125.

Compiled output / axiom audit:

```text
/home/dombarker/project-offloads/future-version-20261111/p0/sraw/round12/STATE-RAW-r12-AspisStateRawReturn12-1795002115377801000/AspisStateRawReturn12.lean:59:6: warning: Unused tactic linter: `simp only [Aeneas.Std.lift, bind_ok] at h` does not change the goal.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
@AspisRefine.State.RawNullifier12.runtime_decoded12 : ∀ {R : Type}
  (inst : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
  (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo) (runtime runtimeOut : R)
  (authenticated : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (h :
    AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof master checkpoint lane
        registry_accounts verifier_program verifier_checkpoint runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated, runtimeOut)),
  ∃ metas infos program data nextRuntime,
    inst.invoke_for_return_data_v1 runtime
          { program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes } infos =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (program, data)), nextRuntime) ∧
      Aeneas.Std.core.cmp.PartialEq.ne.trait_default AspisX2.solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey program
            plan.selected_verifier =
          Aeneas.Std.Result.ok Bool.false ∧
        AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 data.slice =
          Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated.value)
AspisRefine.State.RawNullifier12.result_request12 : ∀
  (common : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (result : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
  (h :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        (AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.Withdrawal common pub)
        result =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())),
  result.nullifier = pub.nullifier
'AspisRefine.State.RawNullifier12.runtime_decoded12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.State.RawNullifier12.result_request12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawCommitted11
import AspisPaymentConcrete
import AspisPaymentResultAgreement
import AspisPublishedNullifier
import AspisPoolTerminalRequestTransport

set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisRefine.State.RawNullifier12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
theorem runtime_decoded12 {R : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ metas infos program data nextRuntime,
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes} infos =
          .ok (.Ok (some (program,data)),nextRuntime) ∧
      core.cmp.PartialEq.ne.trait_default solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey
        program plan.selected_verifier = .ok false ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  unfold pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 at h
  pool_try
  pool_try
  pool_try
  by_cases hl : Slice.len registry_accounts = 2#usize
  case neg =>
    have hn : (Slice.len registry_accounts != 2#usize) = true := by simpa using hl
    simp only [hn, ite_true] at h
    split at h <;> simp at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  pool_take
  try simp only [Aeneas.Std.lift, bind_ok] at h
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  pool_clone
  try simp only [Aeneas.Std.lift, bind_ok] at h
  obtain ⟨⟨returned,nextRuntime⟩,hinvoke,h⟩ := bind_ok_inv _ _ _ h
  try dsimp only [Aeneas.Std.uncurry] at h
  cases returned with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok returned =>
    try dsimp only [Aeneas.Std.uncurry] at h
    try simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    cases returned with
    | none =>
      try dsimp only [Aeneas.Std.uncurry] at h
      pool_take
      simp at h
    | some value =>
      rcases value with ⟨program,data⟩
      try dsimp only [Aeneas.Std.uncurry] at h
      obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
      cases b with
      | true =>
        simp only [ite_true] at h
        pool_take
        simp at h
      | false =>
        simp only [Bool.false_eq_true,ite_false] at h
        pool_take
        split at h
        · trace_steps h
        · obtain ⟨decoded,hd,h⟩ := bind_ok_inv _ _ _ h
          cases decoded with
          | Err e =>
            unfold core.result.Result.map_err at h
            trace_steps h
          | Ok value =>
            simp only [core.result.Result.map_err,bind_ok,
              core.result.Result.Insts.CoreOpsTry.branch] at h
            trace_steps h
            all_goals
              have he := Result.ok_injective h
              cases he
              exact ⟨_,_,program,data,_,hinvoke,hb,by
                have views : data.deref = data.slice := by
                  apply Slice.ext
                  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
                simpa only [views] using hd⟩


theorem digest_eq12 (a b : RawDesign1.Nullifier1)
    (h : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31
      (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec aspis_core.field.M31.Insts.CoreCmpPartialEqM31
    (Array.to_slice a) (Array.to_slice b) (by intro x y; simp [aspis_core.field.M31.Insts.CoreCmpPartialEqM31, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, core.cmp.PartialEq.ne.default])
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab


theorem result_request12 (common : PoolV1PairForestTerminalCommonV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (result : PoolV1PairForestTerminalResultV1)
    (h : validate_pool_v1_pair_forest_terminal_result_against_statement_v1 (.Withdrawal common pub) result = .ok (.Ok ())) :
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

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @runtime_decoded12
#check @result_request12
#print axioms runtime_decoded12
#print axioms result_request12
end AspisRefine.State.RawNullifier12
end
```

### AspisStateRawReturnJoin12.lean

Source `docs/research/future-version/lean/refine/AspisStateRawReturnJoin12.lean`, SHA256 `d00d23233044f705e35e22da82e4d3448d1ab2d27d5cab2b9a206e9dafc40236`, attempt `STATE-RAW-r12-AspisStateRawReturnJoin12-1795002129512315000`.

Declarations: `solana_decoded12` :7, `dispatch_decoded12` :54, `terminal_decoded12` :94.

Compiled output / axiom audit:

```text
AspisRefine.State.RawNullifier12.solana_decoded12 : ∀ (invoke : AspisX2.InvocationSemantics)
  (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq) (plan : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
  (proof master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (runtime runtimeOut : AspisX2.pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
  (authenticated : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (h :
    AspisX2.pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
        AspisX2.pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
        plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated, runtimeOut)),
  ∃ metas infos data,
    invoke { program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes } infos Option.none =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (plan.selected_verifier, data))) ∧
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 data.slice =
        Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated.value)
AspisRefine.State.RawNullifier12.dispatch_decoded12 : ∀ (pool_program : solana_pubkey.Pubkey)
  (master checkpoint lane : AspisX2.solana_account_info.AccountInfo)
  (policy : AspisX2.aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (verifier_program proof : AspisX2.solana_account_info.AccountInfo)
  (verifier_checkpoint : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (request : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Aeneas.Std.U64) (invoke : AspisX2.InvocationSemantics)
  (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq) (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (authenticated : AspisX2.pair_forest_dispatch.AuthenticatedPairForestResultV1)
  (h :
    AspisX2.pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program master checkpoint lane policy
        registry_accounts verifier_program proof verifier_checkpoint request current_slot =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated)),
  ∃ b selected metas infos sent data,
    AspisRefine.Pool.payoutEncode request (AspisRefine.Pool.requestPayout request) = Option.some b ∧
      AspisRefine.Pool.payoutDecode b = Option.some (AspisRefine.Pool.requestPayout request) ∧
        ↑sent.slice = ↑b ∧
          invoke { program_id := selected, accounts := metas, data := sent } infos Option.none =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (selected, data))) ∧
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
                data.slice =
              Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok authenticated.value)
AspisRefine.State.RawNullifier12.terminal_decoded12 : ∀ (invoke : AspisX2.InvocationSemantics)
  (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
  (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq) (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
  (program_id : solana_pubkey.Pubkey) (accounts : Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo)
  (inputs : AspisX2.pair_forest.TerminalInputsV1) (layout : AspisX2.pair_forest.PairForestSpendLayoutV1)
  (current_slot : Aeneas.Std.U64) (host hostOut : AspisX2.pair_forest.SolanaPairForestTerminalHostV1)
  (verified : AspisX2.pair_forest.TerminalVerifiedV1)
  (h :
    AspisX2.pair_forest.verify_terminal_v1
        AspisX2.pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
        program_id accounts inputs layout current_slot host =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, hostOut)),
  AspisRefine.Pool.terminalRangesNoWrap layout ∧
    ∃ b selected metas infos sent data common statement,
      AspisRefine.Pool.payoutEncode inputs.request (AspisRefine.Pool.requestPayout inputs.request) = Option.some b ∧
        AspisRefine.Pool.payoutDecode b = Option.some (AspisRefine.Pool.requestPayout inputs.request) ∧
          ↑sent.slice = ↑b ∧
            invoke { program_id := selected, accounts := metas, data := sent } infos Option.none =
                Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok (Option.some (selected, data))) ∧
              AspisRefine.Pool.terminalStatement common inputs.request.public = Aeneas.Std.Result.ok statement ∧
                AspisX2.aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
                      statement verified.authenticated.value =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
                  AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1
                      data.slice =
                    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified.authenticated.value)
'AspisRefine.State.RawNullifier12.solana_decoded12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone]
'AspisRefine.State.RawNullifier12.dispatch_decoded12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.Ref,
 AspisX2.core.cell.RefCell,
 AspisX2.solana_account_info.AccountInfo.try_borrow_data,
 AspisX2.solana_pubkey.Pubkey.create_program_address,
 AspisX2.solana_pubkey.Pubkey.find_program_address,
 AspisX2.solana_pubkey.Pubkey.new_from_array,
 AspisX2.solana_pubkey.Pubkey.to_bytes,
 AspisX2.solana_sdk_ids.bpf_loader.id,
 AspisX2.solana_sdk_ids.loader_v4.id,
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref]
'AspisRefine.State.RawNullifier12.terminal_decoded12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.account_write.invoke_for_return_data_v1,
 solana_sdk_ids.bpf_loader_upgradeable.id,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
 AspisX2.solana_instruction.account_meta.AccountMeta.new_readonly,
 solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq,
 solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref,
 AspisX2.solana_account_info.AccountInfo.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq]
```

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawReturn12

noncomputable section
namespace AspisRefine.State.RawNullifier12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
theorem solana_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ metas infos data,
      invoke {program_id := plan.selected_verifier, accounts := metas, data := plan.request_bytes}
        infos none = .ok (.Ok (some (plan.selected_verifier,data))) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  obtain ⟨metas,infos,program,data,nextRuntime,hinvoke,hne,hd⟩ :=
    runtime_decoded12 _ plan proof master checkpoint lane registry_accounts
      verifier_program verifier_checkpoint runtime runtimeOut authenticated h
  have heq : program = plan.selected_verifier := by
    by_contra hnot
    unfold AspisContracts.SdkTypeModels.poolPubkeyEq at hpub
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      hpub, hnot] at hne
  subst program
  unfold pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
    pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1.invoke_for_return_data_v1 at hinvoke
  obtain ⟨r,hr,hpair⟩ := bind_ok_inv _ _ _ hinvoke
  have hp := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at hp
  rw [hp] at hr
  unfold AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData at hboundary
  exact ⟨metas,infos,data,by simpa only [hboundary] using hr,hd⟩

variable (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)

/-- Complete readonly source dispatch: the actual model-codec bytes are sent
to a successful callee invocation with fresh, verifier-attributed return data. -/
theorem dispatch_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program
      master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint
      request current_slot = .ok (.Ok authenticated)) :
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8),
      payoutEncode request (requestPayout request) = some b ∧
      payoutDecode b = some (requestPayout request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id := selected, accounts := metas, data := sent} infos none =
        .ok (.Ok (some (selected,data))) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok authenticated.value) := by
  unfold pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 at h
  obtain ⟨r,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok plan =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨⟨returned,runtimeOut⟩,hruntime,h⟩ := bind_ok_inv _ _ _ h
    try dsimp only [Aeneas.Std.uncurry] at h
    have he : returned = .Ok authenticated := Result.ok_injective h
    rw [he] at hruntime
    obtain ⟨b,hencode,hcopy⟩ := plan_encodes_request pool_program master checkpoint lane policy
      registry_accounts verifier_program proof verifier_checkpoint request current_slot plan hplan
    have hmodel := (payout_encode_source request b).mpr hencode
    have hdecode := payout_codec_p1 hne request _ _ hmodel
    have hbytes := congrArg Slice.val (byte_vector_copy _ _ hcopy)
    obtain ⟨metas,infos,data,hinvoke,hdResult⟩ := solana_decoded12 invoke hboundary hpub plan
      proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint ()
      runtimeOut authenticated hruntime
    exact ⟨b,plan.selected_verifier,metas,infos,plan.request_bytes,data,hmodel,hdecode,by simpa only [Array.to_slice, Slice.from_val] using hbytes,hinvoke,hdResult⟩

theorem terminal_decoded12
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (current_slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts inputs layout current_slot host = .ok (.Ok verified,hostOut)) :
    terminalRangesNoWrap layout ∧
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8)
      (common : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
      (statement : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1),
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id := selected, accounts := metas, data := sent} infos none =
        .ok (.Ok (some (selected,data))) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        statement verified.authenticated.value = .ok (.Ok ()) ∧
      decode_pool_v1_pair_forest_terminal_result_v1 data.slice = .ok (.Ok verified.authenticated.value) := by
  obtain ⟨hwrap,master,checkpoint,lane,registry,verifier,proof,verifierCheckpoint,
      authenticated,hm,hc,hl,hhost,hcheck,hauth⟩ :=
    verify_terminal_calls _ program_id accounts inputs layout current_slot host hostOut verified h
  unfold pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
    pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1.verify at hhost
  obtain ⟨r,hdispatch,hpair⟩ := bind_ok_inv _ _ _ hhost
  have he := congrArg Prod.fst (Result.ok_injective hpair)
  simp only at he
  rw [he] at hdispatch
  obtain ⟨b,selected,metas,infos,sent,data,hencode,hdecode,hbytes,hinvoke,hdResult⟩ :=
    dispatch_decoded12 program_id master checkpoint lane inputs.master.verifier_policy
      registry verifier proof verifierCheckpoint inputs.request current_slot invoke hboundary hpub hne
      authenticated hdispatch
  obtain ⟨common,statement,hcommon,hstatement,hresult⟩ :=
    authenticated_result_calls master.key checkpoint.key lane.key inputs.master inputs.checkpoint
      inputs.lane inputs.output_lane inputs.request authenticated.value hcheck
  refine ⟨hwrap,b,selected,metas,infos,sent,data,common,statement,
    hencode,hdecode,hbytes,hinvoke,hstatement,?_,?_⟩
  · rw [hauth]; exact hresult
  · rw [hauth]; exact hdResult


set_option pp.fullNames true
set_option pp.piBinderNames true
#check @solana_decoded12
#check @dispatch_decoded12
#check @terminal_decoded12
#print axioms solana_decoded12
#print axioms dispatch_decoded12
#print axioms terminal_decoded12
end AspisRefine.State.RawNullifier12
end
```

### AspisStateRawPublished12.lean

Source `docs/research/future-version/lean/refine/AspisStateRawPublished12.lean`, SHA256 `35b0063155fa70e3af161af39d953f614870d0989bf0772a094fb69860d73402`, attempt `STATE-RAW-r12-AspisStateRawPublished12-1795002497437054000`.

Declarations: `published_projection12` :59, `statement_canonical12` :75, `terminal_published12` :105, `raw_published12` :156.

Compiled output / axiom audit:

```text
AspisRefine.State.RawNullifier12.published_projection12 : ∀ (pool : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
  (h : AspisRefine.State.RawNullifier12.PublishedRoot12 pool root nf decoded),
  AspisRefine.Semantic.absDigest nf = decoded.nullifier ∧ ∀ x ∈ ↑nf, AspisRefine.CanonM31 x
AspisRefine.State.RawNullifier12.statement_canonical12 : ∀
  (s : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1)
  (pub : AspisRefine.Semantic.EmittedPublic) (mpub : AspisRefine.Semantic.ModelPublic)
  (hs : s.semantic_public = Aeneas.Std.Result.ok pub)
  (ha : AspisRefine.Semantic.absPublic pub = Aeneas.Std.Result.ok (Option.some mpub)),
  ∀ x ∈ ↑(AspisRefine.Adapter.statementResult s).nullifier, AspisRefine.CanonM31 x
AspisRefine.State.RawNullifier12.terminal_published12 : ∀ (dc : AspisRefine.Payment.DataCells)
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
  (pub : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
  (request :
    inputs.request.public =
      AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.Withdrawal pub)
  (h :
    AspisX2.pair_forest.verify_terminal_v1 hostInst pool accounts inputs layout slot () =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok verified, ())),
  ∃ decoded, AspisRefine.State.RawNullifier12.Published12 pool accounts data pub.nullifier decoded
AspisRefine.State.RawNullifier12.raw_published12 : ∀ (dc : AspisRefine.Payment.DataCells)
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
    AspisRefine.State.RawDesign1.Withdrawal1 pool
      (AspisRefine.Payment.Execution21.call ix accounts signers before after Bool.true body) key nf),
  ∃ decoded, AspisRefine.State.RawNullifier12.Published12 pool accounts ix.data.slice nf decoded
'AspisRefine.State.RawNullifier12.published_projection12' depends on axioms: [propext,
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
'AspisRefine.State.RawNullifier12.statement_canonical12' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawNullifier12.terminal_published12' depends on axioms: [propext,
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
'AspisRefine.State.RawNullifier12.raw_published12' depends on axioms: [propext,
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
import AspisStateRawReturnJoin12
import AspisSemanticPublicDomains

noncomputable section
namespace AspisRefine.State.RawNullifier12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open aspis_statement.pool_v1.pair_forest_terminal
open AspisRefine.Pool.VaultCons.Trace6
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
local notation "hostInst" => pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1

/-- Outputs retain the exact emitted return-buffer run and its InputImage,
not a supplied model public or nullifier join. -/
def Published12 (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) : Prop :=
  ∃ (inputs : pair_forest.TerminalInputsV1)
    (requestPub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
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
    inputs.request.public = .Withdrawal requestPub ∧ requestPub.nullifier = nf ∧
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
def PublishedRoot12 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) : Prop :=
  match root with
  | .call _ accounts _ _ _ true _ =>
    match root with
    | .call ix _ _ _ _ _ _ => Published12 pool accounts ix.data.slice nf decoded
    | _ => False
  | _ => False

/-- Projection of a proved publication, used only after F9 is applied. -/
theorem published_projection12 (pool : solana_pubkey.Pubkey) (root : Execution21)
    (nf : RawDesign1.Nullifier1) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact)
    (h : PublishedRoot12 pool root nf decoded) :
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

/-- Successful semantic serialization supplies canonical representatives. -/
theorem statement_canonical12
    (s : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1)
    (pub : AspisRefine.Semantic.EmittedPublic) (mpub : AspisRefine.Semantic.ModelPublic)
    (hs : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public s = .ok pub)
    (ha : AspisRefine.Semantic.absPublic pub = .ok (some mpub)) :
    ∀ x ∈ (AspisRefine.Adapter.statementResult s).nullifier.val, AspisRefine.CanonM31 x := by
  obtain ⟨out,hout,_,_⟩ := AspisRefine.SemanticTranscript.abstract_public_bytes pub mpub ha
  cases s with
  | PrivateTransfer c p =>
    simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hs
    cases Result.ok_injective hs
    obtain ⟨hc,_⟩ := AspisRefine.Semantic.public_transfer_canonical_from_success p c.lane_transition out hout
    intro x hx
    change x ∈ p.nullifier.val at hx
    apply hc x
    simp only [List.mem_append]
    tauto
  | Withdrawal c p =>
    simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1.semantic_public] at hs
    cases Result.ok_injective hs
    obtain ⟨hc,_⟩ := AspisRefine.Semantic.public_withdrawal_canonical_from_success p c.lane_transition out hout
    intro x hx
    change x ∈ p.nullifier.val at hx
    apply hc x
    simp only [List.mem_append]
    tauto

/-- Same checked buffer: decoder determinism identifies the Pool result with
NULLIFIER round 3's native result; actual validation binds its nullifier to
THIS loaded request. No nullifier equality is a premise. -/
theorem terminal_published12
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neRow : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (load : pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs))
    (layout : pair_forest.PairForestSpendLayoutV1) (slot : U64) (verified : pair_forest.TerminalVerifiedV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (request : inputs.request.public = .Withdrawal pub)
    (h : pair_forest.verify_terminal_v1 hostInst pool accounts inputs layout slot () = .ok (.Ok verified,())) :
    ∃ decoded, Published12 pool accounts data pub.nullifier decoded := by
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
  rw [request] at statementEq
  have st : statement = .Withdrawal common pub := by
    symm
    simpa only [terminalStatement,pair_forest.withdrawal_terminal_statement_box_v1] using Result.ok_injective statementEq
  rw [st] at checked
  have nf := result_request12 common pub _ checked
  have nativeNf : (AspisRefine.Adapter.statementResult s).nullifier = pub.nullifier := by
    rw [resultEq] at nf
    exact nf
  have canon := statement_canonical12 s nativePub mpub hs ha
  refine ⟨decoded,inputs,pub,layout,slot,verified,common,statement,_,infos,dc,lc,returned,bytes,s,nativePub,proof,mpub,
    load,request,rfl,h,?_,?_,decodedSame,?_,byteEq,hp,success,hs,ha,parse,encoded,set,nativeNf,?_,?_,image⟩
  · rw [request]; exact statementEq
  · rw [st]; exact checked
  · rw [boundary]; exact invoked
  · rw [← nativeNf]; exact nullifier
  · rw [← nativeNf]; exact canon

/-- F9 at the original F6 raw root. Source success is obtained from the
adopted same-frame outcome, never supplied as an independent observation. -/
theorem raw_published12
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
    (withdrawal : RawDesign1.Withdrawal1 pool (.call ix accounts signers before after true body) key nf) :
    ∃ decoded, Published12 pool accounts ix.data.slice nf decoded := by
  obtain ⟨program,tag,inputs,pub,layout,a,load,request,nfeq,_,_,_⟩ := withdrawal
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
  obtain ⟨decoded,published⟩ := terminal_published12 dc lc response boundary eqRow sliceNe pool accounts ix.data.slice inputs load l slot v pub request verify
  rw [nfeq] at published
  exact ⟨decoded,published⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @published_projection12
#check @statement_canonical12
#check @terminal_published12
#check @raw_published12
#print axioms published_projection12
#print axioms statement_canonical12
#print axioms terminal_published12
#print axioms raw_published12
end AspisRefine.State.RawNullifier12
end
```

### AspisStateRawFinal12.lean

Source `docs/research/future-version/lean/refine/AspisStateRawFinal12.lean`, SHA256 `447c264ba0a115078df4134b6feb69b76f0d0d0faeb421054a195d279cdffde7`, attempt `STATE-RAW-r12-AspisStateRawFinal12-1795002554424037000`.

Declarations: `primitives12` :27, `publication12` :43, `state_solvency12` :67, `same_note_commitment12` :97, `canonical_digest_injective12` :107, `extracted_same_nullifier12` :124, `equal_marker12` :148, `no_double_spend_solvency12` :177.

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
AspisRefine.State.RawFinal12.primitives12 : ∀ (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal : AspisRefine.State.RawDesign1.Withdrawal1 pool root key nf),
  AspisRefine.State.RawFinal12.Primitives12 pool root
AspisRefine.State.RawFinal12.publication12 : ∀ (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq) (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
  (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (pool system : solana_pubkey.Pubkey)
  (root : AspisRefine.Payment.Execution21) (rows : AspisRefine.State.RawSequence11.RootRows11 pool system root)
  (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal : AspisRefine.State.RawDesign1.Withdrawal1 pool root key nf),
  ∃ decoded, AspisRefine.State.RawNullifier12.PublishedRoot12 pool root nf decoded
AspisRefine.State.RawFinal12.state_solvency12 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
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
  AspisRefine.State.RawDesign1.Target1 pool token vault ts observations before after ∧
    ∀ t ∈ ts,
      ∀ r ∈ t.1.instructions,
        ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
          AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
            AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
              ∃ decoded, AspisRefine.State.RawNullifier12.PublishedRoot12 pool r nf decoded
AspisRefine.State.RawFinal12.same_note_commitment12 : ∀ (p q : AspisCampaign.Nullifier.Public)
  (w z : AspisR1.SpendRelation.Wspend) (same : AspisRefine.State.RawFinal12.SameNote12 p q w z),
  AspisCampaign.Nullifier.note p w = AspisCampaign.Nullifier.note q z
AspisRefine.State.RawFinal12.canonical_digest_injective12 : ∀ (a b : AspisRefine.State.RawDesign1.Nullifier1)
  (ca : ∀ x ∈ ↑a, AspisRefine.CanonM31 x) (cb : ∀ x ∈ ↑b, AspisRefine.CanonM31 x)
  (same : AspisRefine.Semantic.absDigest a = AspisRefine.Semantic.absDigest b), a = b
AspisRefine.State.RawFinal12.extracted_same_nullifier12 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (item₁ item₂ : AspisCampaign.Submission) (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
  (p q : AspisCampaign.Nullifier.Public) (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1)
  (published₁ : AspisRefine.State.RawNullifier12.PublishedRoot12 pool first nf₁ p)
  (published₂ : AspisRefine.State.RawNullifier12.PublishedRoot12 pool second nf₂ q)
  (extracted₁ : AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w)
  (extracted₂ : AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z)
  (same : AspisRefine.State.RawFinal12.SameNote12 p q w z)
  (binding :
    ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨ AspisCampaign.Nullifier.OwnerKeyCollision w z)),
  nf₁ = nf₂
AspisRefine.State.RawFinal12.equal_marker12 : ∀ (pool system : solana_pubkey.Pubkey)
  (first second : AspisRefine.Payment.Execution21)
  (rows₁ : AspisRefine.State.RawSequence11.RootRows11 pool system first)
  (rows₂ : AspisRefine.State.RawSequence11.RootRows11 pool system second)
  (scope : AspisRefine.State.RawFinal12.SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey)
  (nf : AspisRefine.State.RawDesign1.Nullifier1)
  (withdrawal₁ : AspisRefine.State.RawDesign1.Withdrawal1 pool first key₁ nf)
  (withdrawal₂ : AspisRefine.State.RawDesign1.Withdrawal1 pool second key₂ nf), key₁ = key₂
AspisRefine.State.RawFinal12.no_double_spend_solvency12 : ∀ (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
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
  AspisRefine.State.RawDesign1.Target1 pool token vault ts observations before after ∧
    (∀ t ∈ ts,
        ∀ r ∈ t.1.instructions,
          ∀ (key : solana_pubkey.Pubkey) (nf : AspisRefine.State.RawDesign1.Nullifier1),
            AspisRefine.State.RawDesign1.Withdrawal1 pool r key nf →
              AspisRefine.State.RawDesign1.Recorded1 pool after key nf ∧
                ∃ decoded, AspisRefine.State.RawNullifier12.PublishedRoot12 pool r nf decoded) ∧
      ∀ (prior between suffix : List AspisRefine.Payment.Execution21) (first second : AspisRefine.Payment.Execution21),
        List.flatMap (fun t => t.1.instructions) ts = prior ++ first :: (between ++ second :: suffix) →
          AspisRefine.State.RawFinal12.SameScope12 first second →
            ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : AspisRefine.State.RawDesign1.Nullifier1),
              AspisRefine.State.RawDesign1.Withdrawal1 pool first key₁ nf₁ →
                AspisRefine.State.RawDesign1.Withdrawal1 pool second key₂ nf₂ →
                  ∃ p q,
                    AspisRefine.State.RawNullifier12.PublishedRoot12 pool first nf₁ p ∧
                      AspisRefine.State.RawNullifier12.PublishedRoot12 pool second nf₂ q ∧
                        ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
                          (coin₁ coin₂ : AspisR1.GSConcreteByteDecoderBank.RawCoins)
                          (w z : AspisR1.SpendRelation.Wspend),
                          AspisCampaign.Nullifier.Extracted D item₁ coin₁ p w →
                            AspisCampaign.Nullifier.Extracted D item₂ coin₂ q z →
                              AspisRefine.State.RawFinal12.SameNote12 p q w z →
                                ¬(AspisCampaign.Nullifier.NoteCommitmentCollision p q w z ∨
                                      AspisCampaign.Nullifier.OwnerKeyCollision w z) →
                                  False
'AspisRefine.State.RawFinal12.primitives12' depends on axioms: [propext,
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
'AspisRefine.State.RawFinal12.publication12' depends on axioms: [propext,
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
'AspisRefine.State.RawFinal12.state_solvency12' depends on axioms: [propext,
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
'AspisRefine.State.RawFinal12.same_note_commitment12' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawFinal12.canonical_digest_injective12' depends on axioms: [propext, Classical.choice, Quot.sound]
'AspisRefine.State.RawFinal12.extracted_same_nullifier12' depends on axioms: [propext,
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
'AspisRefine.State.RawFinal12.equal_marker12' depends on axioms: [propext,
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
'AspisRefine.State.RawFinal12.no_double_spend_solvency12' depends on axioms: [propext,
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
import AspisStateRawPublished12
import AspisCampaignNullifier

/-! Round 12. The exact round-1 target plus F9 on the original raw roots.
The same-note result is conditional on successful extraction of those joined
publics and absence of the adopted Poseidon2 binding failure. No probability
or deployment-artifact claim is made. RR and privacy are out of scope. -/
noncomputable section
namespace AspisRefine.State.RawFinal12
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.VaultCons.Trace6 AspisRefine.Pool.VaultConfig.Sequence13
open RawDesign1 RawSequence11 RawNullifier12
open AspisCampaign.Nullifier
open AspisR1

/-- Pure projection of existing F5/F6 rows; no target property. -/
def Primitives12 (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .call ix accounts signers before after true body =>
    ∃ (_eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
      (_bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
      (_sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
      (_borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
      (_outcome : AspisContracts.RuntimePoolOutcome3 pool (.call ix accounts signers before after true body))
      (_owner : AspisContracts.EntryOwner accounts (.call ix accounts signers before after true body)), True
  | _ => True

theorem primitives12 (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal : Withdrawal1 pool root key nf) : Primitives12 pool root := by
  cases root with
  | atom b a => cases withdrawal
  | seq a b => cases withdrawal
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases withdrawal
    | true =>
      have program := withdrawal.1
      simp only [RootRows11,program,ite_true] at rows
      obtain ⟨eqRow,bytesRow,clone,builders,metas,createMeta,allocateMeta,assignMeta,transfer,createExecute,createBoundary,u,s,v,w,ur,sr,ownerFrame,ownerVisible,unsignedCopy,createFrame,createVisible,VerifierAccepts,response,verifierBoundary,verifierFrame,tokenExecute,tokenBoundary,tokenFrame,writeBoundary,borrow,outcome,faithful,sliceEq,sliceNe,systemBuilders,foreign,unsignedReadonly,signedReadonly,verifierReadonly,systemId,entryOwner,_⟩ := rows
      exact ⟨eqRow,bytesRow,sliceEq,borrow,outcome,entryOwner,True.intro⟩

/-- F9 is derived for EVERY selected withdrawal of the SAME committed list. -/
theorem publication12
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (sliceEq : AspisContracts.CoreArraySliceOps.poolSliceArrayEq)
    (sliceNe : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pool system : solana_pubkey.Pubkey) (root : Execution21)
    (rows : RootRows11 pool system root) (key : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal : Withdrawal1 pool root key nf) :
    ∃ decoded, PublishedRoot12 pool root nf decoded := by
  have prim := primitives12 pool system root rows key nf withdrawal
  cases root with
  | atom b a => cases withdrawal
  | seq a b => cases withdrawal
  | call ix accounts signers before after ok body =>
    cases ok with
    | false => cases withdrawal
    | true =>
      obtain ⟨_,_,_,_,outcome,_,_⟩ := prim
      exact raw_published12 dc lc response boundary eqRow sliceEq sliceNe pool ix accounts signers before after body outcome key nf withdrawal

/-- Full compiled round-1 target, plus final marker retention and F9.
Domain1 and RootRows11 retain their existing complete definitions. -/
theorem state_solvency12 (writes : Writes6) (exec : Exec6)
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
    Target1 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot12 pool r nf decoded) := by
  obtain ⟨safety,retained⟩ := f8_from_domain11 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows
  exact ⟨⟨safety,solvency_from_domain1 writes exec pool system token mint pda vault initial ts observations before after domain⟩,
    fun t ht r hr key nf withdrawal => ⟨retained t ht r hr key nf withdrawal,
      publication12 dc lc response boundary eqRow sliceEq sliceNe pool system r (rows t ht r hr) key nf withdrawal⟩⟩

/-- Exact opened note tuple: owner-key digest, input value in M31, asset id,
and salt. Secret key is deliberately absent: owner-key collision is explicit. -/
def openedNote12 (p : Public) (w : AspisR1.SpendRelation.Wspend) :=
  (R0P.ownerKey w.sk, (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact), p.assetId, w.salt)

def SameNote12 (p q : Public) (w z : AspisR1.SpendRelation.Wspend) : Prop :=
  openedNote12 p w = openedNote12 q z

theorem same_note_commitment12 (p q : Public) (w z : AspisR1.SpendRelation.Wspend)
    (same : SameNote12 p q w z) : note p w = note q z := by
  have tuple : R0P.ownerKey w.sk = R0P.ownerKey z.sk ∧
      (w.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) = (z.inputValue.val : AspisV8R15.ExactTowerBase.M31Exact) ∧
      p.assetId = q.assetId ∧ w.salt = z.salt := by
    simpa only [SameNote12,openedNote12,Prod.mk.injEq] using same
  unfold note
  rw [tuple.1,tuple.2.1,tuple.2.2.1,tuple.2.2.2]

/-- Canonicality is derived by F9, not a new extraction premise. -/
theorem canonical_digest_injective12 (a b : Nullifier1)
    (ca : ∀ x ∈ a.val, AspisRefine.CanonM31 x)
    (cb : ∀ x ∈ b.val, AspisRefine.CanonM31 x)
    (same : AspisRefine.Semantic.absDigest a = AspisRefine.Semantic.absDigest b) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · have ha := a.property; have hb := b.property; omega
  · intro i hi hj
    have bound : i < 8 := by have ha := a.property; scalar_tac
    have eq := congrFun same (⟨i,bound⟩ : Fin 8)
    exact AspisRefine.absM31_injective_on _ _
      (ca _ (List.getElem_mem hi)) (cb _ (List.getElem_mem hj)) eq

/-- Under the existing NULLIFIER extraction domain and adopted binding row,
the two native request nullifiers coincide. The witnesses come from actual
successful extractor outputs on exactly these joined parsed public values.
No effectiveness or probability guarantee is inferred from successful extraction. -/
theorem extracted_same_nullifier12
    (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
    (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins) (p q : Public)
    (w z : AspisR1.SpendRelation.Wspend) (pool : solana_pubkey.Pubkey)
    (first second : Execution21) (nf₁ nf₂ : Nullifier1)
    (published₁ : PublishedRoot12 pool first nf₁ p) (published₂ : PublishedRoot12 pool second nf₂ q)
    (extracted₁ : Extracted D item₁ coin₁ p w) (extracted₂ : Extracted D item₂ coin₂ q z)
    (same : SameNote12 p q w z)
    (binding : ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z)) : nf₁ = nf₂ := by
  have equal : p.nullifier = q.nullifier := by
    by_contra different
    exact binding (reuse_collision p q w z (extracted_relation D item₁ coin₁ p w extracted₁)
      (extracted_relation D item₂ coin₂ q z extracted₂) (same_note_commitment12 p q w z same) different)
  obtain ⟨join₁,canon₁⟩ := published_projection12 pool first nf₁ p published₁
  obtain ⟨join₂,canon₂⟩ := published_projection12 pool second nf₂ q published₂
  exact canonical_digest_injective12 nf₁ nf₂ canon₁ canon₂ (join₁.trans (equal.trans join₂.symm))

/-- Same actual index-zero master and program. F6 authenticates this account
from each loaded request. No cross-Pool or cross-master uniqueness is asserted. -/
def SameScope12 : Execution21 → Execution21 → Prop
  | .call _ a _ _ _ true _, .call _ b _ _ _ true _ =>
    ∃ m n, Slice.index_usize a 0#usize = .ok m ∧ Slice.index_usize b 0#usize = .ok n ∧ m.key = n.key
  | _, _ => False

theorem equal_marker12 (pool system : solana_pubkey.Pubkey) (first second : Execution21)
    (rows₁ : RootRows11 pool system first) (rows₂ : RootRows11 pool system second)
    (scope : SameScope12 first second) (key₁ key₂ : solana_pubkey.Pubkey) (nf : Nullifier1)
    (withdrawal₁ : Withdrawal1 pool first key₁ nf) (withdrawal₂ : Withdrawal1 pool second key₂ nf) : key₁ = key₂ := by
  have prim₁ := primitives12 pool system first rows₁ key₁ nf withdrawal₁
  have prim₂ := primitives12 pool system second rows₂ key₂ nf withdrawal₂
  cases first with
  | atom b a => cases withdrawal₁
  | seq a b => cases withdrawal₁
  | call ix₁ accounts₁ signers₁ before₁ after₁ ok₁ body₁ =>
    cases ok₁ with
    | false => cases withdrawal₁
    | true =>
      cases second with
      | atom b a => cases withdrawal₂
      | seq a b => cases withdrawal₂
      | call ix₂ accounts₂ signers₂ before₂ after₂ ok₂ body₂ =>
        cases ok₂ with
        | false => cases withdrawal₂
        | true =>
          obtain ⟨eqRow,bytesRow,sliceEq,borrow₁,outcome₁,owner₁,_⟩ := prim₁
          obtain ⟨_,_,_,borrow₂,outcome₂,owner₂,_⟩ := prim₂
          obtain ⟨m,n,mi,ni,same⟩ := scope
          exact RawAdmission9.equal_withdrawals9 eqRow bytesRow sliceEq pool ix₁ ix₂ accounts₁ accounts₂ signers₁ signers₂ before₁ after₁ before₂ after₂ body₁ body₂ outcome₁ outcome₂ owner₁ owner₂ borrow₁ borrow₂ m n mi ni same nf key₁ key₂ withdrawal₁ withdrawal₂

/-- Positional no-double-spend, on the SAME committed sequence and exact
round-1 solvency domain. Splitting the original list identifies two positions,
even when the root values happen to be equal. All operational hypotheses are
those of state_solvency12; extraction and binding are separately visible. -/
theorem no_double_spend_solvency12 (writes : Writes6) (exec : Exec6)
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
    Target1 pool token vault ts observations before after ∧
    (∀ t ∈ ts, ∀ r ∈ t.1.instructions, ∀ key nf, Withdrawal1 pool r key nf →
      Recorded1 pool after key nf ∧ ∃ decoded, PublishedRoot12 pool r nf decoded) ∧
    ∀ (prior between suffix : List Execution21) (first second : Execution21),
      ts.flatMap (fun t => t.1.instructions) = prior ++ first :: (between ++ second :: suffix) →
      SameScope12 first second →
      ∀ (key₁ key₂ : solana_pubkey.Pubkey) (nf₁ nf₂ : Nullifier1),
      Withdrawal1 pool first key₁ nf₁ → Withdrawal1 pool second key₂ nf₂ →
      ∃ p q : Public, PublishedRoot12 pool first nf₁ p ∧ PublishedRoot12 pool second nf₂ q ∧
      ∀ (D : AspisR1.LiteralByteProtocol.Decoder) (item₁ item₂ : AspisCampaign.Submission)
        (coin₁ coin₂ : GSConcreteByteDecoderBank.RawCoins)
        (w z : AspisR1.SpendRelation.Wspend),
      Extracted D item₁ coin₁ p w → Extracted D item₂ coin₂ q z →
      SameNote12 p q w z →
      ¬ (NoteCommitmentCollision p q w z ∨ OwnerKeyCollision w z) → False := by
  have final := state_solvency12 writes exec pool system token mint pda vault initial ts observations before after domain distinct rows dc lc response boundary eqRow sliceEq sliceNe
  refine ⟨final.1,final.2,?_⟩
  intro prior between suffix first second positions scope key₁ key₂ nf₁ nf₂ withdrawal₁ withdrawal₂
  have rootRows : ∀ r ∈ ts.flatMap (fun t => t.1.instructions), RootRows11 pool system r := by
    intro r hr
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
    exact rows t ht r hr
  have firstMember : first ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  have secondMember : second ∈ ts.flatMap (fun t => t.1.instructions) := by rw [positions]; simp
  obtain ⟨p,published₁⟩ := publication12 dc lc response boundary eqRow sliceEq sliceNe pool system first (rootRows first firstMember) key₁ nf₁ withdrawal₁
  obtain ⟨q,published₂⟩ := publication12 dc lc response boundary eqRow sliceEq sliceNe pool system second (rootRows second secondMember) key₂ nf₂ withdrawal₂
  refine ⟨p,q,published₁,published₂,?_⟩
  intro D item₁ item₂ coin₁ coin₂ w z extracted₁ extracted₂ same binding
  have nfEq := extracted_same_nullifier12 D item₁ item₂ coin₁ coin₂ p q w z pool first second nf₁ nf₂ published₁ published₂ extracted₁ extracted₂ same binding
  subst nf₂
  have firstRows : RootRows11 pool system first := rootRows first (by rw [positions]; simp)
  have secondRows : RootRows11 pool system second := rootRows second (by rw [positions]; simp)
  have keyEq := equal_marker12 pool system first second firstRows secondRows scope key₁ key₂ nf₁ withdrawal₁ withdrawal₂
  subst key₂
  have pairwise := final.1.1.2
  rw [positions] at pairwise
  have tail := (List.pairwise_append.mp pairwise).2.1
  exact (List.pairwise_cons.mp tail).1 second (by simp) key₁ nf₁ nf₁ withdrawal₁ withdrawal₂

set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print openedNote12
#print SameNote12
#print SameScope12
#check @primitives12
#check @publication12
#check @state_solvency12
#check @same_note_commitment12
#check @canonical_digest_injective12
#check @extracted_same_nullifier12
#check @equal_marker12
#check @no_double_spend_solvency12
#print axioms primitives12
#print axioms publication12
#print axioms state_solvency12
#print axioms same_note_commitment12
#print axioms canonical_digest_injective12
#print axioms extracted_same_nullifier12
#print axioms equal_marker12
#print axioms no_double_spend_solvency12
end AspisRefine.State.RawFinal12
end
```

### AspisStateRawAudit12.lean

Source `docs/research/future-version/lean/refine/AspisStateRawAudit12.lean`, SHA256 `bb7a869d5fc5ea8459c88eaedd97682a6f186a9fdb765663071c4c9144fe45ff`, attempt `STATE-RAW-r12-AspisStateRawAudit12-1795002581141085000`.

Declarations: .

Exact source, including every hypothesis and proof:

```lean
import AspisStateRawFinal12

/-! Statement and premise inventory only; no unchanged gate replay. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawNullifier12.Published12
#print AspisRefine.State.RawNullifier12.PublishedRoot12
#print AspisRefine.State.RawDesign1.Domain1
#print AspisRefine.State.RawDesign1.Target1
#print AspisRefine.State.RawDesign1.MarkerSafety1
#print AspisRefine.State.RawDesign1.Solvency1
#print AspisRefine.State.RawSequence11.RootRows11
#print AspisRefine.State.RawSequence11.PoolRows11
#print AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16
#print AspisRefine.Payment.ConcreteVerifierAccepts
#print AspisCampaign.Nullifier.Extracted
#print AspisCampaign.Nullifier.NoteCommitmentCollision
#print AspisCampaign.Nullifier.OwnerKeyCollision
#check @AspisRefine.State.RawNullifier12.digest_eq12
#print axioms AspisRefine.State.RawNullifier12.digest_eq12
```

## Inherited premise expansion references

The audit above prints the exact current `Domain1`, `RootRows11`, `PoolRows11`,
`TransactionEvidence16` and concrete verifier graph. Their recursive primitive
contracts retain the accepted full source definitions in
[STATE-RAW round 11 statements](STATE-RAW-ROUND11-STATEMENTS.md),
[VAULT-CONS round 17 statements](VAULT-CONS-ROUND17-STATEMENTS.md),
[VAULT-CONS round 16 statements](VAULT-CONS-ROUND16-STATEMENTS.md), and the
[round 12 premise inventory](STATE-RAW-ROUND12-RECORD.md). Historical pending
labels there are superseded by the adopted classifications in the round 12 record.

