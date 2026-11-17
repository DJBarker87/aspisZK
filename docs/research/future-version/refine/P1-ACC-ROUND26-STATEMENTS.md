# Round 26 — operational helper statements; concrete target incomplete

These are model/operational helper theorems, not the pinned handler realization. Every new top theorem has full #check and #print axioms below, from final receipts.

## contracts/RuntimeCpi_occurrence25

Receipt: P1-ACC-r26-contract-5; source revision 0a8fe543d404be50dfe9fad0b93d7386fb2d5cf3; SHA-256 6b39215fc80f7f2df0376ad8473496b6e1e2300710c135f048f0e37737960ee1.

```text
AspisContracts.RuntimeCpi.occurrence25 (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step) : Prop
'AspisContracts.RuntimeCpi.occurrence25' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
```

## AspisOccurrenceBoundary26

Receipt: P1-ACC-r26-boundary-6; source revision 0a8fe543d404be50dfe9fad0b93d7386fb2d5cf3; SHA-256 4ed3c8a532e003bcf05090c309530c9f6f969fc6881b0d0588f693d457447332.

```text
AspisRefine.Occurrence25.reached_invocation_attempt26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (i : AspisRefine.Occurrence25.Invocation) (s : AspisRefine.Occurrence25.State)
  (sourceReached : reached parent k (AspisRefine.Occurrence25.Operation.invoke i) s),
  ∃ out a,
    step parent k (AspisRefine.Occurrence25.Operation.invoke i) s out ∧
      out.segment = [a] ∧ a.path = parent ++ [k] ∧ out.cursor = k + 1
'AspisRefine.Occurrence25.reached_invocation_attempt26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.step_cursor26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (op : AspisRefine.Occurrence25.Operation) (s : AspisRefine.Occurrence25.State)
  (out : AspisRefine.Occurrence25.Observation) (observed : step parent k op s out),
  out.cursor = k + AspisRefine.Occurrence25.invocationCount op
'AspisRefine.Occurrence25.step_cursor26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.step_paths26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (op : AspisRefine.Occurrence25.Operation) (s : AspisRefine.Occurrence25.State)
  (out : AspisRefine.Occurrence25.Observation) (observed : step parent k op s out),
  List.map AspisRefine.Occurrence25.Attempt.path out.segment =
    AspisRefine.Occurrence25.paths parent k (AspisRefine.Occurrence25.invocationCount op)
'AspisRefine.Occurrence25.step_paths26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.operational_cursor26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (s : AspisRefine.Occurrence25.State) (ops : List AspisRefine.Occurrence25.Operation)
  (outs : List AspisRefine.Occurrence25.Observation) (endCursor : ℕ) (after : AspisRefine.Occurrence25.State)
  (evaluation : AspisRefine.Occurrence25.Sequence step parent k s ops outs endCursor after),
  endCursor = k + AspisRefine.Occurrence25.invocationCountList ops
'AspisRefine.Occurrence25.operational_cursor26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.operational_paths26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (s : AspisRefine.Occurrence25.State) (ops : List AspisRefine.Occurrence25.Operation)
  (outs : List AspisRefine.Occurrence25.Observation) (endCursor : ℕ) (after : AspisRefine.Occurrence25.State)
  (evaluation : AspisRefine.Occurrence25.Sequence step parent k s ops outs endCursor after),
  List.map AspisRefine.Occurrence25.Attempt.path (AspisRefine.Occurrence25.attempts outs) =
    AspisRefine.Occurrence25.paths parent k (AspisRefine.Occurrence25.invocationCountList ops)
'AspisRefine.Occurrence25.operational_paths26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.operational_attempt_attribution26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (ri : ℕ)
  (s : AspisRefine.Occurrence25.State) (ops : List AspisRefine.Occurrence25.Operation)
  (outs : List AspisRefine.Occurrence25.Observation) (endCursor : ℕ) (after : AspisRefine.Occurrence25.State)
  (evaluation : AspisRefine.Occurrence25.Sequence step [ri] 0 s ops outs endCursor after) (ci : ℕ)
  (a : AspisRefine.Occurrence25.Attempt) (lookup : (AspisRefine.Occurrence25.attempts outs)[ci]? = Option.some a),
  a.path = [ri, ci] ∧ ∃! index, a.path = [index.1, index.2]
'AspisRefine.Occurrence25.operational_attempt_attribution26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.entering_step_total : ∀ (read : AspisRefine.Occurrence25.Reads) (parent : List ℕ) (k : ℕ)
  (op : AspisRefine.Occurrence25.Operation) (s : AspisRefine.Occurrence25.State),
  ∃ out, AspisRefine.Occurrence25.enteringStep read parent k op s out
'AspisRefine.Occurrence25.entering_step_total' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.entering_step_satisfier : ∀ (read : AspisRefine.Occurrence25.Reads),
  AspisContracts.RuntimeCpi.occurrence25 (fun x x_1 x_2 x_3 => True) read (AspisRefine.Occurrence25.enteringStep read)
'AspisRefine.Occurrence25.entering_step_satisfier' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
AspisRefine.Occurrence25.rejecting_step_total : ∀ (parent : List ℕ) (k : ℕ) (op : AspisRefine.Occurrence25.Operation)
  (s : AspisRefine.Occurrence25.State), ∃ out, AspisRefine.Occurrence25.rejectingStep parent k op s out
AspisRefine.Occurrence25.occurrence25_satisfier : ∀ (read : AspisRefine.Occurrence25.Reads),
  AspisContracts.RuntimeCpi.occurrence25 (fun x x_1 x_2 x_3 => True) read AspisRefine.Occurrence25.rejectingStep
AspisRefine.Occurrence25.occurrence25_violator : ∀ (read : AspisRefine.Occurrence25.Reads)
  (i : AspisRefine.Occurrence25.Invocation) (s : AspisRefine.Occurrence25.State),
  ¬AspisContracts.RuntimeCpi.occurrence25 (fun x x_1 x_2 x_3 => True) read AspisRefine.Occurrence25.erasingStep
AspisRefine.Occurrence25.step_signatures : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (op : AspisRefine.Occurrence25.Operation) (s : AspisRefine.Occurrence25.State)
  (out : AspisRefine.Occurrence25.Observation) (observed : step parent k op s out),
  List.map AspisRefine.Occurrence25.Attempt.signature out.segment = AspisRefine.Occurrence25.signatures op
AspisRefine.Occurrence25.ordered_operational_correspondence26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (s : AspisRefine.Occurrence25.State) (ops : List AspisRefine.Occurrence25.Operation)
  (outs : List AspisRefine.Occurrence25.Observation) (endCursor : ℕ) (after : AspisRefine.Occurrence25.State)
  (evaluation : AspisRefine.Occurrence25.Sequence step parent k s ops outs endCursor after),
  AspisRefine.Occurrence25.observedSignatures outs = AspisRefine.Occurrence25.reachedSignatures ops
AspisRefine.Occurrence25.reached_invoke_not_erased26 : ∀ (reached : AspisRefine.Occurrence25.Reached)
  (read : AspisRefine.Occurrence25.Reads) (step : AspisRefine.Occurrence25.Step)
  (RuntimeCpiOccurrence25 : AspisContracts.RuntimeCpi.occurrence25 reached read step) (parent : List ℕ) (k : ℕ)
  (i : AspisRefine.Occurrence25.Invocation) (s : AspisRefine.Occurrence25.State)
  (out : AspisRefine.Occurrence25.Observation)
  (observed : step parent k (AspisRefine.Occurrence25.Operation.invoke i) s out), out.segment ≠ []
AspisRefine.Occurrence25.occurrence_pair_unique26 : ∀ (path : List ℕ) (ri ci rj cj : ℕ) (first : path = [ri, ci])
  (second : path = [rj, cj]), ri = rj ∧ ci = cj
'AspisRefine.Occurrence25.rejecting_step_total' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.occurrence25_satisfier' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.occurrence25_violator' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.step_signatures' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.ordered_operational_correspondence26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.reached_invoke_not_erased26' depends on axioms: [propext,
 solana_pubkey.Pubkey,
 AspisX2.alloc.rc.Rc,
 AspisX2.core.cell.RefCell]
'AspisRefine.Occurrence25.occurrence_pair_unique26' depends on axioms: [propext]
```

## Locations and limits

`contracts/RuntimeCpi_occurrence25.lean:260` defines the proposed contract. Its full definition is in source, with clauses 1–5 reproduced verbatim above it. The #check here is its full type, not a claim that the owner has instantiated it.

- `AspisOccurrenceBoundary26.lean:24` `rejecting_step_total`: Synthetic contract witness/check only; not actual source or validator behavior.
- `AspisOccurrenceBoundary26.lean:27` `occurrence25_satisfier`: Synthetic contract witness/check only; not actual source or validator behavior.
- `AspisOccurrenceBoundary26.lean:64` `entering_step_total`: Synthetic contract witness/check only; not actual source or validator behavior.
- `AspisOccurrenceBoundary26.lean:67` `entering_step_satisfier`: Synthetic contract witness/check only; not actual source or validator behavior.
- `AspisOccurrenceBoundary26.lean:86` `occurrence25_violator`: Synthetic contract witness/check only; not actual source or validator behavior.
- `AspisOccurrenceBoundary26.lean:97` `reached_invocation_attempt26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:122` `step_signatures`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:136` `ordered_operational_correspondence26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:153` `reached_invoke_not_erased26`: A supplied reached-step observation has a nonempty segment; does not exclude erasedTransaction24.
- `AspisOccurrenceBoundary26.lean:163` `occurrence_pair_unique26`: Mathematical injectivity of a two-component path only.
- `AspisOccurrenceBoundary26.lean:188` `step_cursor26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:197` `step_paths26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:210` `operational_cursor26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:224` `operational_paths26`: Conditional operational helper over supplied Reached/Step/Sequence; no concrete emitted-handler instance.
- `AspisOccurrenceBoundary26.lean:255` `operational_attempt_attribution26`: Unique occurrence pair for an attempt in a supplied Sequence at parent=[ri], cursor=0; not settlement existence or validator membership.

## All hypotheses and their justification

`RuntimeCpiOccurrence25` is exactly the explicit unadopted conditional hypothesis authorized by the round-26 brief. `reached`, `read`, `step` are the supplied operation-domain and observation/read interpretations, not behavior proofs. Parent/cursor/operation/state/output binders are arbitrary operation data. `observed` and `sourceReached` select one operational step in those interpretations. `evaluation : Sequence ...` selects a finite operational derivation for the generic induction theorems; no theorem here supplies it from `SourceCall21` or identifies it with a validator root. This is a local helper precondition, NOT a discharged realization premise. `lookup` selects one attempt position; it does not assert a settlement or root identity. `first` and `second` in the path-injectivity lemma are path equations only. Synthetic satisfiers use the all-operations domain, not an actual source reach interpretation; totality is proved, so these are not vacuous empty observations. There is no PlatformWord64 premise, handler-list equality, payoutFields assumption, or new trust adoption.

## Bound before/after — unchanged, NOT the requested revised bound

The actual source-to-operational/validator bridge is unfinished. Consequently no attribution content was removed from `settlementPayout22`; no conditional restatement of the probability theorem is claimed. In particular, merely adding an unused occurrence-contract hypothesis to the old theorem would not discharge attribution. The original full check and axioms follow, reused from accepted X20 receipt P1-ACC-r23-bound-1. Before = after: same producer, event, quantifiers, indices and loss terms. Fresh source-hash evidence and receipt citation are in P1-ACC-ROUND26-INPUTS.json.

```text
AspisRefine.Payment.produced_settlement_without_extraction_bound23 : ∀ (D : AspisR1.LiteralByteProtocol.Decoder)
  (X : AspisR1.LiteralByteProtocol.Extractor) (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
  (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap) (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
  (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
  (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
  (ContractClone : AspisContracts.TrustedStd.rangeClone) (dc : AspisRefine.Payment.DataCells)
  (lc : AspisRefine.Payment.LamportCells) (fallback : AspisRefine.Stage2.EntryContext)
  (defaultInput : AspisR1.OraclePortStoredExperimentC4.Input)
  (A :
    AspisV8R19.MemoizedProgramLaw.Program AspisV8R19.DuplexFrames.Bytes AspisV8R19.SourceDuplexStep.State
      (AspisRefine.Payment.PaymentRun19 × AspisRefine.Payment.Transaction21))
  (Q : ℕ)
  (hq :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      (AspisV8R19.MemoizedProgramLaw.eval H A).1.length ≤ Q)
  (g : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) (x : AspisR1.LiteralTranscript.Public)
  (amount : ℕ) (destination : AspisRefine.Adapter.Address)
  (atom : AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (invoke :
    AspisX2.solana_instruction.Instruction →
      Aeneas.Std.Slice AspisX2.solana_account_info.AccountInfo →
        List solana_pubkey.Pubkey →
          AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Bool → AspisRefine.Payment.Execution21 → Prop)
  (rollback :
    AspisX2.PhysicalAccountState →
      AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → AspisX2.PhysicalAccountState → Prop)
  (vault : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → solana_pubkey.Pubkey)
  (rootIndex cpiIndex : ℕ) (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
  (response : AspisX2.InvocationSemantics)
  (boundary :
    AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (AspisRefine.Pool.verifierInvocation (AspisRefine.Payment.ConcreteVerifierAccepts dc lc) response))
  (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
  (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) (enter : AspisRefine.Payment.Targets.ValidatorEntry)
  (entryReconstruction : AspisRefine.Payment.Targets.EntryReconstruction dc lc enter)
  (entryBorrowDomain : AspisRefine.Payment.Targets.EntryBorrowDomain dc lc)
  (execute : AspisRefine.Payment.Targets.ValidatorExecution)
  (pinnedExecution :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.PinnedExecution
        (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
            fallback).program_id
        execute)
  (writes : AspisRefine.Payment.InvocationWrites)
  (form6 : AspisContracts.RuntimeCpi_RuntimeReturnData.paymentWrites writes)
  (setWrites :
    solana_pubkey.Pubkey → Aeneas.Std.Slice Aeneas.Std.U8 → Aeneas.Std.Result AspisRefine.Payment.ReturnWrites)
  (form5 : AspisContracts.RuntimeReturnData.paymentSetWrite setWrites)
  (setterSuffix :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.Targets.SetterSuffix dc lc
        (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
            fallback).program_id
        writes setWrites)
  (imageHash : solana_pubkey.Pubkey → Aeneas.Std.U64 → String)
  (idImage :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        AspisRefine.Payment.Targets.VerifierImageAt imageHash
          (AspisRefine.Payment.runContext19 dc lc ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H)
              fallback).program_id
          ((fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1) H).slot)
  (computeUnits : (AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State) → ℕ) (computeBudget : ℕ)
  (cu :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        computeUnits H ≤ computeBudget)
  (runtimeDigest :
    ∀ (H : AspisV8R19.DuplexFrames.Bytes → AspisV8R19.SourceDuplexStep.State),
      AspisRefine.Payment.settlementPayout22 atom invoke rollback
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
          (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
          (fun H =>
            (AspisRefine.Payment.contextInput23 defaultInput
                (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                  fallback)).statement)
          vault rootIndex cpiIndex H x amount destination →
        AspisContracts.RuntimeSha256Value.digest H),
  (AspisV8R19.OracleResampling.mean fun H =>
      AspisV8R19.OracleResampling.mean fun coins =>
        AspisV8R19.CausalFirstHitUnionBound.indicator
          (AspisRefine.Payment.payWithoutExtraction19
            (AspisRefine.Payment.settlementPayout22 atom invoke rollback
              (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.1)
              (fun H => (AspisV8R19.MemoizedProgramLaw.eval H A).2.2)
              (fun H =>
                (AspisRefine.Payment.contextInput23 defaultInput
                    (AspisRefine.Payment.runContext19 dc lc (AspisV8R19.MemoizedProgramLaw.eval H A).2.1
                      fallback)).statement)
              vault rootIndex cpiIndex)
            D (AspisRefine.Payment.producingProver23 dc lc fallback defaultInput A)
            (AspisRefine.Extension.extendWith
              (AspisRefine.LengthDomain.domain
                (AspisRefine.LengthDomain.lengthLimit
                  (AspisRefine.Payment.producingProver23 dc lc fallback defaultInput A)))
              H g)
            x amount destination coins)) ≤
    AspisR1.BinCombinedMerkleCollision.kappa (Q + 1111) +
            (↑Q * AspisPerStep.RowStarts.capMax + AspisRowStarts40.verifierCharge40) +
          1 / 2 ^ 126 +
        1 / 2 ^ 454 +
      AspisRefine.Payment.poolJoinLoss19
'AspisRefine.Payment.produced_settlement_without_extraction_bound23' depends on axioms: [propext,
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
 AspisX2.solana_system_interface.instruction.allocate_with_seed,
 AspisX2.solana_system_interface.instruction.assign_with_seed,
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
 AspisX2.Slice.Insts.CoreCmpPartialEqArray.ne,
 AspisX2.alloc.vec.Vec.into_boxed_slice,
 AspisX2.core.bool.Bool.then_some,
 AspisX2.core.option.Option.as_ref,
 AspisX2.core.option.Option.unwrap_or_default,
 AspisX2.core.result.Result.is_err,
 AspisX2.core.result.Result.is_ok_and,
 AspisX2.core.result.Result.ok,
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
 AspisX1.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.result.Result.Insts.CoreCloneClone.clone,
 AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref,
 AspisX2.core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 AspisX1.core.iter.traits.iterator.Iterator.any.default,
 AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone]
```
