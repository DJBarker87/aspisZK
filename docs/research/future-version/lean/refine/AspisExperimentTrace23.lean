import AspisSettlementPaymentBound22
import AspisR33WordRun

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisRefine.Stage2
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4
open AspisFuture.StageD
open AspisV8R19.CausalFirstHitUnionBound
attribute [local instance] Classical.propDecidable
attribute [local irreducible] runContext19 observed


/-- A transaction-independent free prover can return any input at zero queries.
Thus it cannot universally identify a fixed settlement statement. -/
theorem free_prover_statement_impossible23 (defaultInput : Input) (H : Bytes → State)
    (x : LiteralTranscript.Public) :
    ¬ ∀ P : Prover, (eval H P).2.statement = x := by
  intro all
  let y : LiteralTranscript.Public := { x with tag := if x.tag = 0 then 1 else 0 }
  let i : Input := { defaultInput with statement := y }
  have same := all (.done i)
  have tags := congrArg (fun p : LiteralTranscript.Public => p.tag) same
  change (if x.tag = 0 then 1 else 0) = x.tag at tags
  split at tags <;> simp_all

/-- Native observation postprocessing; all errors keep the supplied default.
No oracle parameter, acceptance predicate or image proof is supplied by a caller. -/
def contextInput23 (defaultInput : Input) (c : EntryContext) : Input :=
  if ho : ∃ o, observed AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 c = .ok (.Ok o) then
    let o := Classical.choose ho
    if hp : ∃ pub, AspisRefine.Semantic.absPublic o.2.1 = .ok (some pub) then
      match AspisOneTx.parseSummed (codecModelBytes o.2.2.1) with
      | some parsed =>
        { statement := Classical.choose hp, stored := codecModelBytes o.2.2.1,
          proof := Messages.baseMsgs (codecModelBytes o.2.2.1) parsed }
      | none => defaultInput
    else defaultInput
  else defaultInput

/-- The causal adversary produces the complete run and transaction, including
failure paths. P is derived by oracle-independent postprocessing, never free.
This is a model producer interface, not a source prover implementation. -/
def producingProver23 (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21)) : Prover :=
  AspisV8R19.OracleProgramOps.bind A fun out =>
    .done (contextInput23 defaultInput (runContext19 dc lc out.1 fallback))

theorem producer_eval23 (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21))
    (H : Bytes → State) :
    eval H (producingProver23 dc lc fallback defaultInput A) =
      ((eval H A).1, contextInput23 defaultInput
        (runContext19 dc lc (eval H A).2.1 fallback)) := by
  simp only [producingProver23, AspisV8R19.OracleProgramOps.eval_bind, eval, List.append_nil]

/-- Exact ordered producer history, with duplicates retained; no queries are
added by postprocessing, and the Q budget is consequently unchanged. -/
theorem producer_history23 (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21))
    (H : Bytes → State) :
    (eval H (producingProver23 dc lc fallback defaultInput A)).1 = (eval H A).1 := by
  rw [producer_eval23]

theorem context_input_image23
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (defaultInput : Input) (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (o : Observation) (ho : observed (AspisRefine.dig H) c = .ok (.Ok o)) :
    InputImage o.2.1 o.2.2.1 (contextInput23 defaultInput c) := by
  have accepted := (observed_runtime_iff c H runtime).mp ⟨o,ho⟩
  obtain ⟨i,⟨o',ho',hi⟩,_⟩ := deployed_acceptance_oca_lib D X ContractNe ContractMap
    ContractAny ContractUnwrap ContractReserve ContractClone c H runtime accepted
  have eo : o' = o := core.result.Result.Ok.inj (Result.ok_injective (ho'.symm.trans ho))
  subst o'
  have hn : observed AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 c = .ok (.Ok o) := by
    rw [AspisRefine.solana_instance_eq H runtime]
    exact ho
  obtain ⟨pub,parsed,hpub,hparse,_,_,_⟩ := hi
  have obs : ∃ o, observed AspisX1.SolanaDigest.Insts.Aspis_coreDigestDigest32 c = .ok (.Ok o) := ⟨o,hn⟩
  have same : Classical.choose obs = o :=
    core.result.Result.Ok.inj (Result.ok_injective ((Classical.choose_spec obs).symm.trans hn))
  simp only [contextInput23, dif_pos obs, same]
  have pubs : ∃ pub, AspisRefine.Semantic.absPublic o.2.1 = .ok (some pub) := ⟨pub,hpub⟩
  have samePub : Classical.choose pubs = pub :=
    Option.some.inj (Result.ok_injective ((Classical.choose_spec pubs).symm.trans hpub))
  simp only [dif_pos pubs, samePub, hparse]
  exact ⟨pub,parsed,hpub,hparse,rfl,rfl,fun _ _ => rfl⟩

/-- The successful native observation supplies precisely the experiment input,
including stored proof bytes, public image and every erased off-33 message. -/
theorem producer_inputImage23
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21))
    (H : Bytes → State) (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (o : Observation)
    (ho : observed (AspisRefine.dig H)
      (runContext19 dc lc (eval H A).2.1 fallback) = .ok (.Ok o)) :
    InputImage o.2.1 o.2.2.1 (eval H (producingProver23 dc lc fallback defaultInput A)).2 := by
  rw [producer_eval23]
  exact context_input_image23 D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone defaultInput _ H runtime o ho

/-- The statement label is derived from the same native observation; it is
not a freely supplied statementAt. -/
theorem producer_statementImage23
    (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21))
    (H : Bytes → State) (x : LiteralTranscript.Public)
    (label : (contextInput23 defaultInput
      (runContext19 dc lc (eval H A).2.1 fallback)).statement = x) :
    (eval H (producingProver23 dc lc fallback defaultInput A)).2.statement = x := by
  rw [producer_eval23]
  exact label

/-- Complete model verifier suffix on the SAME H, not a claim about a native
query log. Native Digest32 returns values and exposes no log in Observation. -/
theorem producer_verifier_history23
    (D : LiteralByteProtocol.Decoder)
    (dc : DataCells) (lc : LamportCells) (fallback : EntryContext)
    (defaultInput : Input) (A : Program Bytes State (PaymentRun19 × Transaction21))
    (H : Bytes → State) :
    (AspisR33.WordRun.Run40 D (producingProver23 dc lc fallback defaultInput A) H).1 =
      (eval H A).1 ++
        (eval H (FS2.verifier (AspisRows40.Protocol.protocol D) (fun _ _ => true)
          (AspisR33.WordRun.Run40 D (producingProver23 dc lc fallback defaultInput A) H).2.1.1
          (AspisR33.WordRun.Run40 D (producingProver23 dc lc fallback defaultInput A) H).2.1.2)).1 := by
  rw [AspisR33.WordRun.trace_eq, producer_history23]

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @free_prover_statement_impossible23
#print axioms free_prover_statement_impossible23
#check @producer_eval23
#print axioms producer_eval23
#check @producer_history23
#print axioms producer_history23
#check @context_input_image23
#print axioms context_input_image23
#check @producer_inputImage23
#print axioms producer_inputImage23
#check @producer_statementImage23
#print axioms producer_statementImage23
#check @producer_verifier_history23
#print axioms producer_verifier_history23
end AspisRefine.Payment
end
