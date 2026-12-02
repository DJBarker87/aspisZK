import AspisPaymentRuntimeJoin19
import AspisPoolPaymentBridge
import AspisPaymentTransport

set_option autoImplicit false
noncomputable section
namespace AspisRefine.Payment
open Aeneas Aeneas.Std AspisRefine.Pool AspisRefine.Stage2
open AspisX2
attribute [local instance] Classical.propDecidable

/-- Data only: the arguments/results of the pinned public Pool handler. -/
structure PaymentRun19 where
  program : solana_pubkey.Pubkey
  accounts : Slice solana_account_info.AccountInfo
  data : Slice U8
  slot : U64
  rent : solana_rent.Rent
  before : processor.SolanaPoolCpiRuntimeV1
  after : processor.SolanaPoolCpiRuntimeV1

/-- Successful public handler, including its final writes. This is a source
observable, not a definition of physical token settlement. -/
def HandlerSuccess19 (r : PaymentRun19) : Prop :=
  pair_forest.process_pair_forest_terminal_v1
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    r.program r.accounts r.data r.slot r.rent r.before = .ok (.Ok (),r.after)

/-- Source-compatible context candidates. The request image is retained.
No model verdict,
extraction fact or probability bound occurs in this relation. -/
def RunContext19 (dc : DataCells) (lc : LamportCells)
    (r : PaymentRun19) (c : EntryContext) : Prop :=
  ∃ inputs layout verified hostOut ix infos returned owned current bytes requestBytes,
    pair_forest.load_terminal_inputs_v1 r.program r.accounts r.data = .ok (.Ok inputs) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      r.program r.accounts inputs layout r.slot () = .ok (.Ok verified,hostOut) ∧
    payoutEncode inputs.request (requestPayout inputs.request) = some requestBytes ∧
    ix.data.slice.val = requestBytes.val ∧
    ConcreteVerifierAccepts dc lc ix infos returned ∧
    paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned,current) ∧
    AspisX1.r1_pool_adapter.owned.stage2_owned ix.program_id owned ix.data.slice current =
      .ok (.Ok bytes) ∧ c = ⟨ix.program_id,owned,ix.data.slice,current⟩

/-- The source-to-entry acceptance step is proved, rather than placed in the
experiment hypothesis. The concrete form-6 interpretation is still a target. -/
theorem handler_context19
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PaymentRun19) (h : HandlerSuccess19 r) :
    ∃ c, RunContext19 dc lc r c := by
  obtain ⟨hostOut,hh⟩ := terminal_process_call
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    r.program r.accounts r.data r.slot r.rent r.before r.after h
  obtain ⟨inputs,layout,marker,plan,feePlan,created,rt1,rt2,host1,verified,master,image,
    hload,hprepare,hverify,hmaster,hsettle,himage,hwrite⟩ := terminal_handler_calls
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      r.program r.accounts r.data r.slot r.rent r.before r.after () hostOut hh
  obtain ⟨b,selected,metas,infos,sent,returned,common,statement,he,hd,hbytes,ha,hst,hresult⟩ :=
    terminal_verifier_accepts (ConcreteVerifierAccepts dc lc) response boundary eqContract neContract
      r.program r.accounts inputs layout r.slot () host1 verified hverify
  obtain ⟨owned,current,bytes,resultData,hs,ho,hp,hentry,hr,hb⟩ := ha
  exact ⟨⟨selected,owned,sent.slice,current⟩,inputs,layout,verified,host1,
    ⟨selected,metas,sent⟩,infos,some (selected,returned),owned,current,bytes,b,
    hload,hverify,he,hbytes,⟨owned,current,bytes,resultData,hs,ho,hp,hentry,hr,hb⟩,hs,ho,rfl⟩

/-- Choose only among contexts of THIS run; fallback is used off that domain.
This introduces no conditioning of the oracle distribution. -/
def runContext19 (dc : DataCells) (lc : LamportCells) (r : PaymentRun19)
    (fallback : EntryContext) : EntryContext :=
  if h : ∃ c, RunContext19 dc lc r c then Classical.choose h else fallback

 theorem run_context19_spec
    (dc : DataCells) (lc : LamportCells) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PaymentRun19) (fallback : EntryContext) (h : HandlerSuccess19 r) :
    RunContext19 dc lc r (runContext19 dc lc r fallback) := by
  have he := handler_context19 dc lc response boundary eqContract neContract r h
  simp only [runContext19,dite_eq_left he]
  exact Classical.choose_spec he

 theorem run_context19_accepts (dc : DataCells) (lc : LamportCells)
    (r : PaymentRun19) (c : EntryContext) (h : RunContext19 dc lc r c) :
    ∃ bytes, AspisX1.r1_pool_adapter.owned.stage2_owned
      c.program_id c.accounts c.data c.current_slot = .ok (.Ok bytes) := by
  obtain ⟨inputs,layout,verified,hostOut,ix,infos,returned,owned,current,bytes,requestBytes,
    hload,hverify,he,hbytes,ha,hs,ho,rfl⟩ := h
  exact ⟨bytes,ho⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @handler_context19
#print axioms handler_context19
#check @run_context19_spec
#print axioms run_context19_spec
#check @run_context19_accepts
#print axioms run_context19_accepts
end AspisRefine.Payment
end
