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
