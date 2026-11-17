import AspisCampaignQueryRhoCode

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AspisCampaign.SemanticCode
open Aeneas Aeneas.Std AspisX1 AspisRefine aspis_r1_cost_probe
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft
attribute [local irreducible] Messages.causalState AspisV8R19.Q22SamplerProgram.challengeRun

theorem query_done_replay {α : Type} (H J : Oracle) (a : α) :
    eval J (DigCode.done a).program = eval H (DigCode.done a).program := rfl

/-- Address coverage supplies recorded answers; evaluation preserves order,
repeated reads, pure failures and divergence. -/
theorem replay_of_row_keys {α : Type} (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle) (code : DigCode α)
    (n : Nat) (hn : n < 40)
    (keys : DigCode.trace H code = (eval H (AspisR33.chainR33 (AspisR33.pr D)
      input.stored H input.statement input.proof n).toProgram).1.map Prod.fst) :
    eval (replayOracle (SourceObservations.modelRun D input H).1) code.program = eval H code.program := by
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hp
  have hk : pair.1 ∈ DigCode.trace H code := List.mem_map.mpr ⟨pair,hp,rfl⟩
  rw [keys] at hk
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp hk
  have covered := model_chain_log_covered D input H n hn a ha
  rw [model_recorded_answer D input H pair.1 ⟨a.2,by rw [← eq]; exact covered⟩]

/-- Caller reachability supplies both the query start and rho continuation.
No query/rho or whole-verifier success is a theorem premise. -/
theorem reached_query_rho_replay
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (D : LiteralByteProtocol.Decoder) (pub : SourcePublic) (proof : Slice U8)
    (input : OraclePortStoredExperimentC4.Input)
    (scratch : alloc.vec.Vec U8) (source : verifier.View × r1_wire.Prefix)
    (image : Stage2.InputImage pub proof input)
    (cut : Parser.packedAllocatedParsePath proof scratch source) (H : Oracle)
    (sem : r1_semantic.Verified Unit)
    (hsem : Parser.semanticAfterPrefix (dig H) pub () source.2 = .ok (.Ok sem))
    (o : OpeningOut) (hopen : openingPrefix (dig H) sem source.1 = .ok o) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
      (queryRhoCode source.1 o).program = eval H (queryRhoCode source.1 o).program := by
  let J := replayOracle (SourceObservations.modelRun D input H).1
  have buffered := Parser.allocated_cut_buffered proof scratch source cut
  have hp := Messages.packed_parsed ContractNe proof source buffered
  obtain ⟨mpub,parsed,hpub,hparse,keys⟩ := model_query_rho_keys D pub proof input image H
  have ep := Option.some.inj (hparse.symm.trans hp)
  subst parsed
  have hfull : r1_semantic.verify_unobserved (dig H) pub source.1.semantic () = .ok (.Ok sem) := by
    have hpath := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hparse⟩ := hpath
    rw [Parser.verify_unobserved_prefix_factor,hparse]
    simpa only [bind_ok] using hsem
  have state := opening_success_state ContractNe D (AspisRows40.Protocol.protocol D).extract
    H pub mpub proof source sem o hpub buffered hfull hopen
  let st := Messages.causalState H mpub (codecModelBytes proof) (Parser.abstractPackedParsed proof source) 31
  have f31 : FinalRows.framed source.1.final_message =
      rowBytes (Messages.storedView (codecModelBytes proof) (Parser.abstractPackedParsed proof source)) 31 := by
    rw [Messages.native_frame]
    exact Messages.packed_viewSupplier_bytes ContractNe D (AspisRows40.Protocol.protocol D).extract
      mpub proof source H buffered 31 (by omega) (by omega)
  have f32 : FinalRows.framed (Array.to_slice (Aeneas.Std.Array.empty U8)) =
      rowBytes (Messages.storedView (codecModelBytes proof) (Parser.abstractPackedParsed proof source)) 32 := by
    rw [Messages.native_frame]
    exact Messages.packed_viewSupplier_bytes ContractNe D (AspisRows40.Protocol.protocol D).extract
      mpub proof source H buffered 32 (by omega) (by omega)
  have hpath := (Parser.packed_buffered_path_iff ContractNe proof source).mp buffered
  obtain ⟨_,_,_,_,_,_,semantic,y1,_,_,_,_,_,_,hview,_⟩ := hpath
  have hv := Messages.wide_view_variant proof semantic y1 source.1 hview
  unfold queryRhoCode
  simp only [hv,Messages.folds_s2,Bind.bind,code_pure_ok,code_bind_done,ite_true,state]
  unfold queryRhoAtCode
  simp only [Bind.bind]
  apply reached_eval_bind H J
  · apply replay_of_row_keys D input H _ 31 (by omega)
    rw [(Transcript.queries_byte_behavior H st 31#u8 (by scalar_tac) source.1.final_message).2.1,
      keys 31 (by omega)]
    dsimp only
    simp only [FinalRows.framed] at f31
    rw [f31]
    rfl
  · intro pair hquery
    rw [Transcript.queries_source] at hquery
    rcases pair with ⟨r,t5⟩
    cases r with
    | Err e => exact query_done_replay H J _
    | Ok qs =>
      obtain ⟨r,st',hr,hm,hst⟩ := Transcript.queries_model ContractMap H st 31#u8 (by scalar_tac) source.1.final_message
      rw [hr] at hquery
      have t5state : t5 = ⟨bytesOf (Messages.queryTail H mpub (codecModelBytes proof)
          (Parser.abstractPackedParsed proof source)).2,()⟩ := by
        cases r with
        | Err e => simp [Transcript.queryFinishValue] at hquery
        | Ok vs =>
          have he := Prod.mk.inj (Result.ok_injective hquery)
          rw [← he.2,hst]
          simp only [Messages.queryTail,FinalRows.framed] at f31 ⊢
          rw [f31]
          rfl
      simp only [uncurry,t5state,lift,code_pure_ok,code_bind_done]
      have nowrap : U8.wrapping_add 31#u8 1#u8 = 32#u8 := by decide
      rw [nowrap]
      apply reached_eval_bind H J
      · apply replay_of_row_keys D input H _ 32 (by omega)
        rw [(Transcript.scalar_k_byte_behavior H _ 32#u8 (by scalar_tac) _).2,
          keys 32 (by omega)]
        dsimp only
        simp only [FinalRows.framed] at f32
        rw [← f32]
        rfl
      · intro pair h
        rcases pair with ⟨rho,t6⟩
        exact query_done_replay H J _

#print axioms query_done_replay
#print axioms replay_of_row_keys
#print axioms reached_query_rho_replay
end AspisCampaign.SemanticCode
end
