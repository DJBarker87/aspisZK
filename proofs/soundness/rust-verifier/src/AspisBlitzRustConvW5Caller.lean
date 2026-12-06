import AspisBlitzRustConvSourceBoundary
import AspisBlitzRustConvW4Budget
import AspisBlitzRustConvW4Caller

/-! Oracle-free caller preflight, the filter S and image selector, the
per-input forward theorem under the lane's adopted rows, and the exact
conditional verdict composition.  The coinductive source Result is never
pattern matched: S and the image are defined by an existential statement
about the preflight equation (mathematically oracle-free, NOT an executable
syntax recogniser). -/
set_option autoImplicit false
noncomputable section
namespace AspisBlitzRustConvW5
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open AspisRefine AspisRefine.Stage2
open AspisRefine.Semantic
open AspisR1 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustConv
attribute [local instance] Classical.propDecidable

abbrev CallerInputs := Statement × Join.Public × Slice U8

def callerInputs (c : EntryContext) :
    Result (core.result.Result CallerInputs solana_program_error.ProgramError) :=
  entry (fun s pub proof => .ok (.Ok (s,pub,proof)))
    c.program_id c.accounts c.data c.current_slot

/-- Successful source entry identifies the exact same caller preflight tuple,
including every caller-only check, rather than merely some successful image. -/
theorem entry_caller_inputs {α : Type}
    (next : Statement → Join.Public → Slice U8 → Result (core.result.Result α solana_program_error.ProgramError))
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError) (out : α)
    (h : entry next program_id accounts data slot = .ok (.Ok out)) :
    ∃ s pub proof,
      callerInputs ⟨program_id,accounts,data,slot⟩ = .ok (.Ok (s,pub,proof)) ∧
      next s pub proof = .ok (.Ok out) := by
  unfold entry at h
  dsimp only at h
  split at h
  · simp at h
  ·
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨magic,hmagic,h⟩ := h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨request,hrequest,h⟩ := h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨bad,hbad,h⟩ := h
    split at h
    · simp at h
    ·
      rw [AspisRefine.Parser.bind_eq_ok_iff] at h
      obtain ⟨validated,hvalidated,h⟩ := h
      cases validated with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨a0,ha0,h⟩ := h
        rw [AspisRefine.Parser.bind_eq_ok_iff] at h
        obtain ⟨proof_data_result,hdata,h⟩ := h
        cases proof_data_result with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
        | Ok proof_data =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨a6,ha6,h⟩ := h
          rw [AspisRefine.Parser.bind_eq_ok_iff] at h
          obtain ⟨checkpoint_result,hcheckpoint,h⟩ := h
          cases checkpoint_result with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
          | Ok checkpoint_data =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨start,hstart,h⟩ := h
            rw [AspisRefine.Parser.bind_eq_ok_iff] at h
            obtain ⟨endopt,hend,h⟩ := h
            cases endopt with
            | none => simp at h
            | some stop =>
              dsimp only at h
              split at h
              · simp at h
              ·
                rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                obtain ⟨valid,hvalid,h⟩ := h
                cases valid with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
                | Ok u =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq] at h
                  cases u
                  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                  obtain ⟨n,hn,h⟩ := h
                  split at h
                  · simp at h
                  ·
                    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨pub,hpub,h⟩ := h
                    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
                    obtain ⟨proof,hproof,h⟩ := h
                    refine ⟨val.statement,pub,proof,?_,h⟩
                    unfold callerInputs entry
                    simp_all only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.result.Result.map_err,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError,
        r1_pool_adapter.owned.stage2_owned.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestTerminalFormatErrorV1ProgramError.call_once,
        bind_ok, Result.ok.injEq, reduceCtorEq, ↓reduceIte]


/-- The caller filter: S c = true iff the oracle-free preflight does not reach
the verifier with an input image.  No H occurs. -/
def callerFilter (c : EntryContext) : Bool := decide (¬ ∃ input, EntryImage c input)

/-- One fixed image per admitted entry; the fallback is used only where
S c = true. -/
def callerImage (d : Input) (c : EntryContext) : Input :=
  if h : ∃ input, EntryImage c input then Classical.choose h else d

theorem callerImage_spec (d : Input) (c : EntryContext) (h : callerFilter c = false) :
    EntryImage c (callerImage d c) := by
  have hex : ∃ input, EntryImage c input := by
    have := of_decide_eq_false h
    exact not_not.mp this
  unfold callerImage
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- Any accepted observed run exhibits the preflight triple and its image. -/
theorem rustAccepts_entryImage (c : EntryContext) (H : Bytes → State) (input : Input)
    (h : RustAccepts c H input) : EntryImage c input := by
  obtain ⟨o,ho,himage⟩ := h
  obtain ⟨s,pub,proof,hci,hcap⟩ := entry_caller_inputs (captureFinish (dig H))
    c.program_id c.accounts c.data c.current_slot o ho
  obtain ⟨out,rfl,_⟩ := capture_success (dig H) s pub proof o hcap
  exact ⟨s,pub,proof,hci,himage⟩

/-- Rejected-before-oracle: on S the entry's verifier acceptance is empty for EVERY H. -/
theorem callerFilter_rejects (c : EntryContext) (hS : callerFilter c = true)
    (H : Bytes → State) : ¬ ∃ input, RustAccepts c H input := by
  rintro ⟨input,h⟩
  exact (of_decide_eq_true hS) ⟨input,rustAccepts_entryImage c H input h⟩

/-- On an entry with an image, acceptance of that image is exactly raw observed acceptance. -/
theorem rustAccepts_image_iff (c : EntryContext) (H : Bytes → State) (i : Input)
    (hi : EntryImage c i) :
    RustAccepts c H i ↔ ∃ o, observed (dig H) c = .ok (.Ok o) := by
  constructor
  · rintro ⟨o,ho,_⟩
    exact ⟨o,ho⟩
  · rintro ⟨o,ho⟩
    obtain ⟨s,pub,proof,hci,hcap⟩ := entry_caller_inputs (captureFinish (dig H))
      c.program_id c.accounts c.data c.current_slot o ho
    obtain ⟨out,rfl,_⟩ := capture_success (dig H) s pub proof o hcap
    obtain ⟨s',pub',proof',hci',himg⟩ := hi
    have e : (Result.ok (core.result.Result.Ok (s,pub,proof)) :
        Result (core.result.Result CallerInputs solana_program_error.ProgramError)) =
        Result.ok (core.result.Result.Ok (s',pub',proof')) := hci.symm.trans hci'
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨_,ho,himg⟩

/-- The Rust verdict bit used in a campaign: accepted with some input image. -/
def rustVerdict (H : Bytes → State) (c : EntryContext) : Bool :=
  decide (∃ input, RustAccepts c H input)

theorem rustVerdict_image (c : EntryContext) (H : Bytes → State) (i : Input)
    (hi : EntryImage c i) : rustVerdict H c = decide (RustAccepts c H i) := by
  unfold rustVerdict
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨input,h⟩
    exact (rustAccepts_image_iff c H i hi).mpr
      ((rustAccepts_image_iff c H input (rustAccepts_entryImage c H input h)).mp h)
  · intro h
    exact ⟨i,h⟩

theorem callerFilter_verdict_false (c : EntryContext) (hS : callerFilter c = true)
    (H : Bytes → State) : rustVerdict H c = false := by
  unfold rustVerdict
  exact decide_eq_false (callerFilter_rejects c hS H)

/-- Per-input forward direction under the lane's adopted rows (all six). -/
theorem forward_lib (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone) :
    ∀ c H input, RustAccepts c H input → ¬ Bad D X c H input → Transport.ModelAccepts D H input :=
  rust_refines_offCollision_oca_six D X
    (fun pub proof H => Messages.hsem_with_library_digest
      ContractNe ContractMap ContractClone ContractUnwrap D X pub proof H
      (fun sp _ lambda chi cl cc =>
        SemBFact_evaluate_with_selectors ContractMap sp lambda chi cl cc))
    ContractNe ContractMap ContractAny ContractUnwrap ContractReserve

/-- Under a runtime digest identification, the verdict bit is the raw deployed acceptance. -/
theorem rustVerdict_iff_deployed (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    (∃ input, RustAccepts c H input) ↔
      ∃ out, r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot =
        .ok (.Ok out) := by
  constructor
  · rintro ⟨input,o,ho,_⟩
    exact (observed_runtime_iff c H runtime).mp ⟨o,ho⟩
  · intro accepted
    obtain ⟨input,ha,_⟩ := deployed_acceptance_oca_lib D X ContractNe ContractMap ContractAny
      ContractUnwrap ContractReserve ContractClone c H runtime accepted
    exact ⟨input,ha⟩

/-- OPEN residual (named, not proved, not adopted): the reverse direction at an
admitted entry, off the forward bad event and a reverse bad event Bad', under the
six adopted rows and the PROPOSED allocation row. -/
def ConverseOffFilter (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (S : EntryContext → Bool) (image : EntryContext → Input)
    (Bad' : EntryContext → (Bytes → State) → Prop) : Prop :=
  AspisContracts.CoreArraySliceOps.sliceArrayNe →
  AspisContracts.CoreArraySliceOps.arrayMap →
  AspisContracts.CoreIteratorAny.chunksExactU8 →
  AspisContracts.CoreOptionResultCombinators.unwrapOrElse →
  AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact →
  AspisContracts.TrustedStd.rangeClone →
  AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015 →
  ∀ c H, S c = false → EntryImage c (image c) → ¬ Bad D X c H (image c) → ¬ Bad' c H →
    Transport.ModelAccepts D H (image c) → RustAccepts c H (image c)

/-- Verdict composition, CONDITIONAL on the named converse residual.  The
forward half is proved here from the adopted rows. -/
theorem rust_model_verdict_eq_off_of_converse
    (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (S : EntryContext → Bool) (image : EntryContext → Input)
    (Bad' : EntryContext → (Bytes → State) → Prop)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (alloc : AspisBlitzRustConvW4.ProposedVerifierTryReserveExactSuccess25015)
    (conv : ConverseOffFilter D X S image Bad')
    (c : EntryContext) (H : Bytes → State)
    (hS : S c = false) (himg : EntryImage c (image c))
    (hb : ¬ Bad D X c H (image c)) (hb' : ¬ Bad' c H) :
    rustVerdict H c = (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (image c))).2 := by
  rw [rustVerdict_image c H (image c) himg]
  have fwd := forward_lib D X ContractNe ContractMap ContractAny ContractUnwrap
    ContractReserve ContractClone c H (image c)
  have rev := conv ContractNe ContractMap ContractAny ContractUnwrap ContractReserve
    ContractClone alloc c H hS himg hb hb'
  cases hm : (eval H (AspisR33.HitMass.verifier D AspisR33.dV_aspisR33 (image c))).2
  · apply decide_eq_false
    intro hr
    have h := fwd hr hb
    unfold Transport.ModelAccepts at h
    rw [hm] at h
    exact Bool.false_ne_true h
  · exact decide_eq_true (rev hm)

#check @callerFilter_rejects
#print axioms callerFilter_rejects
#check @callerImage_spec
#print axioms callerImage_spec
#check @rustAccepts_image_iff
#print axioms rustAccepts_image_iff
#check @forward_lib
#print axioms forward_lib
#check @rustVerdict_iff_deployed
#print axioms rustVerdict_iff_deployed
#check @rust_model_verdict_eq_off_of_converse
#print axioms rust_model_verdict_eq_off_of_converse
end AspisBlitzRustConvW5
end
