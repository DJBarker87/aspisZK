import AspisStage2ObservationLaw
import AspisJoinModelBridge

/-! Stage-2 acceptance indexed by its observed native verifier inputs and
an explicit byte-preserving model-input relation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Stage2
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
open Join
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw
open AspisR1 OraclePortCompactDraft OraclePortStoredExperimentC4

/-- Only entry data; no proof or acceptance facts are fields. -/
structure EntryContext where
  program_id : solana_pubkey.Pubkey
  accounts : Slice r1_pool_adapter.owned.OwnedAccount
  data : Slice U8
  current_slot : core.result.Result U64 solana_program_error.ProgramError

abbrev Observation := Statement × Public × Slice U8 × ResultBytes

/-- Observe the values the entry passes to the verifier, preserving all errors. -/
def captureFinish (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8) :
    Result (core.result.Result Observation solana_program_error.ProgramError) := do
  let r ← finish inst s pub proof
  match r with
  | .Ok out => .ok (.Ok (s,pub,proof,out))
  | .Err e => .ok (.Err e)

def observed (inst : aspis_core.digest.Digest32 Unit) (c : EntryContext) :=
  entry (captureFinish inst) c.program_id c.accounts c.data c.current_slot

/-- The carrier relation records bytes/public input and erased proof messages
away from the model's internally computed row 33. It asserts no verdict. -/
def InputImage (pub : Public) (proof : Slice U8) (input : Input) : Prop :=
  ∃ mpub parsed,
    Semantic.absPublic pub = .ok (some mpub) ∧
    AspisOneTx.parseSummed (codecModelBytes proof) = some parsed ∧
    input.stored = codecModelBytes proof ∧ input.statement = mpub ∧
    ∀ j, j ≠ 33 → LiteralTranscript.erase (input.proof j) =
      LiteralTranscript.erase (Messages.baseMsgs (codecModelBytes proof) parsed j)

/-- Oracle interpretation of the emitted entry's acceptance, indexed by the
model image of its actual verifier inputs. PublicPre is not a conjunct. -/
def RustAccepts (c : EntryContext) (H : Bytes → State) (input : Input) : Prop :=
  ∃ o, observed (dig H) c = .ok (.Ok o) ∧ InputImage o.2.1 o.2.2.1 input

theorem capture_success (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8) (o : Observation)
    (h : captureFinish inst s pub proof = .ok (.Ok o)) :
    ∃ out, o = (s,pub,proof,out) ∧ finish inst s pub proof = .ok (.Ok out) := by
  unfold captureFinish at h
  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
  obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err e => simp at h
  | Ok out =>
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
    exact ⟨out,h.symm,hr⟩

theorem finish_success (inst : aspis_core.digest.Digest32 Unit)
    (s : Statement) (pub : Public) (proof : Slice U8) (out : ResultBytes)
    (h : finish inst s pub proof = .ok (.Ok out)) :
    verifier.candidate.one_tx.verify_hooked inst pub proof () .NONE = .ok (.Ok ()) := by
  unfold finish at h
  rw [AspisRefine.Parser.bind_eq_ok_iff] at h
  obtain ⟨r,hr,h⟩ := h
  cases r with
  | Err e =>
    simp only [core.result.Result.map_err,
      P.Insts.CoreOpsFunctionFnOnceTupleErrorProgramError.call_once,
      bind_tc_eq, Aeneas.Std.bind_assoc] at h
    rw [AspisRefine.Parser.bind_eq_ok_iff] at h
    obtain ⟨mapped,_,h⟩ := h
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok u => cases u; exact hr

/-- Statement validation is extracted from entry acceptance, not assumed. -/
theorem rust_accepts_cut (c : EntryContext) (H : Bytes → State) (input : Input)
    (h : RustAccepts c H input) :
    ∃ pub proof, PublicPre pub ∧
      verifier.candidate.one_tx.verify_hooked (dig H) pub proof () .NONE = .ok (.Ok ()) ∧
      InputImage pub proof input := by
  obtain ⟨o,ho,himage⟩ := h
  obtain ⟨s,pub,proof,hvalid,hpub,hnext⟩ := entry_success (captureFinish (dig H))
    c.program_id c.accounts c.data c.current_slot o ho
  obtain ⟨out,rfl,hfinish⟩ := capture_success (dig H) s pub proof o hnext
  exact ⟨pub,proof,⟨s,hvalid,hpub⟩,finish_success (dig H) s pub proof out hfinish,himage⟩


/-- Observing the verifier inputs neither adds nor removes any accepted entry. -/
theorem observed_acceptance_iff (inst : aspis_core.digest.Digest32 Unit) (c : EntryContext) :
    (∃ o, observed inst c = .ok (.Ok o)) ↔
    ∃ out, entry (finish inst) c.program_id c.accounts c.data c.current_slot = .ok (.Ok out) := by
  constructor
  · rintro ⟨o,ho⟩
    apply entry_success_mono (captureFinish inst) (finish inst) _
      c.program_id c.accounts c.data c.current_slot o ho
    intro s pub proof o h
    obtain ⟨out,_,hf⟩ := capture_success inst s pub proof o h
    exact ⟨out,hf⟩
  · rintro ⟨out,ho⟩
    apply entry_success_mono (finish inst) (captureFinish inst) _
      c.program_id c.accounts c.data c.current_slot out ho
    intro s pub proof out hf
    exact ⟨(s,pub,proof,out), by simp only [captureFinish,hf,bind_ok]⟩

/-- Specialization to the literal deployed digest, with no oracle hypothesis. -/
theorem observed_emitted_iff (c : EntryContext) :
    (∃ o, observed SolanaDigest.Insts.Aspis_coreDigestDigest32 c = .ok (.Ok o)) ↔
    ∃ out, r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot = .ok (.Ok out) := by
  rw [observed_acceptance_iff, entry_emitted]

/-- The named SHA-256 value contract is only needed to specialize the oracle
interpretation to the actual runtime; it is not asserted for every total H. -/
theorem observed_runtime_iff (c : EntryContext) (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H) :
    (∃ o, observed (dig H) c = .ok (.Ok o)) ↔
    ∃ out, r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot = .ok (.Ok out) := by
  rw [← solana_instance_eq H runtime, observed_emitted_iff]

#print axioms observed_acceptance_iff
#print axioms observed_emitted_iff
#print axioms observed_runtime_iff
#print axioms capture_success
#print axioms finish_success
#print axioms rust_accepts_cut
end AspisRefine.Stage2
end
