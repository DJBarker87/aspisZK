import E2EPortHNightReplayAdversary
import E2EPortHNightCanonicalBudget
import E2ECostKBound

set_option autoImplicit false
noncomputable section

namespace AspisE2E.PortH.Night.Sha

open Aeneas Aeneas.Std AspisX2 AspisRefine AspisRefine.Payment AspisRefine.Stage2
open AspisRefine.Pool.Combined30
open AspisR1 OraclePortStoredExperimentC4 AspisE2E.NativeJoin
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW5 AspisE2E.CostK

private theorem singleton_at {A : Type} (x y : A) (j : Nat)
    (h : [x][j]? = some y) : j = 0 ∧ x = y := by
  cases j with
  | zero => exact ⟨rfl, Option.some.inj h⟩
  | succ j => cases j <;> cases h

/-- The projection recovers the same translated entry snapshot for direct
and Pool calls. Every returned record occupies local position zero. -/
theorem canonicalShaCampaign_frame_record {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i j : Nat) (state : S) (own : ShaHistory) (f : ShaFrame R)
    (atFrame : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? = some f)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (ret : core.result.Result InvocationReturnData solana_program_error.ProgramError)
    (atRecord : f.returnedRecords[j]? = some (.invoke_for_return_data () () ix infos ret)) :
    j = 0 ∧ ∃ owned clock,
      paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (owned, clock) ∧
      let r := eval H (stage2Reads ⟨ix.program_id, owned, ix.data.slice, clock⟩)
      f.verifierHistory H = r.1 ∧ observedReply ix.program_id r.2 = .ok (ret, ()) := by
  rcases f with ⟨call, answer, issued, calls⟩
  cases call with
  | direct ix' infos' =>
    rcases AspisE2E.PoolCostF.result_trichotomy answer with ⟨⟨ret', ⟨⟩⟩, rfl⟩ | ⟨err, rfl⟩ | rfl
    · change [VerifierRecord.invoke_for_return_data () () ix' infos' ret'][j]? = _ at atRecord
      obtain ⟨zero, eq⟩ := singleton_at _ _ _ atRecord
      cases eq
      obtain ⟨owned, clock, snapshot, reads, reply⟩ :=
        (canonicalShaCampaign_direct_returned dc lc select step H n i state own _ _
          _ issued calls atFrame (ret, ())).mp rfl
      exact ⟨zero, owned, clock, snapshot, reads, reply⟩
    · change ([] : List (VerifierRecord Unit))[j]? = _ at atRecord
      simp at atRecord
    · change ([] : List (VerifierRecord Unit))[j]? = _ at atRecord
      simp at atRecord
  | terminal c =>
    rcases AspisE2E.PoolCostF.result_trichotomy answer with ⟨a, rfl⟩ | ⟨err, rfl⟩ | rfl
    · obtain ⟨zero, _, _, _, ix', infos', _, ret', owned, clock, _, _, eq, _, snapshot, reads, reply⟩ :=
        (canonicalShaCampaign_pool_returned_at dc lc select step H n i j state own c a
          issued calls atFrame _).mp atRecord
      cases eq
      exact ⟨zero, owned, clock, snapshot, reads, reply⟩
    · change ([] : List (VerifierRecord Unit))[j]? = _ at atRecord
      simp at atRecord
    · change ([] : List (VerifierRecord Unit))[j]? = _ at atRecord
      simp at atRecord

private theorem frame_record_charge {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n i : Nat) (state : S) (own : ShaHistory) (f : ShaFrame R)
    (atFrame : (eval H (canonicalShaCampaign dc lc select step n state own)).2[i]? = some f) :
    f.returnedRecords.length ≤ f.verifierInvocations dc lc H := by
  cases records : f.returnedRecords with
  | nil => exact Nat.zero_le _
  | cons hd tl =>
    have hit := canonicalShaCampaign_charged_or_returned dc lc select step H n i state own f
      atFrame (Or.inr (by simp [records]))
    rw [hit]
    cases tl with
    | nil => exact Nat.le_refl 1
    | cons next rest =>
      cases next with
      | invoke_for_return_data _ _ ix infos ret =>
        have atSecond : f.returnedRecords[1]? = some (.invoke_for_return_data () () ix infos ret) := by
          rw [records]
          rfl
        have impossible := (canonicalShaCampaign_frame_record dc lc select step H n i 1 state
          own f atFrame ix infos ret atSecond).1
        omega

/-- The fixed submission horizon can use a cap on reached invocations.
A reached invocation lost from the returned projection still costs reads. -/
theorem canonicalShaCampaign_record_count {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) :
    let fs := (eval H (canonicalShaCampaign dc lc select step n state own)).2
    (fs.flatMap ShaFrame.returnedRecords).length ≤ (fs.map (ShaFrame.verifierInvocations dc lc H)).sum := by
  intro fs
  have pointwise : ∀ f ∈ fs, f.returnedRecords.length ≤ f.verifierInvocations dc lc H := by
    intro f mem
    obtain ⟨i, atFrame⟩ := List.mem_iff_getElem?.mp mem
    exact frame_record_charge dc lc select step H n i state own f atFrame
  clear_value fs
  induction fs with
  | nil => simp
  | cons f rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (pointwise f (List.mem_cons_self ..))
      (ih (fun g mem => pointwise g (List.mem_cons_of_mem f mem)))

/-- Deterministic context extraction. The default is unreachable at every
returned-record index of the canonical campaign. -/
def recordContext (dc : DataCells) (lc : LamportCells) (padding : EntryContext) :
    VerifierRecord Unit → EntryContext
  | .invoke_for_return_data _ _ ix infos _ =>
    match (paymentOwnedEntry (paymentCpiEntry dc lc infos)).match with
    | .ok (owned, clock) => ⟨ix.program_id, owned, ix.data.slice, clock⟩
    | _ => padding

def canonicalReductionProgram {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (n : Nat) (state : S) (own : ShaHistory) (padding : EntryContext) :
    Program Bytes State (List EntryContext) :=
  bind (canonicalShaCampaign dc lc select step n state own) fun frames =>
    .done ((frames.flatMap ShaFrame.returnedRecords).map (recordContext dc lc padding))

private theorem canonicalReductionProgram_eval {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (H : Oracle) (n : Nat) (state : S) (own : ShaHistory) (padding : EntryContext) :
    let run := eval H (canonicalShaCampaign dc lc select step n state own)
    eval H (canonicalReductionProgram dc lc select step n state own padding) =
      (run.1, (run.2.flatMap ShaFrame.returnedRecords).map (recordContext dc lc padding)) := by
  simp only [canonicalReductionProgram, eval_bind, eval, List.append_nil]

/-- There is a single adversary for all worlds. Its own reads are exactly
the interpreted driver's issued queries when it has a first round (and
zero for a zero horizon). The original model still produces the extraction
records at the corresponding occurrence ranks. -/
theorem canonicalReduction_campaign {R S : Type} (dc : DataCells) (lc : LamportCells)
    (select : S → ShaHistory → Program Bytes State (ShaCall R))
    (step : S → (c : ShaCall R) → c.Answer → S)
    (n : Nat) (state : S) (own : ShaHistory) (padding : EntryContext)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (Q kP kV : Nat)
    (caps : ∀ H,
      let fs := (eval H (canonicalShaCampaign dc lc select step n state own)).2
      (fs.map (fun f => f.own.length)).sum ≤ Q ∧
      (fs.map (fun f => f.call.isPool.toNat)).sum ≤ kP ∧
      (fs.map (ShaFrame.verifierInvocations dc lc H)).sum ≤ kV) :
    ∃ adv : Adversary Bytes State EntryContext,
      (∀ H (V : EntryContext → Program Bytes State Bool),
        ownReads V id adv H kV [] [] ≤ Q + 2 * kP + 1585 * kV) ∧
      ∀ (H : Oracle) (j : Nat) (ix : solana_instruction.Instruction)
        (infos : Slice solana_account_info.AccountInfo)
        (ret : core.result.Result InvocationReturnData solana_program_error.ProgramError),
        let fs := (eval H (canonicalShaCampaign dc lc select step n state own)).2
        (fs.flatMap ShaFrame.returnedRecords)[j]? =
          some (.invoke_for_return_data () () ix infos ret) →
        ∃ r : Submission Bytes State EntryContext Bool, (campaignRunsV D d adv kV H)[j]? = some r ∧
          r.context.program_id = ix.program_id ∧ r.context.data = ix.data.slice ∧
          paymentOwnedEntry (paymentCpiEntry dc lc infos) = .ok (r.context.accounts, r.context.current_slot) ∧
          r.reply = (match ret with | .Ok _ => true | .Err _ => false) ∧
          observedReply ix.program_id (eval H (stage2Reads r.context)).2 = .ok (ret, ()) := by
  let p := canonicalReductionProgram dc lc select step n state own padding
  refine ⟨replayAdversary p padding, ?_, ?_⟩
  · intro H V
    have charges := canonicalShaCampaign_uniform_cost dc lc (fun (_ : Unit) => select)
      (fun _ => step) n state own (fun _ _ => True) Q kP kV
      (fun H _ _ => caps H) H () trivial
    exact (replayAdversary_ownReads p padding H V id kV).trans
      (by simpa only [p, canonicalReductionProgram_eval] using charges)
  · intro H j ix infos ret fs found
    have within : j < kV := by
      have jlt : j < (fs.flatMap ShaFrame.returnedRecords).length := by
        by_contra no
        rw [List.getElem?_eq_none (Nat.le_of_not_gt no)] at found
        cases found
      exact lt_of_lt_of_le jlt
        ((canonicalShaCampaign_record_count dc lc select step H n state own).trans (caps H).2.2)
    obtain ⟨i, localIndex, frame, atFrame, atLocal, _⟩ :=
      (canonicalShaCampaign_returned_at dc lc select step H n j state own _).mp found
    obtain ⟨_, owned, clock, snap, _, abi⟩ :=
      canonicalShaCampaign_frame_record dc lc select step H n i localIndex state own frame atFrame ix infos ret atLocal
    let ctx : EntryContext := ⟨ix.program_id, owned, ix.data.slice, clock⟩
    have inReplay : (eval H p).2[j]? = some ctx := by
      dsimp only [p]
      rw [canonicalReductionProgram_eval, List.getElem?_map]
      change ((fs.flatMap ShaFrame.returnedRecords)[j]?).map (recordContext dc lc padding) = _
      rw [found]
      simp only [Option.map_some, recordContext, snap, Result.match.ok, ctx]
    obtain ⟨r, atRound, context, feedback⟩ :=
      replayAdversary_shadow_at p padding H _ (rustVerdict H) kV j ctx within inReplay
    refine ⟨r, atRound, ?_, ?_, ?_, ?_, ?_⟩
    · rw [context]
    · rw [context]
    · rw [context]
      exact snap
    · rw [feedback]
      have abi' := abi
      rw [(stage2Reads_spec H ctx).1] at abi'
      rcases observedReply_campaign_verdict D d ContractAny H ctx ret abi' with
        ⟨rejected, eq⟩ | ⟨_, _, accepted, _, eq, _⟩
      · rw [eq]
        exact rejected
      · rw [eq]
        exact accepted
    · rw [context]
      exact abi

#print axioms canonicalShaCampaign_frame_record
#print axioms canonicalShaCampaign_record_count
#print axioms canonicalReduction_campaign

end AspisE2E.PortH.Night.Sha
