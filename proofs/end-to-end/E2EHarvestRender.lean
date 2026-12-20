import E2EHarvestFlow
set_option autoImplicit false
noncomputable section
namespace AspisE2E.Interactive
open AspisR1 OraclePortStoredExperimentC4 AspisRefine.Stage2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisBlitzRustCampW2 AspisBlitzRustConvW2 AspisBlitzRustConvW5 AspisBlitzRustFinal
open AspisE2E.CostK AspisE2E.PortH.Night.Sha
open AspisE2E.DriverReplay (Tape Model)


open AspisE2E.HarvestLimit AspisE2E.CampaignConservation


variable (pad : EntryContext)
def ticksCost (xs : List Tick) := (xs.map fun x => x.1.length).sum
def entries (xs : List Tick) := xs.filterMap Prod.snd

theorem packet_cost (xs : List Tick) :
    (packet pad xs).1.length + ticksCost (packet pad xs).2.2 = ticksCost xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨q, _ | c⟩
    · simp only [packet, ticksCost, List.length_append, List.map_cons, List.sum_cons,
        Nat.add_assoc] at *
      rw [ih]
    · rfl

theorem packet_entries (xs : List Tick) :
    entries xs = [] ∨ entries xs = (packet pad xs).2.1 :: entries (packet pad xs).2.2 := by
  induction xs with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rcases x with ⟨q, _ | c⟩
    · exact ih
    · exact .inr rfl

theorem render_spec (H : Bytes → State) (reply : EntryContext → Bool) (model : Model)
    (k : Nat) (xs : List Tick) (full : ShaHistory) :
    let tape := render pad H reply model k xs full
    tape.2 ≤ ticksCost xs ∧
      ((entries xs).length ≤ k → (entries xs).IsPrefix (tape.1.map Submission.context)) := by
  induction k generalizing xs full with
  | zero =>
    refine ⟨Nat.zero_le _, fun h => ?_⟩
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)]
    exact List.nil_prefix
  | succ k ih =>
    let a := packet pad xs
    let log := full ++ a.1 ++ (eval H (model a.2.1)).1
    obtain ⟨cost,pre⟩ := ih a.2.2 log
    rw [render]
    refine ⟨(Nat.add_le_add_left cost _).trans_eq (packet_cost pad xs), ?_⟩
    intro count
    rcases packet_entries pad xs with empty | more
    · rw [empty]; exact List.nil_prefix
    rw [more] at count ⊢
    obtain ⟨ys,eq⟩ := pre (Nat.le_of_succ_le_succ count)
    exact ⟨ys, congrArg (List.cons a.2.1) eq⟩

/-- Issue only Stage2 and model queries here. The retained per-round
prefix is read from the driver rather than queried for a second time. -/
def materialize (model : Model) : Nat → List Tick → ShaHistory → Program Bytes State Tape
  | 0, _, _ => .done []
  | k+1, xs, full =>
    let a := packet pad xs
    bind (stage2Reads a.2.1) fun observed =>
      bind (OracleProgramRecording.record (model a.2.1)) fun v =>
        let log := full ++ a.1 ++ v.1
        bind (materialize model k a.2.2 log) fun tail =>
          .done (⟨a.2.1,stage2Bit observed,log⟩ :: tail)

theorem materialize_exact (D : LiteralByteProtocol.Decoder) (d : Input)
    (contract : AspisContracts.CoreIteratorAny.chunksExactU8) (H : Bytes → State)
    (k : Nat) (xs : List Tick) (full : ShaHistory) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    let result := eval H (materialize pad model k xs full)
    result.2 = (render pad H (rustVerdict H) model k xs full).1 ∧
      result.1.length ≤ 2696*k := by
  intro model
  induction k generalizing xs full with
  | zero => exact ⟨rfl, Nat.le_refl _⟩
  | succ k ih =>
    let a := packet pad xs
    let log := full ++ a.1 ++ (eval H (model a.2.1)).1
    obtain ⟨same,cost⟩ := ih a.2.2 log
    have st := (stage2Reads_spec H a.2.1).2
    have md : (eval H (model a.2.1)).1.length ≤ 1111 :=
      paddedModelF_reads AspisBlitzRustConvW15.callerFilter2 D d H a.2.1
    simp only [materialize, render, eval_bind, OracleProgramRecording.eval_record, eval,
      List.append_nil, List.length_append, stage2Reads_bit D d contract]
    constructor
    · exact congrArg (List.cons _) same
    · change (eval H (stage2Reads a.2.1)).1.length + ((eval H (model a.2.1)).1.length +
        (eval H (materialize pad model k a.2.2 log)).1.length) ≤ 2696*(k+1)
      omega

#print axioms render_spec
#print axioms materialize_exact
end AspisE2E.Interactive
