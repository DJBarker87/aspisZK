import E2EHarvestRender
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



variable {S R : Type} (flow : Flow S) (pad : EntryContext) (n : Nat) (s : S)
    (D : LiteralByteProtocol.Decoder) (d : Input) (k w : Nat)

def live :=
  adversary (limited (strategy flow pad) pad) ((n,s),w)

theorem live_budget (H : Bytes → State) (V : Model) :
    ownReads V id (live flow pad n s w) H k [] [] ≤ w :=
  limited_reads _ _ H V _ _ _

/-- The physical result supplies the retained prefixes, including their
order and duplicate queries. Only the chosen path must be aligned. -/
theorem live_exact (H : Bytes → State) (xs : List Tick)
    (aligned : xs = timeline flow H (rustVerdict H) n s)
    (cap : ticksCost xs ≤ w) :
    let model := paddedModelF AspisBlitzRustConvW15.callerFilter2 D d
    campaignRunsV D d (live flow pad n s w) k H =
      (render pad H (rustVerdict H) model k xs []).1 := by
  intro model
  subst xs
  have cost := (render_spec pad H (rustVerdict H) model k
    (timeline flow H (rustVerdict H) n s) []).1.trans cap
  rw [← play_timeline] at cost ⊢
  rw [live, limited_campaign _ _ D d _ _ _ H cost]
  exact play_exact _ H model _ (n,s) k (n,s) [] [] [] rfl

theorem live_entries (H : Bytes → State) (xs : List Tick)
    (aligned : xs = timeline flow H (rustVerdict H) n s)
    (cap : ticksCost xs ≤ w) (count : (entries xs).length ≤ k) :
    (entries xs).IsPrefix ((campaignRunsV D d (live flow pad n s w) k H).map Submission.context) := by
  rw [live_exact flow pad n s D d k w H xs aligned cap]
  exact (render_spec pad H _ _ k xs []).2 count

def receipt (driver : Program Bytes State R) (ticks : R → List Tick) :
    Program Bytes State (R × Tape) :=
  bind driver fun r =>
    bind (materialize pad (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d) k (ticks r) [])
      fun tape => .done (r,tape)

theorem receipt_exact (contract : AspisContracts.CoreIteratorAny.chunksExactU8)
    (driver : Program Bytes State R) (ticks : R → List Tick) (H : Bytes → State)
    (aligned : ticks (eval H driver).2 = timeline flow H (rustVerdict H) n s)
    (cap : ticksCost (ticks (eval H driver).2) ≤ w) :
    let actual := eval H (receipt pad D d k driver ticks)
    actual.2 = ((eval H driver).2, campaignRunsV D d (live flow pad n s w) k H) ∧
      ∃ post, actual.1 = (eval H driver).1 ++ post ∧ post.length ≤ 2696*k := by
  obtain ⟨same, bound⟩ := materialize_exact pad D d contract H k (ticks (eval H driver).2) []
  simp only [receipt, eval_bind, eval, List.append_nil]
  rw [same, live_exact flow pad n s D d k w H _ aligned cap]
  exact ⟨rfl, _, rfl, bound⟩

#print axioms live_budget
#print axioms live_entries
#print axioms receipt_exact
end AspisE2E.Interactive
