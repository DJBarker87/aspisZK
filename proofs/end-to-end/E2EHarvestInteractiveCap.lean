import E2EHarvestInteractive
import E2EHarvestLimit
import E2EHarvestStrictBudget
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
variable {S : Type} (next : Next S) (pad : EntryContext)

/-- Enforce a global ask budget even on alternative verifier feedback.
On an excess query, stop before issuing it and use padding. -/
def limited : Next (S × Nat) := fun s =>
  bind (OracleProgramRecording.record (limit s.2 (next s.1))) fun r =>
    .done (match r.2 with
      | some a => (a.1, fun b => (a.2 b, s.2 - r.1.length))
      | none => (pad, fun _ => (s.1, 0)))

private theorem debit (H : Bytes → State) (s : S × Nat) (b : Bool) :
    let a := eval H (limited next pad s)
    a.1.length + (a.2.2 b).2 ≤ s.2 := by
  have cap := bounded H s.2 (next s.1)
  simp only [limited, eval_bind, OracleProgramRecording.eval_record, eval, List.append_nil]
  split <;> simp only <;> omega

theorem limited_cost (H : Bytes → State) (V : Model) (reply : EntryContext → Bool)
    (n : Nat) (s : S × Nat) (full : ShaHistory) :
    (play (limited next pad) H reply V n s full).2 ≤ s.2 := by
  induction n generalizing s full with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [play]
    exact (Nat.add_le_add_left (ih _ _) _).trans (debit next pad H s _)

theorem limited_play (H : Bytes → State) (V : Model) (reply : EntryContext → Bool)
    (n : Nat) (s : S) (full : ShaHistory) (w : Nat)
    (cap : (play next H reply V n s full).2 ≤ w) :
    play (limited next pad) H reply V n (s,w) full = play next H reply V n s full := by
  induction n generalizing s full w with
  | zero => rfl
  | succ n ih =>
    let a := eval H (next s)
    let b := reply a.2.1
    let log := full ++ a.1 ++ (eval H (V a.2.1)).1
    change a.1.length + (play next H reply V n (a.2.2 b) log).2 ≤ w at cap
    have ok : (eval H (next s)).1.length ≤ w := (Nat.le_add_right _ _).trans cap
    have later := ih (a.2.2 b) log (w - a.1.length) (by omega)
    have same : eval H (limited next pad (s,w)) =
        (a.1, a.2.1, fun bit => (a.2.2 bit, w - a.1.length)) := by
      simp only [limited, eval_bind, OracleProgramRecording.eval_record, exact_view,
        ite_eq_left ok, List.take_of_length_le ok, eval, List.append_nil, a]
    simp only [play, same]
    dsimp only [a,b,log] at later
    rw [later]

theorem limited_reads (H : Bytes → State) (V : Model) (n : Nat) (s : S) (w : Nat) :
    ownReads V id (adversary (limited next pad) (s,w)) H n [] [] ≤ w := by
  rw [cost_exact _ H V (s,w) n (s,w) [] [] [] rfl]
  exact limited_cost _ _ _ _ _ _ _ _

theorem limited_campaign (D : LiteralByteProtocol.Decoder) (d : Input)
    (n : Nat) (s : S) (w : Nat) (H : Bytes → State)
    (cap : (play next H (rustVerdict H) (paddedModelF AspisBlitzRustConvW15.callerFilter2 D d)
      n s []).2 ≤ w) :
    campaignRunsV D d (adversary (limited next pad) (s,w)) n H =
      campaignRunsV D d (adversary next s) n H := by
  unfold campaignRunsV
  rw [play_exact _ H _ _ (s,w) n (s,w) [] [] [] rfl,
      play_exact _ H _ _ s n s [] [] [] rfl, limited_play _ _ _ _ _ _ _ _ _ cap]

#print axioms limited_reads
#print axioms limited_campaign
end AspisE2E.Interactive
