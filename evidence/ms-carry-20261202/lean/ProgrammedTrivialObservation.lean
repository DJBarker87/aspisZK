import ProgrammedTrivialCut
import ProgrammedMaskedObserver

/-! A cut that is not reached-and-allowed has IDENTICAL adjacent hybrid
executions: finished prefixes and publicly denied requests (the seek can
select only the ordinal k). This is pointwise, with no bad event. -/
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def Leaves {R : Type} (P : R → Prop) : PTrace Public Request Publication Q A Ctx R → Prop
  | .done r => P r
  | .read _ _ next => ∀ a, Leaves P (next a)
  | .mark _ next => Leaves P next
  | .program _ _ next => Leaves P next

theorem leaves_bind {R S : Type} (P : S → Prop) (T : PTrace Public Request Publication Q A Ctx R)
    (f : R → PTrace Public Request Publication Q A Ctx S) (h : ∀ r, Leaves P (f r)) :
    Leaves P (T.bind f) := by
  induction T with
  | done r => exact h r
  | read o q next ih => intro a; exact ih a
  | mark e next ih => exact ih
  | program i p next ih => exact ih

theorem leaves_run [DecidableEq Q] {R : Type} (P : R → Prop) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) (h : Leaves P T) :
    ∀ s, P (T.runFrom H s).result := by
  induction T with
  | done r => intro s; exact h
  | read o q next ih => intro s; exact ih _ (h _) _
  | mark e next ih => intro s; exact ih h s
  | program i p next ih => intro s; exact ih h _

/-- A selected cut of the seek always carries the ordinal k. -/
def OrdinalK (k : Nat) (cut : CutT (Public := Public) (Witness := Witness) (Request := Request)
    (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore)) : Prop :=
  match cut with
  | .finished _ => True
  | .selected _ _ _ _ _ _ i _ _ => i = k

theorem seek_leaves (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, Leaves (OrdinalK k) (seek RP E mode k d C c st ss i j o) := by
  induction C with
  | stop b => intros; trivial
  | ask q next ih => intro c st ss i j o a; exact ih a _ _ _ _ _ _
  | call r deliver next ih =>
    intro c st ss i j o
    simp only [seek]
    split
    · rename_i h; exact h
    · exact leaves_bind _ _ _ (fun z => ih _ _ _ _ _ _ _)
  | prove x w next ih =>
    intro c st ss i j o
    exact leaves_bind _ _ _ (fun z => ih _ _ _ _ _ _ _)
  | submit code next ih =>
    intro c st ss i j o
    exact leaves_bind _ _ _ (fun z => leaves_bind _ _ _ (fun v => ih _ _ _ _ _ _ _))
  | advance proposed next ih =>
    intro c st ss i j o
    exact ih _ _ _ _ _ _

variable [DecidableEq Q]

/-- Not reached-and-allowed: the two adjacent hybrids are the same execution. -/
theorem trivial_cut_execution (k : Nat) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (notRA : ∀ c' r deliver next st ss i j o,
      ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
        d.oracle OracleState.empty).result = .selected c' r deliver next st ss i j o →
        @decide (RP.base.allowed c' r) (RP.base.allowedDecidable c' r) = false) :
    pscheduledExecution RP E (cutoff (k+1)) c C d = pscheduledExecution RP E (cutoff k) c C d := by
  have hsplit := adjacent_splice RP E k d C c
  dsimp only at hsplit
  rw [hsplit.1, hsplit.2]
  have same : seek RP E (cutoff k) k d C c RP.base.initial RP.base.simInitial 0 0 0 =
      seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0 :=
    seek_congr RP E (cutoff k) (fun _ => .real) k d
      (fun i hi => by simp only [cutoff, if_pos hi]) C c _ _ 0 0 0 (Nat.zero_le k)
  have ord := leaves_run (OrdinalK k) d.oracle _
    (seek_leaves RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty
  rw [same]
  cases hres : ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty).result with
  | finished z => rw [resume_finished]
  | selected c' r deliver next st ss i j o =>
    rw [hres] at ord
    have hi : i = k := ord
    subst hi
    rw [resume_denied RP E d i c' r deliver next st ss j o (notRA c' r deliver next st ss i j o hres)]

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.seek_leaves
#print axioms ManySpend.CampaignSplice.trivial_cut_execution
