import FiniteProgramCarrier
import ProgrammedOracleParameter

noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CampaignCarrier
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.FiniteLaw
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample R : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem scheduled_oracle (mode : Nat → World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, pscheduled RP E mode {d with oracle := H} C c st ss i j o =
      pscheduled RP E mode d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [pscheduled,ih]
  | call r deliver next ih => intros; simp only [pscheduled,CampaignSplice.checked_oracle,ih]
  | prove x w next ih => intros; simp only [pscheduled,ih]
  | submit code next ih => intros; simp only [pscheduled,ih]
  | advance proposed next ih => intros; simp only [pscheduled,ih]

/-- Rest may also encode the hybrid cutoff, so the same construction covers
all finitely many intermediate schedules at once. -/
def program (mode : R → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) (r : R) :=
  fold (pscheduled RP E (mode r) (draw r) C c RP.base.initial RP.base.simInitial 0 0 0) OracleState.empty

def oracleCarrier (L : Law R) (U : R → Finset Q)
    (mode : R → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) : Finset Q :=
  programCarrier L U (program RP E mode draw C c)

/-- Complete actual campaign receipt, including both final stores, every
read/patch/event and final programmed oracle state, is preserved by restriction
to the constructed carrier. No endpoint budget or no-bad premise is used. -/
theorem receipt_restrict (L : Law R) (U : R → Finset Q)
    (mode : R → Nat → World) (draw : R → Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (r : R) (hr : r ∈ support L) (fixed H : Q → A) :
    let D := oracleCarrier RP E L U mode draw C c
    let restricted := extendTable D fixed (fun q => H q.val)
    (pscheduled RP E (mode r) {draw r with oracle := restricted} C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom restricted OracleState.empty =
    (pscheduled RP E (mode r) {draw r with oracle := H} C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom H OracleState.empty := by
  dsimp only
  conv_lhs => rw [scheduled_oracle]
  conv_rhs => rw [scheduled_oracle]
  have core := programCarrier_exact L U (program RP E mode draw C c) r hr fixed H
  simpa only [program,fold_run,oracleCarrier] using core

end ManySpend.CampaignCarrier
end
#print axioms ManySpend.CampaignCarrier.scheduled_oracle
#print axioms ManySpend.CampaignCarrier.receipt_restrict
