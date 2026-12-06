import ProgrammedFiniteCandidates

/-! The oracle is an interpreter parameter, not a source of branching while
constructing the campaign program. This removes circularity when choosing the
finite candidate/address family before sampling the table. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2 ManySpend.FiniteTree
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem checked_oracle (world : World) (d : Draw Secrets Q A Seed) (H : Q → A)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    pcheckedCall RP world {d with oracle := H} i c r st ss =
      pcheckedCall RP world d i c r st ss := by cases world <;> rfl

theorem seek_oracle (mode : Nat → World) (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, seek RP E mode k {d with oracle := H} C c st ss i j o =
      seek RP E mode k d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek,ih]
  | call r deliver next ih => intros; simp only [seek,checked_oracle,ih]
  | prove x w next ih => intros; simp only [seek,ih]
  | submit code next ih => intros; simp only [seek,ih]
  | advance proposed next ih => intros; simp only [seek,ih]

/-- Even the set of impossible-answer-path candidates is table independent.
This is stronger than equality of the actually reached candidate. -/
theorem prefixProgram_oracle (k : Nat) (d : Draw Secrets Q A Seed) (H : Q → A)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    prefixProgram RP E k {d with oracle := H} C c = prefixProgram RP E k d C c := by
  unfold prefixProgram
  rw [seek_oracle]

end ManySpend.CampaignSplice
end
#print axioms ManySpend.CampaignSplice.checked_oracle
#print axioms ManySpend.CampaignSplice.seek_oracle
#print axioms ManySpend.CampaignSplice.prefixProgram_oracle
