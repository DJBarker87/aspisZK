import ProgrammedCampaignSplice

/-! Syntax-level isolation of the selected real coins. This does not assert
independence of any probabilistic law or condition on a reached statement. -/
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def replaceSelected (d : Draw Secrets Q A Seed) (k : Nat) (sc cc : Seed) : Draw Secrets Q A Seed :=
  { d with samplerCoins := fun i => if i = k then sc else d.samplerCoins i
           codeCoins := fun i => if i = k then cc else d.codeCoins i }

theorem replaceSelected_own (d : Draw Secrets Q A Seed) (k o : Nat) (sc cc : Seed) :
    (replaceSelected d k sc cc).ownCoins o = d.ownCoins o := rfl

theorem realCall_replace_ne (d : Draw Secrets Q A Seed) (k i : Nat) (sc cc : Seed)
    (hi : i ≠ k) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    pcheckedCall RP .real (replaceSelected d k sc cc) i c r st ss =
      pcheckedCall RP .real d i c r st ss := by
  simp only [pcheckedCall, checkedCall, replaceSelected, if_neg hi]

/-- The all-real seek stops before it could inspect either selected seed.
All earlier seeds, own-prover seeds and every external program are fixed. -/
theorem seek_replaceSelected (k : Nat) (d : Draw Secrets Q A Seed) (sc cc : Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o,
    seek RP E (fun _ => .real) k (replaceSelected d k sc cc) C c st ss i j o =
      seek RP E (fun _ => .real) k d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek, ih]
  | call r deliver next ih =>
    intro c st ss i j o
    by_cases hi : i = k
    · simp only [seek, if_pos hi]
    · simp only [seek, if_neg hi, realCall_replace_ne RP d k i sc cc hi, ih]
  | prove x w next ih =>
    intros; simp only [seek, replaceSelected_own, ih]
  | submit code next ih => intros; simp only [seek, ih]
  | advance proposed next ih => intros; simp only [seek, ih]

/-- Therefore the entire reached-prefix receipt, including its statement,
stores and read journal, is unchanged when selected real coins change. -/
theorem prefix_receipt_replaceSelected [DecidableEq Q] (k : Nat) (d : Draw Secrets Q A Seed)
    (sc cc : Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    (seek RP E (fun _ => .real) k (replaceSelected d k sc cc) C c
      RP.base.initial RP.base.simInitial 0 0 0).runFrom
        (replaceSelected d k sc cc).oracle OracleState.empty =
    (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty := by
  rw [seek_replaceSelected]
  rfl

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.realCall_replace_ne
#print axioms ManySpend.CampaignSplice.seek_replaceSelected
#print axioms ManySpend.CampaignSplice.prefix_receipt_replaceSelected
