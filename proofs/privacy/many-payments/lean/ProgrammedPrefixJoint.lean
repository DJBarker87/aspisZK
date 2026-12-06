import ProgrammedPrefixCoins

/-! Prefix independence includes selected simulator tape as well as real
coins. Simulator fields are not inspected anywhere in an all-real prefix. -/
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def replaceSimulators (d : Draw Secrets Q A Seed) (sc cc : Nat → Seed) : Draw Secrets Q A Seed :=
  {d with simSamplerCoins := sc, simCodeCoins := cc}

theorem replaceSimulators_own (d : Draw Secrets Q A Seed) (sc cc : Nat → Seed) (i : Nat) :
    (replaceSimulators d sc cc).ownCoins i = d.ownCoins i := rfl

theorem realCall_replaceSimulators (d : Draw Secrets Q A Seed) (sc cc : Nat → Seed)
    (i : Nat) (c : Ctx) (r : Request) (st : Store) (ss : SimStore) :
    pcheckedCall RP .real (replaceSimulators d sc cc) i c r st ss =
      pcheckedCall RP .real d i c r st ss := rfl

theorem seek_replaceSimulators (k : Nat) (d : Draw Secrets Q A Seed) (sc cc : Nat → Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o,
    seek RP E (fun _ => .real) k (replaceSimulators d sc cc) C c st ss i j o =
      seek RP E (fun _ => .real) k d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih => intros; simp only [seek,ih]
  | call r deliver next ih =>
    intros; simp only [seek,realCall_replaceSimulators,ih]
  | prove x w next ih => intros; simp only [seek,replaceSimulators_own,ih]
  | submit code next ih => intros; simp only [seek,ih]
  | advance proposed next ih => intros; simp only [seek,ih]

/-- All simulator coordinates may change and the selected real seeds may
change jointly. The prefix receipt is identical on the original oracle. -/
theorem prefix_receipt_joint [DecidableEq Q] (k : Nat) (d : Draw Secrets Q A Seed)
    (sc cc : Seed) (ssc scc : Nat → Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    (seek RP E (fun _ => .real) k (replaceSimulators (replaceSelected d k sc cc) ssc scc)
      C c RP.base.initial RP.base.simInitial 0 0 0).runFrom d.oracle OracleState.empty =
    (seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
      d.oracle OracleState.empty := by
  rw [seek_replaceSimulators,seek_replaceSelected]

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.realCall_replaceSimulators
#print axioms ManySpend.CampaignSplice.seek_replaceSimulators
#print axioms ManySpend.CampaignSplice.prefix_receipt_joint

#print axioms ManySpend.CampaignSplice.replaceSimulators_own
