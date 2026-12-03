import ProgrammedCampaignSplice

/-! Finished and publicly denied cuts need no one-payment theorem or valid
default candidate. Their two adjacent continuations are exactly identical. -/
set_option autoImplicit false
namespace ManySpend.CampaignSplice
open HonestCall HonestCall.Rev2
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

theorem scheduled_tail_congr (m1 m2 : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, (∀ a, i ≤ a → m1 a = m2 a) →
      pscheduled RP E m1 d C c st ss i j o = pscheduled RP E m2 d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o same
    simp only [pscheduled]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ same
  | call r deliver next ih =>
    intro c st ss i j o same
    simp only [pscheduled,same i (le_refl _)]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ _ _ (by intro a ha; exact same a (by omega))
  | prove x w next ih =>
    intro c st ss i j o same
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ _ _ same
  | submit code next ih =>
    intro c st ss i j o same
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    funext v
    congr 1
    exact ih _ _ _ _ _ _ _ same
  | advance proposed next ih =>
    intro c st ss i j o same
    simp only [pscheduled]
    congr 1
    exact ih _ _ _ _ _ _ same

/-- The check is public and precedes both the native and simulator programs. -/
theorem checked_denied (world : World) (d : Draw Secrets Q A Seed) (k : Nat)
    (c : Ctx) (r : Request) (st : Store) (ss : SimStore)
    (denied : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = false) :
    pcheckedCall RP world d k c r st ss =
      .mark (.request k r (RP.base.publicOf d.family c r))
        (.mark (.checked k (RP.base.publicOf d.family c r) false) (.done (none,st,ss))) := by
  cases world <;> simp only [pcheckedCall,checkedCall,denied,Bool.false_eq_true,if_false,embed]

theorem resume_finished (d : Draw Secrets Q A Seed) (k : Nat) (z : Bool × Store × SimStore) :
    resume RP E (cutoff (k+1)) d (.finished z) = resume RP E (cutoff k) d (.finished z) := rfl

theorem resume_denied (d : Draw Secrets Q A Seed) (k : Nat) (c : Ctx) (r : Request)
    (deliver : Bool) (next : Option (Reply Publication) → Campaign Public Witness Request Publication Q A Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (denied : @decide (RP.base.allowed c r) (RP.base.allowedDecidable c r) = false) :
    resume RP E (cutoff (k+1)) d (.selected c r deliver next st ss k j o) =
      resume RP E (cutoff k) d (.selected c r deliver next st ss k j o) := by
  simp only [resume,checked_denied RP _ d k c r st ss denied,PTrace.bind]
  apply congrArg (PTrace.mark _)
  apply congrArg (PTrace.mark _)
  apply congrArg (PTrace.mark _)
  apply scheduled_tail_congr
  intro a ha
  simp only [cutoff,if_neg (show ¬a < k+1 by omega),if_neg (show ¬a < k by omega)]

end ManySpend.CampaignSplice
#print axioms ManySpend.CampaignSplice.scheduled_tail_congr
#print axioms ManySpend.CampaignSplice.checked_denied
#print axioms ManySpend.CampaignSplice.resume_finished
#print axioms ManySpend.CampaignSplice.resume_denied
