import CampaignBound

/-! A syntactic call bound identifies the high hybrid with the real endpoint
before choosing an oracle law. This avoids assuming endpoint budgets merely
to transport those budgets between carriers. -/
set_option autoImplicit false
namespace ManySpend.Cover
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (env : Environment Public Witness Publication Q A Ctx Seed)

 theorem bounded_mode_congr (mode mode' : Nat → World) (d : Draw Secrets Q A Seed)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ r s cc p, CBounded C r s cc p → ∀ c st ss i j o,
    (∀ k, k < i+cc → mode k = mode' k) →
    pscheduled RP env mode d C c st ss i j o = pscheduled RP env mode' d C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro r s cc p h c st ss i j o hm
    simp only [CBounded] at h
    simp only [pscheduled]
    congr 1
    funext a
    exact ih a _ _ _ _ (h.2 a) _ _ _ _ _ _ hm
  | call req del next ih =>
    intro r s cc p h c st ss i j o hm
    simp only [CBounded] at h
    simp only [pscheduled, hm i (by omega)]
    congr 1
    funext z
    congr 1
    apply ih _ _ _ _ _ (h.2 _) _ _ _ _ _ _
    intro k hk
    exact hm k (by omega)
  | prove x w next ih =>
    intro r s cc p h c st ss i j o hm
    simp only [CBounded] at h
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    exact ih _ _ _ _ _ (h.2 _) _ _ _ _ _ _ hm
  | submit code next ih =>
    intro r s cc p h c st ss i j o hm
    obtain ⟨_, k, _, _, hn⟩ := h
    simp only [pscheduled]
    congr 1
    funext z
    congr 1
    funext v
    congr 1
    exact ih _ _ _ _ _ (hn _) _ _ _ _ _ _ hm
  | advance x next ih =>
    intro r s cc p h c st ss i j o hm
    simp only [pscheduled]
    congr 1
    exact ih _ _ _ _ h _ _ _ _ _ _ hm

 theorem bounded_high [DecidableEq Q] (C : Campaign Public Witness Request Publication Q A Ctx)
    (r s cc p n : Nat) (h : CBounded C r s cc p) (cap : cc ≤ n)
    (c : Ctx) (d : Draw Secrets Q A Seed) :
    pscheduledExecution RP env (cutoff n) c C d = pexecution RP env .real c C d := by
  unfold pexecution pscheduledExecution
  rw [bounded_mode_congr RP env (cutoff n) (fun _ => .real) d C r s cc p h
    c RP.base.initial RP.base.simInitial 0 0 0 (by
      intro k hk
      exact if_pos (Nat.lt_of_lt_of_le (by simpa only [Nat.zero_add] using hk) cap))]

end ManySpend.Cover
#print axioms ManySpend.Cover.bounded_mode_congr
#print axioms ManySpend.Cover.bounded_high
