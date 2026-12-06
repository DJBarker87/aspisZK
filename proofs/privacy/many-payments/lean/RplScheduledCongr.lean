import HonestCallProgrammed

/-! Structural execution congruence; equality includes journal, result, and
final programmed-oracle state. No reach or budget hypothesis is needed. -/
namespace ManySpend.Rpl
open HonestCall HonestCall.Rev2
set_option autoImplicit false
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

 theorem scheduled_of_calls
    (env : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (d e : Draw Secrets Q A Seed)
    (own : d.ownCoins = e.ownCoins)
    (calls : ∀ i c r st ss, pcheckedCall RP (mode i) d i c r st ss =
      pcheckedCall RP (mode i) e i c r st ss)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    pscheduled RP env mode d C c st ss i j o = pscheduled RP env mode e C c st ss i j o := by
  induction C generalizing c st ss i j o with
  | stop b => rfl
  | ask q next ih => simp only [pscheduled, ih]
  | call r deliver next ih => simp only [pscheduled, calls, ih]
  | prove x w next ih => simp only [pscheduled, own, ih]
  | submit code next ih => simp only [pscheduled, ih]
  | advance proposed next ih => simp only [pscheduled, ih]

theorem scheduled_active_records
    (env : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (d e : Draw Secrets Q A Seed) (family : d.family = e.family) (own : d.ownCoins = e.ownCoins)
    (real : ∀ i, mode i = .real → d.samplerCoins i = e.samplerCoins i ∧ d.codeCoins i = e.codeCoins i)
    (sim : ∀ i, mode i = .simulated → d.simSamplerCoins i = e.simSamplerCoins i ∧ d.simCodeCoins i = e.simCodeCoins i)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (c : Ctx) (st : Store) (ss : SimStore) (i j o : Nat) :
    pscheduled RP env mode d C c st ss i j o = pscheduled RP env mode e C c st ss i j o := by
  apply scheduled_of_calls RP env mode d e own
  intro k c r st ss
  cases h : mode k with
  | real =>
    obtain ⟨hs, hc⟩ := real k h
    simp only [pcheckedCall, checkedCall, family, hs, hc]
  | simulated =>
    obtain ⟨hs, hc⟩ := sim k h
    simp only [pcheckedCall, family, hs, hc]

theorem execution_of_calls [DecidableEq Q]
    (env : Environment Public Witness Publication Q A Ctx Seed) (mode : Nat → World)
    (d e : Draw Secrets Q A Seed) (oracle : d.oracle = e.oracle) (own : d.ownCoins = e.ownCoins)
    (calls : ∀ i c r st ss, pcheckedCall RP (mode i) d i c r st ss =
      pcheckedCall RP (mode i) e i c r st ss)
    (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx) :
    pscheduledExecution RP env mode c C d = pscheduledExecution RP env mode c C e := by
  unfold pscheduledExecution
  rw [scheduled_of_calls RP env mode d e own calls, oracle]

end ManySpend.Rpl
#print axioms ManySpend.Rpl.scheduled_of_calls
#print axioms ManySpend.Rpl.scheduled_active_records
#print axioms ManySpend.Rpl.execution_of_calls
