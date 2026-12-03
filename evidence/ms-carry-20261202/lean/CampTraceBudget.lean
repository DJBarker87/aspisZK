import CampaignBound

/-! Structural fuel accounting for the programmed trace. Installing patches is
not observer work. The bound holds for every oracle and initial oracle state. -/
set_option autoImplicit false
namespace ManySpend.Camp
open HonestCall HonestCall.Rev2 ManySpend.CampaignBound
variable {Public Request Publication Q A Ctx R S : Type}

def Fuel (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat) :
    PTrace Public Request Publication Q A Ctx R → Nat → Prop
  | .done _, _ => True
  | .read o _ next, n => rc o ≤ n ∧ ∀ a, Fuel rc ec (next a) (n - rc o)
  | .mark e next, n => ec e ≤ n ∧ Fuel rc ec next (n - ec e)
  | .program _ _ next, n => Fuel rc ec next n

theorem fuel_mono (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ n m, Fuel rc ec T n → n ≤ m → Fuel rc ec T m := by
  induction T with
  | done r => intros; trivial
  | read o q next ih =>
    intro n m h hnm
    exact ⟨h.1.trans hnm, fun a => ih a _ _ (h.2 a) (by omega)⟩
  | mark e next ih =>
    intro n m h hnm
    exact ⟨h.1.trans hnm, ih _ _ h.2 (by omega)⟩
  | program i p next ih => exact ih

theorem fuel_bind (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ (f : R → PTrace Public Request Publication Q A Ctx S) a b n,
      Fuel rc ec T a → (∀ x, Fuel rc ec (f x) b) → a + b = n →
      Fuel rc ec (T.bind f) n := by
  induction T with
  | done r => intro f a b n ha hf hn; exact fuel_mono rc ec _ b n (hf r) (by omega)
  | read o q next ih =>
    intro f a b n ha hf hn
    refine ⟨by have := ha.1; omega, fun x => ?_⟩
    exact ih x f (a - rc o) b (n - rc o) (ha.2 x) hf (by have := ha.1; omega)
  | mark e next ih =>
    intro f a b n ha hf hn
    refine ⟨by have := ha.1; omega, ?_⟩
    exact ih f (a - ec e) b (n - ec e) ha.2 hf (by have := ha.1; omega)
  | program i p next ih => exact ih

theorem fuel_run [DecidableEq Q] (rc : Origin → Nat)
    (ec : Event Public Request Publication Ctx → Nat) (H : Q → A)
    (T : PTrace Public Request Publication Q A Ctx R) :
    ∀ n, Fuel rc ec T n → ∀ state,
      WorkMonitor.used rc ec (entries (T.runFrom H state).journal) ≤ n := by
  induction T with
  | done r => intro n h state; exact Nat.zero_le _
  | read o q next ih =>
    intro n h state
    rw [entries_read_run]
    change rc o + WorkMonitor.used rc ec _ ≤ n
    have t := ih (effective state.patches H q) (n - rc o) (h.2 _)
      {state with reads := (q,o) :: state.reads}
    have := h.1
    omega
  | mark e next ih =>
    intro n h state
    rw [entries_mark_run]
    change ec e + WorkMonitor.used rc ec _ ≤ n
    have t := ih (n - ec e) h.2 state
    have := h.1
    omega
  | program i p next ih =>
    intro n h state
    simpa only [PTrace.runFrom, entries_append, entries_map_inr, List.nil_append]
      using ih n h (install i p state).1

theorem fuel_plift_zero (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat)
    (o : Origin) (ho : rc o = 0) (p : Program Q A R) :
    Fuel rc ec (plift o p) 0 := by
  induction p with
  | done r => trivial
  | ask q next ih => simpa only [plift, lift, embed, Fuel, ho, Nat.sub_zero] using And.intro (Nat.le_refl 0) ih

variable {Secrets Witness Store SimStore Seed Sample SimSample : Type}
theorem fuel_external_zero (rc : Origin → Nat) (ec : Event Public Request Publication Ctx → Nat)
    (P : Provider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
    (o : Origin) (ho : rc o = 0) (p : Program Q A R) :
    ∀ st ss, Fuel rc ec (embed (external P o p st ss)) 0 := by
  induction p with
  | done r => intros; trivial
  | ask q next ih =>
    intro st ss
    simp only [external, embed, Fuel, ho, Nat.sub_zero]
    exact ⟨Nat.le_refl 0, fun a => ih a _ _⟩

end ManySpend.Camp
#print axioms ManySpend.Camp.fuel_mono
#print axioms ManySpend.Camp.fuel_bind
#print axioms ManySpend.Camp.fuel_run
#print axioms ManySpend.Camp.fuel_plift_zero
#print axioms ManySpend.Camp.fuel_external_zero
