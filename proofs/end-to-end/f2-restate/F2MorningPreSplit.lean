import AspisRRRealSwap

/-! The chronological pre-call execution can itself be split at
an earlier owner. The result includes the full halted provider state. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open HonestCall HonestCall.Rev2 AspisRR.RealSwap
open AspisRR.RealHidden (bind_assoc')


variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable (P : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

def preCont (d : Draw Secrets Q A Seed) (k last : Nat) :
    ((Bool × Store × SimStore) ⊕ Halt Public Witness Request Publication Q A Ctx Store SimStore) →
      PTrace Public Request Publication Q A Ctx
        ((Bool × Store × SimStore) ⊕ Halt Public Witness Request Publication Q A Ctx Store SimStore)
  | .inl z => .done (.inl z)
  | .inr h => pre P E d last (.call h.r h.deliver h.next) h.c h.st h.ss k h.j h.o

theorem pre_split (d : Draw Secrets Q A Seed) (k last : Nat) (hK : k ≤ last)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, i ≤ k →
      pre P E d last C c st ss i j o =
        (pre P E d k C c st ss i j o).bind (preCont P E d k last) := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o h
    simp only [pre, PTrace.bind]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ h
  | call r deliver next ih =>
    intro c st ss i j o h
    by_cases hik : i = k
    · subst i
      dsimp only [pre]
      rw [ite_eq_left (rfl : k = k)]
      rfl
    · have hil : i ≠ last := by omega
      simp only [pre, ite_eq_right hik, ite_eq_right hil, bind_assoc', PTrace.bind]
      congr 1
      funext z
      rw [ih _ c z.2.1 z.2.2 (i + 1) j o (by omega)]
  | prove x w next ih =>
    intro c st ss i j o h
    simp only [pre, bind_assoc', PTrace.bind]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o + 1) h]
  | submit code next ih =>
    intro c st ss i j o h
    simp only [pre, bind_assoc', PTrace.bind]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j + 1) o h]
  | advance proposed next ih =>
    intro c st ss i j o h
    simp only [pre, PTrace.bind]
    rw [ih _ st ss i j o h]

theorem pre_congr_interval (d₁ d₂ : Draw Secrets Q A Seed)
    (family : d₁.family = d₂.family) (own : d₁.ownCoins = d₂.ownCoins)
    (start last : Nat)
    (coin : ∀ i, start ≤ i → i < last →
      d₁.simSamplerCoins i = d₂.simSamplerCoins i ∧ d₁.simCodeCoins i = d₂.simCodeCoins i)
    (C : Campaign Public Witness Request Publication Q A Ctx) :
    ∀ c st ss i j o, start ≤ i → i ≤ last →
      pre P E d₁ last C c st ss i j o = pre P E d₂ last C c st ss i j o := by
  induction C with
  | stop b => intros; rfl
  | ask q next ih =>
    intro c st ss i j o hStart hLast
    simp only [pre]
    congr 1
    funext a
    exact ih a _ _ _ _ _ _ hStart hLast
  | call r deliver next ih =>
    intro c st ss i j o hStart hLast
    by_cases h : i = last
    · simp only [pre, ite_eq_left h]
    · obtain ⟨hSam,hCode⟩ := coin i hStart (by omega)
      simp only [pre, ite_eq_right h, pcheckedCall, family, hSam, hCode]
      congr 1
      funext z
      rw [ih _ c z.2.1 z.2.2 (i + 1) j o (by omega) (by omega)]
  | prove x w next ih =>
    intro c st ss i j o hStart hLast
    simp only [pre, own]
    congr 1
    funext z
    rw [ih z.1 c z.2.1 z.2.2 i j (o + 1) hStart hLast]
  | submit code next ih =>
    intro c st ss i j o hStart hLast
    simp only [pre]
    congr 1
    funext z
    congr 1
    funext v
    rw [ih v.1 c v.2.1 v.2.2 i (j + 1) o hStart hLast]
  | advance proposed next ih =>
    intro c st ss i j o hStart hLast
    simp only [pre]
    rw [ih _ st ss i j o hStart hLast]

#print axioms pre_split
#print axioms pre_congr_interval
end AspisE2E.F2Morning
