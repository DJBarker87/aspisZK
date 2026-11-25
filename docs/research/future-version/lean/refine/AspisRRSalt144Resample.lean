import AspisRRSalt144Honest
import AspisRRSalt133Combined
import AspisRRSalt143Entropy

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisRR.RoundSalt2 AspisRR.RoundSalt11 AspisRR.RoundSalt17
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Exchange one vector coordinate with an independently drawn replacement. -/
def exchange {A : Type} {N : Nat} (i : Fin N) (x : (Fin N → A) × A) :
    (Fin N → A) × A := (Function.update x.1 i x.2, x.1 i)

theorem exchange_involutive {A : Type} {N : Nat} (i : Fin N) :
    Function.Involutive (exchange (A := A) i) := by
  rintro ⟨v,r⟩
  apply Prod.ext
  · funext j
    by_cases h : j = i
    · subst j; simp only [exchange, Function.update_self]
    · simp only [exchange, Function.update_of_ne h]
  · simp only [exchange, Function.update_self]

/-- The two worlds have the same complete product-coin law, for every score. -/
theorem exchange_law {A : Type} [Fintype A] [Nonempty A] {N : Nat}
    (i : Fin N) (score : (Fin N → A) → A → ℚ) :
    mean (fun v => mean (fun r => score (Function.update v i r) (v i))) =
      mean (fun v => mean (fun r => score v r)) := by
  let e : ((Fin N → A) × A) ≃ ((Fin N → A) × A) :=
    { toFun := exchange i, invFun := exchange i,
      left_inv := exchange_involutive i, right_inv := exchange_involutive i }
  have h := mean_equiv e (fun x => score x.1 x.2)
  change mean (fun x : (Fin N → A) × A =>
    score (Function.update x.1 i x.2) (x.1 i)) = mean (fun x : (Fin N → A) × A => score x.1 x.2) at h
  exact (mean_prod (fun (v : Fin N → A) (r : A) =>
    score (Function.update v i r) (v i))).symm.trans (h.trans (mean_prod score))

/-- Both seed and salt collisions are counted before any good-branch conditioning. -/
def coinCollision {n : Nat} (seeds : Fin (8*n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State) : Prop :=
  ¬ Function.Injective seeds ∨ ¬ Function.Injective values

def combinedCollisionTerm (n : Nat) : ℚ :=
  ((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1) +
    ((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256

theorem coin_collision_bound (n : Nat) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values =>
      RoundSalt143.ind (coinCollision seeds values))) ≤ combinedCollisionTerm n := by
  have point : ∀ (seeds : Fin (8*n) → NZ)
      (values : Fin (Fintype.card (DerivIndex n)) → State),
      RoundSalt143.ind (coinCollision seeds values) ≤
        (if Function.Injective seeds then (0:ℚ) else 1) +
        (if Function.Injective values then (0:ℚ) else 1) := by
    intro seeds values
    by_cases hs : Function.Injective seeds <;> by_cases hv : Function.Injective values <;>
      simp only [coinCollision, RoundSalt143.ind, hs, hv, not_true_eq_false,
        not_false_eq_true, false_or, true_or, ite_true, ite_false] <;> norm_num
  apply le_trans (mean_mono (fun s => mean_mono (point s)))
  simp only [FS.mean_add, mean_const]
  exact add_le_add (nz_attempt_seeds_not_injective n) (RoundSalt10.vf_not_inj _)

/-- Excluding a collision in either world costs twice the combined charge. -/
theorem two_world_collision_bound (n : Nat)
    (i : Fin (Fintype.card (DerivIndex n))) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values => mean (fun r : State =>
      RoundSalt143.ind (coinCollision seeds values ∨
        coinCollision seeds (Function.update values i r))))) ≤
      2 * combinedCollisionTerm n := by
  have point : ∀ (s : Fin (8*n) → NZ) (v : Fin (Fintype.card (DerivIndex n)) → State) r,
      RoundSalt143.ind (coinCollision s v ∨ coinCollision s (Function.update v i r)) ≤
        RoundSalt143.ind (coinCollision s v) + RoundSalt143.ind (coinCollision s (Function.update v i r)) := by
    intro s v r
    by_cases a : coinCollision s v <;> by_cases b : coinCollision s (Function.update v i r) <;>
      simp [RoundSalt143.ind, a, b]
  have h := mean_mono (fun s => mean_mono (fun v => mean_mono (point s v)))
  simp only [FS.mean_add, mean_const] at h
  have law : ∀ s : Fin (8*n) → NZ,
      mean (fun v => mean (fun r : State => RoundSalt143.ind (coinCollision s (Function.update v i r)))) =
      mean (fun v => RoundSalt143.ind (coinCollision s v)) := by
    intro s
    simpa only [mean_const] using exchange_law i (fun v _ => RoundSalt143.ind (coinCollision s v))
  simp only [law] at h
  have b := coin_collision_bound n
  linarith

/-- The entropy failure arm is attached to the same two-world exclusion event
on the explicit product carrier. This is not yet an END-event inclusion. -/
theorem two_world_exclusion_with_entropy (n : Nat)
    (i : Fin (Fintype.card (DerivIndex n))) :
    mean (fun seeds : Fin (8*n) → NZ => mean (fun values => mean (fun r : State =>
      mean (fun coins : RoundSalt143.EntropyCoins n => RoundSalt143.ind
        ((coinCollision seeds values ∨ coinCollision seeds (Function.update values i r)) ∨
          RoundSalt143.entropyFailure n coins))))) ≤
      2 * combinedCollisionTerm n + RoundSalt143.entropyTerm n := by
  have step (s : Fin (8*n) → NZ)
      (v : Fin (Fintype.card (DerivIndex n)) → State) (r : State) :
      mean (fun coins : RoundSalt143.EntropyCoins n => RoundSalt143.ind
        ((coinCollision s v ∨ coinCollision s (Function.update v i r)) ∨
          RoundSalt143.entropyFailure n coins)) ≤
        RoundSalt143.ind (coinCollision s v ∨ coinCollision s (Function.update v i r)) +
          RoundSalt143.entropyTerm n := by
    have point : ∀ coins : RoundSalt143.EntropyCoins n,
        RoundSalt143.ind ((coinCollision s v ∨ coinCollision s (Function.update v i r)) ∨
          RoundSalt143.entropyFailure n coins) ≤
        RoundSalt143.ind (coinCollision s v ∨ coinCollision s (Function.update v i r)) +
          RoundSalt143.ind (RoundSalt143.entropyFailure n coins) := by
      intro coins
      by_cases a : coinCollision s v ∨ coinCollision s (Function.update v i r) <;>
        by_cases b : RoundSalt143.entropyFailure n coins <;> simp [RoundSalt143.ind, a, b]
    have h := mean_mono point
    rw [FS.mean_add, mean_const] at h
    exact h.trans (add_le_add le_rfl (RoundSalt143.entropy_failure_bound n))

  have h := mean_mono (fun s : Fin (8*n) → NZ => mean_mono
    (fun v : Fin (Fintype.card (DerivIndex n)) → State => mean_mono
    (fun r : State => step s v r)))
  simp only [mean_const, FS.mean_add] at h
  exact h.trans (add_le_add (two_world_collision_bound n i) le_rfl)

#print axioms exchange_involutive
#print axioms exchange_law
#print axioms coin_collision_bound
#print axioms two_world_collision_bound
#print axioms two_world_exclusion_with_entropy
end AspisRR.RoundSalt144
end
