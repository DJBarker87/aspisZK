import AspisRRBlitzB3fixQuotient

set_option autoImplicit false
namespace AspisRR.BlitzB3fix.Forward
open HonestCall HonestCall.Rev2 AspisRR.RealHidden AspisRR.RealSwap AspisRR.RealComposition
open AspisRR.BlitzB3fix.Quotient
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample : Type}
variable [DecidableEq Q]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)

/-- All attempted points count, including dropped and shown points. H, s and L
are fixed before the call's two coins are sampled. -/
def patchHit (i : Nat) (c : Ctx) (r : Request) (x : Public) (ss : SimStore)
    (H : Q → A) (s : OracleState Q A) (L : List Q) (σ : Seed × Seed) : Prop :=
  ∃ qa ∈ ((preTrace RP i c r x ss σ.1 σ.2).runFrom H s).result.1.2, qa.1 ∈ L

/-- Provider premise supplied by fixed-list salt estimates. No actual-law or
background-dependent-list obligation is requested from the provider. -/
def ForwardFreshBelow (n : Nat) (slaw : Nat → Law (Seed × Seed)) (epsFwd : ℚ) : Prop :=
  ∀ i, i < n → ∀ c r x ss H s (L : List Q),
    (slaw i).mass (patchHit RP i c r x ss H s L) ≤ L.length * epsFwd

theorem setCoins_twice (d : Draw Secrets Q A Seed) (i : Nat) (σ τ : Seed × Seed) :
    setCoins (setCoins d i σ) i τ = setCoins d i τ := by
  unfold setCoins
  congr 1 <;> funext j <;> by_cases hj : j = i <;> simp [hj]

theorem prefixRun_setCoins (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx) (i : Nat)
    (d : Draw Secrets Q A Seed) (σ : Seed × Seed) :
    prefixRun RP E ctx C i (setCoins d i σ) = prefixRun RP E ctx C i d := by
  have ht := pre_congr RP RP rfl E (setCoins d i σ) d rfl rfl i
    (fun j hj => ⟨rfl, rfl, by simp [setCoins, hj], by simp [setCoins, hj]⟩)
    C ctx RP.base.initial RP.base.simInitial 0 0 0
  unfold prefixRun
  rw [ht]
  rfl

/-- Conditioning on the background fixes H, the reachable call start, and L.
CoinResample then averages the provider's fixed-list estimate. -/
theorem conditioned_forward_le (E : Environment Public Witness Publication Q A Ctx Seed) (ctx : Ctx)
    (C : Campaign Public Witness Request Publication Q A Ctx)
    (law : Law (Draw Secrets Q A Seed)) (slaw : Nat → Law (Seed × Seed))
    (zero : Seed × Seed) (n : Nat) (epsFwd : ℚ) (heps : 0 ≤ epsFwd)
    (hC : CoinResample law slaw) (hF : ForwardFreshBelow RP n slaw epsFwd) :
    Quotient.ForwardFreshBelow RP E ctx C law zero n epsFwd := by
  intro i hi m L hL
  rw [hC i]
  have step (d : Draw Secrets Q A Seed) :
      (slaw i).mass (fun σ => forwardHitAt RP E ctx C zero i L (setCoins d i σ)) ≤ m * epsFwd := by
    cases hz : (prefixRun RP E ctx C i d).result with
    | inl b =>
      apply mass_le_of_false _ _ _ (mul_nonneg (Nat.cast_nonneg _) heps)
      intro σ h
      simpa only [forwardHitAt, prefixRun_setCoins, hz] using h
    | inr h =>
      have hp := hF i hi h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss d.oracle
        (prefixRun RP E ctx C i d).final (L (setCoins d i zero))
      have hm : ((L (setCoins d i zero)).length : ℚ) ≤ m := by exact_mod_cast hL _
      refine le_trans (mass_mono _ _ _ (fun σ hh => ?_)) (hp.trans (mul_le_mul_of_nonneg_right hm heps))
      have hhr : RP.base.allowed h.c h.r ∧
          patchHit RP i h.c h.r (RP.base.publicOf d.family h.c h.r) h.ss d.oracle
            (prefixRun RP E ctx C i d).final (L (setCoins d i zero)) σ := by
        simp only [forwardHitAt, prefixRun_setCoins, hz, setCoins_twice] at hh
        exact ⟨hh.1, by simpa only [patchHit, setCoins, ite_true] using hh.2⟩
      exact hhr.2
  have hw := AspisRR.RealCoupling.wsum_le (m * epsFwd) law.weights
    (fun d => (slaw i).mass (fun σ => forwardHitAt RP E ctx C zero i L (setCoins d i σ)))
    law.nonnegative (fun z _ => step z.1)
  simpa only [law.normalized, one_mul] using hw

#check @ForwardFreshBelow
#check @prefixRun_setCoins
#check @conditioned_forward_le
#print axioms prefixRun_setCoins
#print axioms conditioned_forward_le
end AspisRR.BlitzB3fix.Forward
