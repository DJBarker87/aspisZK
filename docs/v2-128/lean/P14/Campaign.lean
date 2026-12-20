import P14.Single
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable (e : Fin orderF ≃ F) (R : Finset Bytes) (c : Request) (b : Bucket)
local notation "μ" => uniformOfFintype AllWords
def once : ℕ → Store → PMF Bool
  | 0,_ => PMF.pure false
  | n+1,h => (μ).bind fun x =>
    if hit e R c h b x then PMF.pure true else once n (runPayment R e c h x).2

attribute [local irreducible] replaySlots
theorem increase (h : Store) (S : Finset Bytes) (past : coversStore S h) (x : AllWords) :
    ∃ T, coversStore T (runPayment R e c h x).2 ∧ T.card ≤ S.card + 2^28 := by
  have gen (z : Coins) (m : ℕ) (p : Fin m → Event) (y : Labels m radix) (small : m ≤ 2^28) :
      ∃ T, coversStore T (wholeAt R e c z m p (fun _ => none) h y).2 ∧ T.card ≤ S.card + 2^28 := by
    obtain ⟨T,a,q⟩ := growth e R c h z m p (fun _ => none) y S past
    exact ⟨T,a,q.trans (Nat.add_le_add_left small _)⟩
  exact gen (coinsAt e x) _ order.symm (x ∘ reserve) (by rw [count.1]; decide)

def lowerHit (n : ℕ) : ℝ := n * (1414106/2^160)

attribute [local irreducible] runPayment hit
theorem cumulative (all : TrialHash.complete R)
    (popular : 1414108 / 2^160 ≤ chance μ (fun x => firstOK e x ∧ question b x))
    (n : ℕ) (h : Store) (S : Finset Bytes) (past : coversStore S h)
    (room : S.card + n*2^28 ≤ 2^48) :
    lowerHit n ≤ yes (once e R c b n h) := by
  induction n generalizing h S with
  | zero => simp [lowerHit,once,yes]
  | succ n ih =>
    rw [once,yes_bind]
    have sm : (n:ℝ) ≤ 2^20 := by exact_mod_cast (show n ≤ 2^20 by omega)
    have lo : 0 ≤ 1-lowerHit n := by unfold lowerHit; linarith only [sm]
    have p := perPayment e R c h S all past (by omega) b popular
    let indicator := fun x => if hit e R c h b x then (1:ℝ) else 0
    have step : lowerHit (n+1) ≤ avg μ (fun x => (1-lowerHit n)*indicator x + lowerHit n) := by
      unfold indicator
      rw [average,scaled]
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left p lo) le_rfl)
      unfold floorHit lowerHit
      push_cast
      linarith only [sm]
    refine step.trans (meanMono _ ?_)
    intro x
    unfold indicator
    split
    · rw [mul_one,sub_add_cancel]; simp [yes]
    · obtain ⟨T,cover,sz⟩ := increase e R c h S past x
      rw [mul_zero,zero_add]
      exact ih _ T cover (by omega)

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
