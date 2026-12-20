import P14.Campaign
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
variable (p : PublicPayment) (v : Witness (statement p))
local notation "fam" => (fun _ : Unit => p)
local notation "wit" => (fun _ : Unit => v)
attribute [local irreducible] real interact once fixedClient
theorem literalHit :
    ∃ b, real e fam wit (fixedClient (2^20) b) = interact e fam (fixedClient (2^20) b) start ∧
    ∀ D : Finset Bytes, TrialHash.complete D →
      345 * dy 128 < yes (once e D (request v) b (2^20) start) := by
  obtain ⟨d,hd⟩ := chooseBucket e v
  refine ⟨d,zeroAdvantage e p v _ d,?_⟩
  intro D all
  exact lt_of_lt_of_le (by norm_num [lowerHit,dy])
    (cumulative e D (request v) d all hd (2^20) start ∅ (fun _ _ => rfl) (by decide))

theorem hitBoundary (n : ℕ) : lowerHit n ≤ dy 128 ↔ n ≤ 3037 := by
  unfold lowerHit dy
  constructor
  · intro h
    by_contra! ne
    have a : (3038 : ℝ) ≤ n := by exact_mod_cast ne
    linarith only [h,a]
  · intro h
    have a : (n : ℝ) ≤ 3037 := by exact_mod_cast h
    linarith only [a]

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
