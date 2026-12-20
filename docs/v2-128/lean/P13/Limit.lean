import P13.Constant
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

variable (e : Fin orderF ≃ F) (p : PublicPayment) (w : Witness (statement p))
local notation "fam" => (fun _ : Unit => p)
local notation "wit" => (fun _ : Unit => w)
attribute [local irreducible] exposureCost fixedClient real interact

theorem ownerObstruction :
    ∃ t : Client Unit Bool (2^20) (2^96),
      real e fam wit t = interact e fam t start ∧
      172 * dy 128 < exposureCost e fam wit t ∧
      ¬exposureCost e fam wit t ≤ residual := by
  obtain ⟨b,h⟩ := obstruction e p w (2^20) (by decide)
  have big : 172 * dy 128 < bill e p w (2^20) b :=
    lt_of_lt_of_le (by norm_num [dy]) h
  exact ⟨fixedClient _ b,zeroAdvantage e p w _ b,big,
    (available.2.trans ((show dy 128 < 172 * dy 128 by norm_num [dy]).trans big)).not_ge⟩

def leak (secret : Bool) : Arithmetic where
  first _ _ _ := 0
  second _ _ _ _ := 0
  folded _ _ _ _ := 0
  body _ _ _ _ := if secret then 1 else 0

def replaceArithmetic (z : Arithmetic) : Witness (statement p) :=
  ⟨w.1,w.2.1,w.2.2.1,z⟩

theorem leakProbe (secret : Bool) :
    ∃ t : Client Unit Bool (2^20) (2^96),
      ¬exposureCost e fam (fun _ => replaceArithmetic p w (leak secret)) t ≤ residual := by
  obtain ⟨t,_,_,h⟩ := ownerObstruction e p (replaceArithmetic p w (leak secret))
  exact ⟨t,h⟩

def lower (n : ℕ) := Strict.total n (2^96) (2^20) (2^20) + (n:ℝ)*707054/2^160

theorem crossing : lower 6072 < dy 128 ∧ dy 128 < lower 6073 := by
  simp only [lower,Strict.total,Strict.floorValue,dy]
  norm_num [Secret.cost,internal,Strict.limit,radix,min_def]

theorem necessary (n : ℕ) (cap : n ≤ 2^23)
    (ok : ∀ t : Client Unit Bool n (2^96),
      min 1 (Strict.total n (2^96) (2^20) (2^20) + exposureCost e fam wit t) ≤ dy 128) :
    n ≤ 6072 := by
  obtain ⟨b,h⟩ := obstruction e p w n cap
  have le := (min_le_iff.mp (ok (fixedClient n b))).resolve_left (by norm_num [dy])
  by_contra! hn
  have mono : lower 6073 ≤ lower n := by
    unfold lower
    exact add_le_add (Strict.monotone _ _ _ (show 6073 ≤ n by omega))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (show 6073 ≤ n by omega)) (by norm_num)) (by positivity))
  exact crossing.2.not_ge (mono.trans ((add_le_add le_rfl h).trans le))

#print axioms ownerObstruction
#print axioms leakProbe
#print axioms crossing
#print axioms necessary
end V2.ZK.Campaign.Seeded.Online.Wire
