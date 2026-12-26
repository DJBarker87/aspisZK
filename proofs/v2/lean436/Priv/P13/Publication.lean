import Priv.P13.Bound
import Priv.P12.Certificates
noncomputable section
namespace V2.ZK.Honest.Trial.Four
open PMF Sound Sound.RO MvPolynomial Concrete.Fibre Concrete.Fibre.Four
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
theorem slack : cost < 8974429/100000000 := by
  have ha : Sound.atom ≤ 1/2^70 := (le_div_iff₀ (by positivity)).mpr small_atom
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have h : base * Sound.atom ≤ 1/2^39 := by
    apply (mul_le_mul_of_nonneg_left ha hb.le).trans
    unfold base
    norm_num
  have hp : (base * Sound.atom)^16 ≤ 1/2^39 :=
    (pow_le_of_le_one (mul_nonneg hb.le atom_nonneg) (h.trans (by norm_num))
      (by decide : (16:ℕ) ≠ 0)).trans h
  have ht : Rate.trace ≤ (15870/(2^31-1))*(1+1/2^95) :=
    mul_le_mul_of_nonneg_left Rate.density_bound (div_nonneg (by norm_num) hb.le)
  have hs : Rate.scan ≤ 1/2^70 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  unfold cost Rate.circle
  linarith only [ht,ha,hp,hs,accepted_bound.2]

#print axioms slack
end V2.ZK.Honest.Trial.Four
end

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
namespace TrialHash
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


theorem imageOf {A : Type} [Fintype A] (f : A → Bytes) (k : Bytes) (a : A) (eq : f a = k) :
    k ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨a,Finset.mem_univ _,eq⟩

theorem boundedLists (n : ℕ) : ∃ R : Finset Bytes, ∀ k : Bytes, k.length ≤ n → k ∈ R := by
  letI : Fintype UInt8 := Fintype.ofSurjective (fun x : Fin 256 => x.val.toUInt8)
    (fun x => ⟨⟨x.toNat,x.toNat_lt⟩,UInt8.ofNat_toNat⟩)
  let tab : (Σ i : Fin (n+1), Fin i.val → UInt8) → Bytes := fun t => List.ofFn t.2
  exact ⟨Finset.univ.image tab,fun k hk =>
    imageOf tab k ⟨⟨k.length,Nat.lt_succ_of_le hk⟩,k.get⟩ (List.ofFn_get k)⟩

theorem universeExists : ∃ R, complete R := boundedLists 4096

def publishes : Reason ⊕ Bool → PMF Bool
  | .inl _ => PMF.pure false
  | .inr b => PMF.pure b

variable (e : Fin orderF ≃ F)
local notation "μ" => uniformOfFintype Trial.Pool
local notation "g" => StrictRank.check e Trial.Domain.node
attribute [local irreducible] StrictRank.check
theorem poolSuccess :
    1 - (Trial.Four.cost : ℝ) ≤ yes ((poolTrial e).bind publishes) := by
  have comp : yes ((poolTrial e).bind publishes) +
      chance μ (fun i => g i ≠ .inr (some i)) = 1 := by
    rw [poolTrial,PMF.bind_map,yes_bind]
    unfold chance avg
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← mass μ]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,decidePool]
    obtain ⟨z,eq⟩ : ∃ z, g i = z := ⟨_,rfl⟩
    rcases z with r|(_|j)
    · simp [eq,signal,publishes,yes]
    · simp [eq,signal,publishes,yes]
    · have h : i = j := ((StrictRank.publishes e Trial.Domain.node i j).mp eq).2.2.2
      rw [← h] at eq
      simp [eq,signal,publishes,yes]
  linarith only [comp,Trial.Four.failure e Packed.Eval.tests]

variable (R : Finset Bytes) (c : Request) (h : Store) (w : Coins) (S : Finset Bytes)
attribute [local irreducible] hashedTrial poolTrial
theorem exactLower (ok : w.ok 0 = true) (all : complete R) (past : coversStore S h) :
    1 - (Trial.Four.cost : ℝ) - cost S.card ≤ yes ((hashedTrial e R c h w).bind publishes) := by
  have cmp := transfer e R c h w S ok all past publishes
  linarith only [poolSuccess e,(abs_le.mp cmp).1]

theorem publication (ok : w.ok 0 = true) (all : complete R) (past : coversStore S h)
    (size : S.card ≤ 2^97) :
    9102557/10000000 < yes ((hashedTrial e R c h w).bind publishes) := by
  have up := (Rat.cast_lt (K := ℝ)).mpr Trial.Four.slack
  push_cast at up
  have fee := estimate _ size
  unfold dy at fee
  linarith only [exactLower e R c h w S ok all past,up,fee]

#print axioms universeExists
#print axioms poolSuccess
#print axioms exactLower
#print axioms publication
end TrialHash
end V2.ZK.Campaign.Seeded.Online.Wire
