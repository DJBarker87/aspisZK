import Reports11
import Execution11
import Compose10
import compose.Withdrawal

noncomputable section
namespace V2.Coupling.R3.Transfer
open Sound Sound.IOP Sound.RO ZK3 ZK3.Hybrid ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire Attempted.Balanced11
open Sound.RO.Exchange Deferred
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 125000
set_option exponentiation.threshold 512
local notation "e₀" => Cost2.v2EquivF_comp

theorem ceiling {n : ℕ} (small : n ≤ 2^20) :
    (n : ℝ) * Strict.loss < 1/2^201 := by
  have hn : (n : ℝ) ≤ 2^20 := by exact_mod_cast small
  rw [Strict.floorValue]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn (by positivity)) (by norm_num)

section Report
def pack (a : Online.Input) (w : Online.Witness a) (f : Family8 a w.1) : Witness8 a :=
  Sigma.mk w.1 (Prod.mk (Attempted.toCoeffTrace w.2.1) f)

variable {I V : Type} (a : I → Online.Input) (w : ∀ j, Online.Witness (a j))
  (f : ∀ j, Family8 (a j) (w j).1)

theorem adaptive (norm : ∀ j, Joint.normal (Attempted.toCoeffTrace (w j).2.1).val)
    {n r : ℕ} (small : n ≤ 2^20) (R : Finset Bytes)
    (render : Online.Input → Online.Renderer) (t : Strategy I V n r) (h : Store) :
    Close (projected8Campaign e₀ R a render (fun j => pack (a j) (w j) (f j)) t h)
      (simulateCampaign e₀ R a render t h) (1/2^201) :=
  Close.mono (projected8Privacy e₀ R a render (fun j => pack (a j) (w j) (f j)) norm t h) (ceiling small).le
end Report

section Payments
variable {I V : Type} (D : Geometry M F G) (x : I → PublicPayment)
    (v : ∀ j, Builder.Valid (x j) D)
def inputs (j : I) := statement (Context7.pinned (x j))
def actual (j : I) : Online.Witness (inputs x j) :=
  R3.Witness.construct D e₀ (Context7.pinned (x j)) (Builder.input (x j) D (v j))
    (Builder.admissible (x j) D (v j))
theorem payments {n r : ℕ} (small : n ≤ 2^20) (R : Finset Bytes)
    (render : Online.Input → Online.Renderer) (t : Strategy I V n r) (h : Store)
    (f : ∀ j, Family8 (inputs x j) (actual D x v j).1) :
    Close (projected8Campaign e₀ R (inputs x) render
        (fun j => pack (inputs x j) (actual D x v j) (f j)) t h)
      (simulateCampaign e₀ R (inputs x) render t h) (1/2^201) :=
  adaptive (inputs x) (actual D x v) f (fun j =>
    Balanced.normalTrace e₀ D (Context7.pinned (x j)) (Builder.input (x j) D (v j))
      (Builder.admissible (x j) D (v j))) small R render t h
end Payments
#print axioms payments

-- Fix the efficient observer before applying computational assumptions.
def advantage {V : Type} (k : V → PMF Bool) (p q : PMF V) :=
  |yes (p.bind k) - yes (q.bind k)|

theorem transfer {V : Type} (k : V → PMF Bool) (wallet idealKeys independent sim : PMF V)
    {prf rng ε : ℝ} (keys : advantage k wallet idealKeys ≤ prf)
    (coins : advantage k idealKeys independent ≤ rng) (privacy : Close independent sim ε) :
    advantage k wallet sim ≤ prf + rng + ε := by
  unfold advantage at *
  have h := privacy k
  rw [abs_le] at keys coins h ⊢
  constructor <;> linarith only [keys,coins,h]

theorem costFloor (t q : ℕ) (used : 1 ≤ t + q) :
    4 / (2:ℝ)^128 ≤ Compose.Linked.Withdrawal.hkdfLoss t q := by
  have h : (1:ℝ) ≤ t + (q:ℝ) := by exact_mod_cast used
  unfold Compose.Linked.Withdrawal.hkdfLoss
  gcongr
  linarith

#print axioms ceiling
#print axioms adaptive
#print axioms transfer
#print axioms costFloor
end V2.Coupling.R3.Transfer
