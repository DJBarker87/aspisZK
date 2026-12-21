import front.Cost
import front.Depth

noncomputable section
namespace V2Model.D1Route.Concrete
open RunsMeter
open FG Redirect3 V2.Redirect V2.Redirect2 V2.Campaign V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open V2.SimSound3 V2.ZK3 V2.Cost2.Security

variable {I V : Type} {h n r k m Q D T L P : ℕ}
    (g : Game d1 I V h n r k) (W : Wallet g) (p : Pin.Pool g) (law : PMF (Keys h)) [Fintype I] (s : Source h I)
local notation "μ" => Live.simTapeJoint law n r
local notation "u" => ceiling n h k D T L P

/-- Specialise all nine conclusions of the existing adaptive theorem. -/
theorem meteredAdaptive {S O : Type} [Fintype S] [NeZero h] {curve : ℕ → ℚ}
    (reg : Registry g W p) (a : Meter g W law Q)
    (ok : Agree g W s) (size : Sizes g W p Q D T L P)
    (salts : CR (runs g W p s law saltStep) (SaltFamilyCR_24 d1) 6 (inRange saltCRBound))
    (serials : CR (runs g W p s law nullStep) NullifierHashCR_24 4 (inRange crBound))
    (binding : CR (runs g W p s law bindStep) Opening.collide 6 (inRange curve))
    (range : Q + u + 6 < 2 ^ 128)
    (ideal : Model μ (candidates g W) S O m (Q+u)) :
    let K := keyCost (h+5*m) h k (Q+u) 6
    let F := fullBound n Q u 6 K curve
    let actual := run g W law
    let δ := sentinelAbortMass law (good g W)
    mass actual (event (unsound g W)) ≤ min 1 (Work.error n Q) ∧
    mass actual (event (win g)) ≤ bound n Q u 6 K ∧
    Close actual (matched g W law) (pin3PrivacyBound n r 0 0) ∧
    mass actual (event (D1.joint g (recovery g W) (history g W p reg) (spends g W))) ≤ F ∧
    mass actual (event (joint g W p)) ≤ F ∧
    mass actual isAbort = δ ∧
    Close actual (alwaysRun g law) (pin3PrivacyBound n r 0 0 + δ) ∧
    mass actual (fun z => event (joint g W p) z ∨ isAbort z) ≤ min 1 (F + δ) ∧
    mass actual (event fun x v => altered g x v ∨ joint g W p x v) ≤
      min 1 (F + mass actual (event (conflict g))) :=
  secureD1Adaptive g W p law reg a
    (checked g W p s law reg ok size salts serials binding range) ideal


theorem prefixCap (z : Redirect3.Sample h n r) (a b : ℕ)
    (deposits : (roots (forest ((frame g W p z).wanted.map Note.path) ∪
      forest (paths g z.1))).card ≤ a)
    (outputs : (edges (forest ((frame g W p z).wanted.map Note.path) ∪
      forest (paths g z.1))).card ≤ b) :
    prefixWork g W p z ≤ a + 3*b := by
  rw [prefixWork, splitWork]
  exact Nat.add_le_add deposits (Nat.mul_le_mul_left _ outputs)

#print axioms meteredAdaptive
#print axioms prefixCap
end V2Model.D1Route.Concrete
