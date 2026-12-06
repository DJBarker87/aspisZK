import AspisHitAt
import HitCoinLaw

/-! The selected 63_69mc Hit charge before table averaging. The event is
restricted to Dc67 and collision-free tapes, exactly as 63_65o. -/
noncomputable section
open Classical
open scoped BigOperators
namespace PTOP.AspisPrivacyCertificate62.ManyHit
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P
open PTOP.ComposeSeparation36sP PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate39P
open PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP PTOP.AspisPrivacyCertificate58dP
open PTOP.AspisPrivacyCertificate51P PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P
open PVSim PVSim.Causal PVSim.Prelude PrivacyGame PrivacyGame.Chain
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
attribute [local irreducible] Finset.sum Finset.univ Fintype.card

/-- Named selected-charge boundary. Each number is the existing RHS of
NumericalHitGoodDistinct65/roundBoundCellGood69, not a new layout assumption.
The call tape size below is the native N_call definition. -/
def hitCharge (Q2 h k : Nat) : ℚ :=
  (156044361 : ℚ) * ((Q2 : ℚ)+1256) * ((28427312 : ℚ)/(2 : ℚ)^256+(k : ℚ)/(2 : ℚ)^h)

abbrev FreshDraw := PC50 × (Fin N_call → State)

def goodHit {C D Pi R : Type} {Q1 Q2 : Nat}
    (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)
    (x : ↥(AD57 s store) → State) (z : FreshDraw) : Prop :=
  GoodSpace65 s store publish0 Dc67 (x,z) ∧
    Hit (S57 s store) (gameFinite62 s store publish0) (detFinite62 s store publish0) d (x,z)

/-- No oracle distribution is used: x is fixed throughout the fresh-coordinate
transport. The only law premise is the original KeysProduct55. -/
theorem hit_per_table {C D Pi R : Type} {Q1 Q2 : Nat}
    (s : CallInputs21 C D) (store : Store) (publish0 : Publication → Pi)
    (d : TwoPhase ↥(AD57 s store) State (Obs62 s store publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h : Nat)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu)
    (guard : sourcePublicCheck s.publicInput = true)
    (precheck : publicPrecheck21 s = true)
    (width : ∀ (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 s).encodeC2 r hs i).length = 128)
    (x : ↥(AD57 s store) → State) :
    mass (productWeight mu (uniform : (Fin N_call → State) → ℚ))
      (goodHit s store publish0 d x) ≤ hitCharge Q2 h CallLawPivot.K := by
  have core := roundBoundCellAt s store publish0 Dc67 d
    (commonInventory69 s store publish0)
    (goodStableExtension65 s store publish0 Dc67 (commonInventory69 s store publish0))
    nonceKey63 mu nu h CallLawPivot.K walletKeys
    (le_of_eq nonNonce_card63) (le_of_eq nonceKey_card63)
    (interface69 s store publish0 guard precheck width) x
  have law := mass_coin_tape_joint (N := N_call) mu nu (fun c => walletKeys.prod c)
    (goodHit s store publish0 d x)
  apply le_trans (le_of_eq ((mass_fintype_congr62 _ _ _ _).trans law))
  apply le_trans (le_of_eq ?_) core
  refine Finset.sum_congr ?_ ?_
  · exact congrArg (fun ft : Fintype _ => @Finset.univ _ ft) (Subsingleton.elim _ _)
  intro u _
  have weights : pw (Sum.elim (fun (_ : Fin N_call) (_ : State) =>
      1 / (Fintype.card State : ℚ)) nu) u = pw (jointNu62 nu) u := by
    unfold pw
    refine Finset.prod_congr ?_ ?_
    · exact congrArg (fun ft : Fintype _ => @Finset.univ _ ft) (Subsingleton.elim _ _)
    · intro j _; cases j <;> rfl
  rw [weights]
  apply indicator_any65
  have hf := hit_finite_raw62 s store publish0 d (x,jointCoins62 u,fun i => u (.inl i))
  have hp := hit_point63 s store publish0 (rawObserver62 s store publish0 d) x u
  have ha := hitCode_noalias63 s store publish0 x u
  change (Good65 s store publish0 Dc67 x u ∧ _) ↔ _
  exact and_congr Iff.rfl (hf.trans (hp.trans (and_iff_right ha)))

/-- Adaptive selection of the statement from an arbitrary outer draw. The
fresh law is independent of that draw. There is no sum over candidate statements. -/
theorem hit_adaptive {T Stmt C D Pi R : Type} [Fintype T] {Q1 Q2 : Nat}
    (rho : T → ℚ) (nonneg : ∀ t, 0 ≤ rho t) (total : ∑ t, rho t = 1)
    (sel : T → Stmt) (s : Stmt → CallInputs21 C D) (store : Stmt → Store)
    (publish0 : Publication → Pi)
    (x : (t : T) → ↥(AD57 (s (sel t)) (store (sel t))) → State)
    (d : (t : T) → TwoPhase ↥(AD57 (s (sel t)) (store (sel t))) State
      (Obs62 (s (sel t)) (store (sel t)) publish0) R Q1 Q2)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ) (h : Nat)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu h nu)
    (guard : ∀ t, sourcePublicCheck (s (sel t)).publicInput = true)
    (precheck : ∀ t, publicPrecheck21 (s (sel t)) = true)
    (width : ∀ t (r : Ready) (hs : List Semantic.Q) (i : Nat),
      ((backbone21 (s (sel t))).encodeC2 r hs i).length = 128) :
    (∑ t, rho t * mass (productWeight mu (uniform : (Fin N_call → State) → ℚ))
      (goodHit (s (sel t)) (store (sel t)) publish0 (d t) (x t))) ≤
        hitCharge Q2 h CallLawPivot.K := by
  calc
    _ ≤ ∑ t, rho t * hitCharge Q2 h CallLawPivot.K := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left
        (hit_per_table (s (sel t)) (store (sel t)) publish0 (d t) mu nu h walletKeys
          (guard t) (precheck t) (width t) (x t)) (nonneg t)
    _ = _ := by rw [← Finset.sum_mul, total, one_mul]

#print axioms hit_per_table
#print axioms hit_adaptive
end PTOP.AspisPrivacyCertificate62.ManyHit
