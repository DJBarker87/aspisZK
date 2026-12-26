import Priv.P7.Sampling
import P7.Points

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP V2.Sound.RO LinearMap
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩

set_option maxRecDepth 2048
set_option autoImplicit false
variable {m n a q Q : ℕ} {B K S Z View : Type} [Fintype B] [Nonempty B]
  (h : History K radix a)
  (e : Fin orderF ≃ F) (node : V2.Sound.Line₁ → M)
local notation "draw" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool
variable (air : Relation M F)
  (encode : List Reason → Trial.Pool → Decode M F Z) (error : List Reason → Bool → PMF Z)
  (failure : List Reason → PMF Z)
  (s : Z → Session K S View radix n q)

attribute [local irreducible] Trial.model Trial.helpers digests

theorem stoppedPrivacy (c : Computation (Trial.model e node) air) (v : ValidTrace air)
    (L : V M 8250 → Trial.Rest → Module.End F (V F 270))
    (dirs : ∀ x (i : Trial.Pool), (draw i).ready → ¬Helpers.singular μ (Trial.helpers e) i →
      Directions draw air c v i x (value e 21 i.2) (L x (Trial.remaining i)))
    (hn : n ≤ m) (hm : m ≤ internal) (budget : a + q ≤ Q+1)
    (prover : Circuit K S View B Z radix n m q)
    (shared : prover.publicView = s) (d : ∀ b, Wiring prover b)
    (observe : (uniformOfFintype B).map prover.observe =
      digests draw (trialProjection e node) air c μ encode error e failure v) :
    Close (experiment (execute h prover)) (simulator h draw μ encode error s)
      (min 1 (charge Q radix orderF)) := by
  have basis : chance μ (Helpers.singular μ (Trial.helpers e)) ≤ 2 * atom radix orderF := by
    rw [← castAtom]
    exact determinant _ _
  have law := stopped draw (trialProjection e node) air c μ Trial.remaining (fun i : Trial.Pool => value e 21 i.2)
    (Helpers.singular μ (Trial.helpers e)) encode error e failure v basis (Trial.eta e) L dirs
  have cmp := coupled h prover d
  rw [shared,observe] at cmp
  have total := cmp.trans (post law (applyPublic h s))
  have size := counts hn hm budget
  rw [Nat.cast_zero,add_zero] at size
  have upper : (cost n m a q : ℝ) / radix ≤ oracle Q radix :=
    div_le_div_of_nonneg_right size (by positivity)
  have result : Close (experiment (execute h prover)) (simulator h draw μ encode error s)
      (charge Q radix orderF) := by
    apply total.mono
    unfold charge samplingCost
    rw [← add_assoc,← add_assoc]
    exact add_le_add (add_le_add (add_le_add upper le_rfl) le_rfl) le_rfl
  exact fun test => le_min (Close.one _ _ test) (result test)

#print axioms stoppedPrivacy
end V2.ZK.Hybrid.Lazy
