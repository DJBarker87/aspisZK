import Priv.P7.Privacy

noncomputable section
namespace V2.ZK.Hybrid.Lazy
open PMF Honest V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange Forest.Derivation
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option maxRecDepth 2048
set_option autoImplicit false
variable {Z : Type} {a : ℕ} (h : History Bytes radix a) (pub : Forest.Derivation.Public)
  (e : Fin orderF ≃ F) (node : V2.Sound.Line₁ → M)
local notation "draw" => Trial.model e node
local notation "μ" => uniformOfFintype Trial.Pool
variable (air : Relation M F)
  (encode : List Reason → Trial.Pool → Decode M F Z) (error : List Reason → Bool → PMF Z)
  (failure : List Reason → PMF Z)

attribute [local irreducible] Trial.model Trial.helpers

theorem cachedStopped (c : Computation (Trial.model e node) air) (v : ValidTrace air)
    (L : V M 8250 → Trial.Rest → Module.End F (V F 270))
    (dirs : ∀ x (i : Trial.Pool), (draw i).ready → ¬Helpers.singular μ (Trial.helpers e) i →
      Directions draw air c v i x (value e 21 i.2) (L x (Trial.remaining i))) :
    Close (experiment (fun t : Forest.Derivation.Tape =>
      PrivateDraws.seeded e (publicData draw) (trialProjection e node) (Honest.data draw air c v)
        encode error failure μ (Honest.guard draw) (derive pub h t).1))
      (retry μ (Honest.guard draw) (simulated (publicData draw) encode error) 8 [])
      ((56 + 80*((a:ℝ)+1))/radix + (samplingCost + 8*(272*atom radix orderF))) := by
  have basis : chance μ (Helpers.singular μ (Trial.helpers e)) ≤ 2 * atom radix orderF := by
    rw [← castAtom]
    exact determinant _ _
  have law := stopped draw (trialProjection e node) air c μ Trial.remaining (fun i : Trial.Pool => value e 21 i.2)
    (Helpers.singular μ (Trial.helpers e)) encode error e failure v basis (Trial.eta e) L dirs
  exact (cached h pub _).trans law

#print axioms cachedStopped
end V2.ZK.Hybrid.Lazy
