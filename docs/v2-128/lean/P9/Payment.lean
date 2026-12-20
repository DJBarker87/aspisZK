import P9.Stopped

noncomputable section
namespace V2.ZK.Campaign
open PMF Hybrid Hybrid.Lazy Honest Sound.IOP Sound.RO Sound.RO.Exchange
open Forest.Derivation.Extended
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option autoImplicit false
set_option maxRecDepth 2048

variable {Z View : Type} {a : ℕ} (p : Forest.Derivation.Public)
  (b : Forest.Payload) (h : Hybrid.Lazy.History Bytes radix a)
  (e : Fin orderF ≃ F) (node : Sound.Line₁ → M)
  (s : Payment.Statement) (D : Geometry M F G) (f : Trial.Family s D)
  (v : ValidTrace (Payment.relation s D))
  (encode : List Reason → Trial.Pool → Decode M F Z)
  (error : List Reason → Bool → PMF Z) (failure : List Reason → PMF Z)
  (obs : ForestTape → Z → PMF View)

local notation "d" => Trial.model e node
local notation "c" => Trial.payment s e node D f
local notation "air" => Payment.relation s D
local notation "μ" => uniformOfFintype Trial.Pool

attribute [local irreducible] Trial.model Trial.helpers

theorem paymentForest :
    Close (experiment (seeded p b h (PrivateDraws.seeded e (publicData d)
      (trialProjection e node) (Honest.data d air c v) encode error failure μ (Honest.guard d)) obs))
      ((retry μ (Honest.guard d) (simulated (publicData d) encode error) 8 []).bind
        (fun z => (uniformOfFintype ForestTape).bind (fun y => obs y z)))
      ((m : ℝ) * (m + ((a : ℝ)+1)) / radix + (samplingCost + 8*(272*atom radix orderF))) := by
  obtain ⟨L,dirs⟩ := Trial.paymentDirections s e node D f v
  have basis : chance μ (Helpers.singular μ (Trial.helpers e)) ≤ 2 * atom radix orderF := by
    rw [← castAtom]
    exact determinant _ _
  exact compareStopped p b h _ obs (stopped d (trialProjection e node) air c μ
    Trial.remaining (fun i : Trial.Pool => value e 21 i.2) (Helpers.singular μ (Trial.helpers e))
    encode error e failure v basis (Trial.eta e) L dirs)

#print axioms paymentForest
end V2.ZK.Campaign
