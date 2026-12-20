import Priv.P9.Observation
import Priv.P9.Nodes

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
set_option synthInstance.maxSize 4096

variable {Z View : Type} {a : ℕ} (p : Forest.Derivation.Public)
  (b : Forest.Payload) (frames : Fin 8 → Schedule.Frames)
  (h : Hybrid.Lazy.History Bytes radix a)
  (e : Fin orderF ≃ F)
  (s : Payment.Statement) (D : Geometry M F G) (f : Trial.Family s D)
  (v : ValidTrace (Payment.relation s D))
  (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
  (error : List Reason → Bool → Z) (failure : List Reason → Z)
  (view : ForestTape → Z → PMF View)

local notation "node" => Trial.Domain.node
local notation "d" => Trial.model e node
local notation "c" => Trial.payment s e node D f
local notation "air" => Payment.relation s D
local notation "μ" => uniformOfFintype Trial.Pool
local notation "enc" => (fun rs i k z => PMF.pure (encode rs i k z))
local notation "err" => (fun rs a => PMF.pure (error rs a))
local notation "bad" => (fun rs => PMF.pure (failure rs))

def observe (t : Observer.Bundle) :=
  Observer.observe e node air c v encode error failure 8 t []

attribute [local irreducible] Trial.model Trial.helpers

theorem jointView :
    Close (experiment (Schedule.runView (observe e s D f v encode error failure)
        view p b frames h))
      ((retry μ (Honest.guard d) (simulated (publicData d) enc err) 8 []).bind
        (fun z => (uniformOfFintype ForestTape).bind (fun t => view t z)))
      (Schedule.cost a + (samplingCost + 8*(272*atom radix orderF))) := by
  obtain ⟨L,dirs⟩ := Trial.paymentDirections s e node D f v
  have basis : chance μ (Helpers.singular μ (Trial.helpers e)) ≤ 2 * atom radix orderF := by
    rw [← castAtom]
    exact determinant _ _
  apply Schedule.jointCost
  unfold observe
  rw [Observer.law]
  exact stopped d (trialProjection e node) air c μ Trial.remaining
    (fun i : Trial.Pool => value e 21 i.2) (Helpers.singular μ (Trial.helpers e))
    enc err e bad v basis (Trial.eta e) L dirs

#print axioms jointView
end V2.ZK.Campaign
