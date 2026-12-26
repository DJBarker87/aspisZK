import Priv.P8.Computation
import Priv.P8.Allocation
import Priv.P8.Crossings
import Priv.P8.SeedPrivacy

noncomputable section
namespace V2.ZK.Campaign
open PMF Hybrid Hybrid.Lazy Honest V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open Hybrid.Lazy.Observer
open scoped Classical V2.Sound.Concrete
local notation "M" => V2.Sound.M
local notation "F" => V2.Sound.F
local notation "G" => V2.Sound.G
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option autoImplicit false
variable {S View Z : Type} {a q Q : ℕ}
  (h : Hybrid.Lazy.History Bytes radix a)
  (e : Fin orderF ≃ F) (node : V2.Sound.Line₁ → M)
  (s : Payment.Statement) (D : Geometry M F G) (f : Trial.Family s D)
  (v : ValidTrace (Payment.relation s D))
  (encode : List Reason → Trial.Pool → Base M → V F 600 × V F 270 → Z)
  (error : List Reason → Bool → Z) (failure : List Reason → Z)
  (session : Z → Hybrid.Lazy.Session Bytes S View radix remainingSlots q)
  (pg : Program Bytes radix internal)
  (alloc : Labels internal radix ≃ Draw × Labels remainingSlots radix)
  (start : Labels internal radix → S)

local notation "d" => Trial.model e node
local notation "c" => Trial.payment s e node D f
local notation "air" => Payment.relation s D
local notation "μ" => uniformOfFintype Trial.Pool
local notation "enc" => (fun rs i b z => PMF.pure (encode rs i b z))
local notation "err" => (fun rs a => PMF.pure (error rs a))
local notation "bad" => (fun rs => PMF.pure (failure rs))

def paymentCircuit : Circuit Bytes S View Draw Z radix remainingSlots internal q where
  toProgram := pg
  split := alloc
  observe t := Observer.observe e node air c v encode error failure 8 t.1 []
  publicView := session
  start := start

local notation "pc" => paymentCircuit e node s D f v encode error failure session pg alloc start

theorem observeLaw :
    (uniformOfFintype Draw).map (pc).observe =
      digests d (trialProjection e node) air c μ enc err e bad v := by
  rw [← Observer.law e node air c v encode error failure]
  change ((uniformOfFintype Draw).bind fun t => PMF.pure ((pc).observe t)) = _
  rw [Hybrid.Lazy.split (Equiv.refl Draw)]
  simp only [paymentCircuit,Equiv.refl_symm,Equiv.refl_apply,bind_const]
  rfl

theorem paymentContext (budget : a + q ≤ Q+1) (wired : ∀ b, Wiring pc b) :
    Context View Q (experiment (execute h pc)) (simulator h d μ enc err session) := by
  obtain ⟨L,dirs⟩ := Trial.paymentDirections s e node D f v
  exact Context.proof h e node air c v enc err bad session L dirs
    (Nat.sub_le _ _) le_rfl budget pc rfl wired
    (observeLaw e node s D f v encode error failure session pg alloc start)

theorem seedComparison (pub : Forest.Derivation.Public) :
    Close (experiment (fun t : Forest.Derivation.Tape =>
      PrivateDraws.seeded e (publicData d) (trialProjection e node) (Honest.data d air c v)
        enc err bad μ (Honest.guard d) (Forest.Derivation.derive pub h t).1))
      (retry μ (Honest.guard d) (simulated (publicData d) enc err) 8 [])
      ((56 + 80*((a:ℝ)+1))/radix + (samplingCost + 8*(272*atom radix orderF))) := by
  obtain ⟨L,dirs⟩ := Trial.paymentDirections s e node D f v
  exact cachedStopped h pub e node air enc err bad c v L dirs

#print axioms observeLaw
#print axioms paymentContext
#print axioms seedComparison
end V2.ZK.Campaign
