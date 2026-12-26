import Aborts
import CopyHelperRefine

noncomputable section
namespace V2.MultiRho
open PMF ZK Sound.RO Sound.RO.Exchange ZK.Hybrid ZK.Hybrid.Lazy
open ZK.Campaign ZK.Campaign.Deferred ZK.Campaign.Seeded ZK.Campaign.Seeded.Online
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

open ProverRefine2 ProverRefine3 Sound Sound.IOP Sound.IOP.Payment
open Aeneas Aeneas.Std AspisV2Prover
open AspisV2Prover.aspis_core.field AspisV2Prover.aspis_core.field.quintic
open AspisV2Prover.aspis_statement.pool_v1.f5w24_copy
open Wire Joint Attempted

/-- Representation of the arguments passed to the two translated helper calls.
This assumption concerns their inputs only. -/
structure HelperInputs (s : Statement) (t : IOP.Witness M) where
  trace : ZK.V M 8250 → Array (alloc.vec.Vec M31) 24#usize
  matchesTrace : ∀ x, TraceStateRefines (trace x) (Payment.base (realTrace t x 0))
  index : U64
  matchesIndex : s.appendIndex = index.val
  encode : F → Quintic
  canonical : ∀ z, CanonF (encode z)
  decodes : ∀ z, absF (encode z) = z

variable {s : Statement} {t : IOP.Witness M}

def helper (a : HelperInputs s t) (x : ZK.V M 8250) (z : F × F) :=
  build_copy_helper_f5w24 (a.trace x) a.index (rustVariantOf s) (a.encode z.1) (a.encode z.2)

def readPair (h₁ h₂ : Array Quintic 1024#usize) (k : Fin 414) : F :=
  if hk : k.val < 207 then
    let r := Payment.readRow (rustActiveRow ⟨k.val,hk⟩)
    absF (h₁.val[r]'(by rw [h₁.property]; exact (Payment.number _).isLt))
  else
    let r := Payment.readRow (rustActiveRow ⟨k.val-207,by omega⟩)
    absF (h₂.val[r]'(by rw [h₂.property]; exact (Payment.number _).isLt))

def translated (a : HelperInputs s t) : ActiveFn := fun x z =>
  let get := Function.invFun (@Aeneas.Std.Result.ok (Array Quintic 1024#usize))
  readPair (get (helper a x z.1)) (get (helper a x z.2))

theorem translatedEq (iter : ArrayIntoIterSpec CopyLink24 133#usize) (a : HelperInputs s t) :
    translated a = rustActOf s t := by
  funext x z
  obtain ⟨h₁,h₂,eq₁,eq₂,_,rows⟩ :=
    build_copy_helper_f5w24_computes_rustActOf iter s t x (a.trace x) (a.matchesTrace x)
      a.index a.matchesIndex _ _ _ _ (a.canonical z.1.1) (a.canonical z.1.2)
        (a.canonical z.2.1) (a.canonical z.2.2)
  simp only [translated,helper,eq₁,eq₂,Function.leftInverse_invFun Aeneas.Std.Result.ok_injective _]
  simp only [a.decodes,Prod.mk.eta] at rows
  funext k
  specialize rows k
  unfold readPair
  by_cases hk : k.val < 207
  · rw [dite_eq_left hk] at rows ⊢
    exact rows
  · rw [dite_eq_right hk] at rows ⊢
    exact rows

theorem translatedPrivacy {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (u : Client I V n r) (law : PMF (Randomness (universeFor traceOrder e family w u) n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p)
    (iter : ArrayIntoIterSpec CopyLink24 133#usize)
    (args : ∀ i, HelperInputs (statement (family i)).statement (coeffWitness (w i).2.1.1))
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (translated (args i)) (w i).2.2.2) :
    ZK.Close (runWith traceOrder e family w u law) (interact e family u start)
      (campaignBound n q k p) := by
  apply runningPrivacy e family w u law entropy q k p budget
  intro i
  rw [← translatedEq iter (args i)]
  exact masked i

theorem ownerSourcePrivacy {I V : Type} {r : ℕ} (e : Fin orderF ≃ F)
    (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))
    (u : Client I V (2^20) r)
    (law : PMF (SourceCoins e family u w)) (entropy : CSPRNGUniform law)
    (actual : SourceCoins e family u w → PMF V) (refines : RefinesUntilFailure e family u w actual)
    (budget : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (iter : ArrayIntoIterSpec CopyLink24 133#usize)
    (args : ∀ i, HelperInputs (statement (family i)).statement (coeffWitness (w i).2.1.1))
    (masked : ∀ i, IsRealMasked e (statement (family i)) (coeffWitness (w i).2.1.1)
      (translated (args i)) (w i).2.2.2) :
    ZK.Close (law.bind actual) (interact e family u start) (620901 / 10^45) ∧
      (620901 / 10^45 : ℝ) < dy 130 := by
  constructor
  · refine (sourcePrivacy e family u w law entropy actual refines _ _ _ budget ?_).mono
      owner_campaignBound_enclosure.2.le
    intro i
    rw [← translatedEq iter (args i)]
    exact masked i
  · norm_num [dy]

#print axioms ownerSourcePrivacy
#print axioms translatedEq
#print axioms translatedPrivacy
end V2.MultiRho
