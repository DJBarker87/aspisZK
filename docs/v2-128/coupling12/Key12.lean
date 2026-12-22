import Wallet11

noncomputable section
namespace V2.ComposeCoupled.R3.Nine
open Coupling Coupling.R3 Cost2 Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Hybrid.Lazy ZK3.Honest
open ZK3.Campaign ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online Wire
open AspisV2Prover f5w24_prover ProverRefine4
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000

variable {K I V S : Type} [Fintype K] (keys : PMF K)
  (D : Sound.IOP.Geometry Sound.M Sound.F Sound.G)
  (family : K → I → PublicPayment)
  (v : ∀ x j, Builder.Valid (family x j) D)
  (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (body : K → Body I)
  (plan : K → Atomic.Plan I S) (init : K → S)
local notation "A" => (canonical family)

theorem sameKey (rev : U32ReverseBitsExactSpec) (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x)) ∧
      ∀ law : ∀ x, PMF (MultiRho3.Randomness (U x) Npriv),
      (∀ x, CSPRNGUniform (law x)) →
      let tape := keys.bind fun x => (law x).map (Sigma.mk x)
      let actualView := tape.bind (observe D family v lo hi other user U)
      actualView = projected keys D family v lo hi other user body plan init U ∧
      Close actualView (simulated keys A user)
        (radius + epsilon keys D family v lo hi other user U) := by
  obtain ⟨a,b,S,ha,hb,cov,cmp,_⟩ :=
    compose keys D family v other user body plan init rev extra
  refine ⟨a,b,S,ha,hb,cov,fun law entropy => ?_⟩
  have eq : law = fun x => coins (S x) Npriv := funext entropy
  subst law
  have h := exactLaw keys D family v a b other user body plan init S
  exact ⟨h,h.symm ▸ cmp⟩

#print axioms sameKey
end V2.ComposeCoupled.R3.Nine
