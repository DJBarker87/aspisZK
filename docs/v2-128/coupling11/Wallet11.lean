import Transfer11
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
  (lo hi : SharedLoPoints) (other : Retry5.Output → Wire.Result)
  (user : K → Client I V Npriv Qpriv) (body : K → Body I)
  (plan : K → Atomic.Plan I S) (init : K → S) (U : K → Finset Bytes)
open Coupling.R3.Transfer
local notation "P" => (Nine.inputs D family v)
local notation "A" => (canonical family)
abbrev Tape (U : K → Finset Bytes) := Σ x, MultiRho3.Randomness (U x) Npriv

def fresh := keys.bind fun x => (coins (U x) Npriv).map (Sigma.mk x)

def observe (r : Tape U) : PMF (K × Out I V) :=
  (runWallet (A r.1) (P r.1) lo hi other (clientAt user r.1) [] (U r.1) r.2).map
    fun out => (r.1,out)

omit [Fintype K] in
theorem exactLaw :
    (fresh keys U).bind (observe D family v lo hi other user U) =
      projected keys D family v lo hi other user body plan init U := by
  rw [marginal,fresh,PMF.bind_bind]
  apply congrArg (PMF.bind keys)
  funext x
  rw [PMF.bind_map,PMF.map_bind]
  rfl

-- The test sees the full adaptive client output, including its retained key.
-- Computational bounds are needed only at the induced test on the tape.
theorem wallet (rev : U32ReverseBitsExactSpec) (extra : K → Finset Bytes) :
    ∃ lo hi U, SharedLoPoints.new 1024#usize = .ok (.Ok lo) ∧
      SharedLoPoints.new 256#usize = .ok (.Ok hi) ∧
      (∀ x, extra x ⊆ U x ∧ Covers (U x)) ∧
      (fresh keys U).bind (observe D family v lo hi other user U) =
        projected keys D family v lo hi other user body plan init U ∧
      ∀ (k : K × Out I V → PMF Bool) (real idealKeys : PMF (Tape U)) (prf rng : ℝ),
      let view := observe D family v lo hi other user U
      let test := fun r => (view r).bind k
      advantage test real idealKeys ≤ prf →
      advantage test idealKeys (fresh keys U) ≤ rng →
      advantage k (real.bind view) (simulated keys A user) ≤
        prf + rng + (radius + epsilon keys D family v lo hi other user U) := by
  obtain ⟨a,b,S,ha,hb,cov,cmp,_⟩ :=
    compose keys D family v other user body plan init rev extra
  refine ⟨a,b,S,ha,hb,cov,exactLaw keys D family v a b other user body plan init S,?_⟩
  intro k real idealKeys prf rng view test h₁ h₂
  rw [← exactLaw keys D family v a b other user body plan init S] at cmp
  refine transfer k _ (idealKeys.bind view) _ _ ?_ ?_ cmp
  · simpa only [advantage,PMF.bind_bind] using h₁
  · simpa only [advantage,PMF.bind_bind] using h₂

#print axioms exactLaw
#print axioms wallet
end V2.ComposeCoupled.R3.Nine
