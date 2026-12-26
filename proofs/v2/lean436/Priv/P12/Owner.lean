import Priv.P12.Support

noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Deferred Forest
open Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
attribute [local irreducible] gather scope
variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ Sound.F)
  (family : I → PublicPayment) (w : ∀ i, Online.Witness (statement (family i)))

local notation "inputs" => statement ∘ family
def domain (t : Client I V n r) :=
  footprint t ∪ scope (compile e (instantiate (inputs) w (client t)))

theorem projection {A B X : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (f : A → B) (hf : Function.Injective f) (k : (A → Digest) → PMF X) :
    (uniformOfFintype (B → Digest)).bind (fun h => k (h ∘ f)) =
    (uniformOfFintype (A → Digest)).bind k := by
  let e := partition f hf
  rw [split e]
  apply congrArg (PMF.bind _)
  funext x
  have eq (r : rest f → Digest) : e.symm (x,r) ∘ f = x :=
    congrArg Prod.fst (e.apply_symm_apply (x,r))
  simp only [eq,PMF.bind_const]

theorem restrict (R S : Finset Bytes) (g : Game V n r) (ok : scope g ⊆ R) (inc : R ⊆ S) :
    ((uniformOfFintype (Table S)).bind fun x =>
      Secret.real [] g (emptyHistory (Deferred.oracle S start x))) =
    ((uniformOfFintype (Table R)).bind fun x =>
      Secret.real [] g (emptyHistory (Deferred.oracle R start x))) := by
  let f : ↥R → ↥S := fun j => ⟨j.val,inc j.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun j : ↥S => j.val) h)
  let k := fun a => Secret.real [] g (emptyHistory (Deferred.oracle R start a))
  refine Eq.trans ?_ (projection f inj k)
  apply congrArg (PMF.bind _)
  funext x
  refine localReal R g _ _ ⟨rfl,(fun j => Fin.elim0 j),?_⟩ ok
  intro j hj
  change Deferred.oracle S start x j = Deferred.oracle R start (x ∘ f) j
  simp only [Deferred.oracle,start,Option.getD_none,dif_pos (inc hj),dif_pos hj]
  rfl

theorem enlarge (t : Client I V n r) (S : Finset Bytes) (inc : domain e family w t ⊆ S) :
    campaign S e (inputs) w (client t) =
    campaign (domain e family w t) e (inputs) w (client t) := by
  exact restrict _ S (compile e (instantiate (inputs) w (client t)))
    (fun _ h => Finset.mem_union_right _ h) inc

def real (t : Client I V n r) := campaign (domain e family w t) e (inputs) w (client t)
def exposureCost (t : Client I V n r) :=
  extra (domain e family w t) e (inputs) (renderPayment e) w (client t) start

theorem adaptiveView (t : Client I V n r) (q k p : ℕ) (queries : r ≤ q + 1369*k + 2^28*p) :
    Close (real e family w t) (interact e family t start)
      (min 1 (n * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
        exposureCost e family w t)) := by
  rw [← consistent e family (domain e family w t) t start (fun _ h => Finset.mem_union_left _ h)]
  exact adaptive _ e (inputs) (renderPayment e) w (client t) q k p queries

theorem ownerView (t : Client I V (2^20) r)
    (queries : r ≤ 2^96 + 1369*2^20 + 2^28*2^20)
    (safe : exposureCost e family w t ≤ residual) (test : V → PMF Bool) :
    |yes ((real e family w t).bind test) - yes ((interact e family t start).bind test)| ≤ dy 128 := by
  rw [← consistent e family (domain e family w t) t start (fun _ h => Finset.mem_union_left _ h)]
  exact campaignBound e _ family t w queries safe test

theorem projectedView (t : Client I V n r) :
    Close (projectedCampaign (footprint t) e (inputs) (renderPayment e) w (client t) start)
      (interact e family t start) (n * Strict.loss) := by
  rw [← consistent e family (footprint t) t start (fun _ h => h)]
  exact projectedBound e _ family t w

#print axioms domain
#print axioms enlarge
#print axioms real
#print axioms exposureCost
#print axioms adaptiveView
#print axioms ownerView
#print axioms projectedView
end V2.ZK.Campaign.Seeded.Online.Wire
