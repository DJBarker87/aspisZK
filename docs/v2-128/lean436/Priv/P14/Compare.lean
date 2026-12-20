import Priv.P14.View
noncomputable section
namespace V2.ZK.Campaign.Seeded.Online.Wire
open PMF Sound Sound.RO Sound.RO.Exchange Hybrid Hybrid.Lazy Forest Honest Deferred
open Forest.Derivation.Extended Forest.Derivation.Extended.Schedule
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 512
set_option maxHeartbeats 600000
namespace Joint
open Sound.RO.Exchange.Strict.Sequential
local instance : NeZero orderF := ⟨Fintype.card_ne_zero⟩


variable {I V : Type} {n r : ℕ} (e : Fin orderF ≃ F)
  (family : I → PublicPayment) (w : ∀ i, Witness (statement (family i)))
local notation "inputs" => (statement ∘ family)
local notation "μ" => uniformOfFintype (CoinsFor n r)
def transcript (t : Client I V n r) (ideal : Bool) :=
  view (domain e family w t) e (inputs) w ideal t start

def disagreement (t : Client I V n r) (π : Equiv.Perm (CoinsFor n r)) (x : CoinsFor n r) :=
  transcript e family w t false x ≠ transcript e family w t true (π x)

theorem compareViews (t : Client I V n r) (π : Equiv.Perm (CoinsFor n r)) :
    let R := domain e family w t
    Close (execute R e (inputs) w false t start) (execute R e (inputs) w true t start)
      (chance μ (disagreement e family w t π)) := by
  intro R
  let A := transcript e family w t false
  let B := transcript e family w t true
  have eq := reindex π (B ∘ π) B (fun _ => rfl)
  have cmp : Close ((μ).map A) ((μ).map B) (chance μ (disagreement e family w t π)) := by
    rw [← eq,PMF.map,PMF.map]
    apply mixture
    intro x
    split
    · exact Close.one _ _
    next ok =>
      have same : A x = B (π x) := not_not.mp ok
      simp only [Function.comp_apply,same]
      exact Close.same _
  have last := post cmp (output t)
  rw [PMF.bind_map,PMF.bind_map] at last
  exact last

theorem observable (t : Client I V n r) (q k p : ℕ) (queries : r ≤ q + 1369*k + 2^28*p)
    (π : Equiv.Perm (CoinsFor n r)) :
    Close (real e family w t) (interact e family t start)
      (min 1 (n * (Secret.cost internal 200 (Strict.limit n q k p) radix + Strict.loss) +
        chance μ (disagreement e family w t π))) := by
  let R := domain e family w t
  let g := instantiate (inputs) w (client t)
  have left := Online.many e (uniformOfFintype (Table R)) (fun _ => g)
    (Deferred.oracle R start) q k p queries
  have mid := compareViews e family w t π
  dsimp only at mid
  rw [← onlineLaw,← idealLaw] at mid
  have right := projectedPrivacy R e (inputs) (renderPayment e) w (client t) start
  rw [← consistent e family R t start (fun _ h => Finset.mem_union_left _ h)]
  have cmp := (left.trans mid).trans right
  intro test
  apply le_min (Close.one _ _ test)
  exact (cmp test).trans_eq (by ring)

/-- A discarded fresh oracle answer may be used when the key is queried.
The two executions then give exactly the same observable reply. -/
theorem deferredKey {A : Type} (R : Finset Bytes) (h : Store) (k : Bytes)
    (f : (Bytes → Digest) → PMF A) :
    ((uniformOfFintype Digest).bind fun d =>
      (uniformOfFintype (Table R)).bind fun t => f (Deferred.oracle R (save R h k d) t)) =
    ((uniformOfFintype (Table R)).bind fun t => f (Deferred.oracle R h t)) :=
  (Deferred.read R h k (fun _ => f)).symm

end Joint
end V2.ZK.Campaign.Seeded.Online.Wire
