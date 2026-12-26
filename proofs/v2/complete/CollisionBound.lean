import ScopeSkel

/-!
# Collision bound for the honest log (`CollisionBound`)

`path_collision_bound`: over a uniform table and uniform seed, the probability that the published
paths of the model outcome of one payment contain two entries with distinct keys and equal values is
at most the real-to-fresh privacy loss `seedCost nMax 0 0 0` plus the adaptive birthday bound
`13048 * 13047 / 2 / 2^256` of `fill_birthday`.
-/

noncomputable section
namespace V2.Complete

open Aeneas Aeneas.Std
open PMF V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.ZK3 V2.ZK3.Honest V2.ZK3.Hybrid V2.ZK3.Hybrid.Lazy
open V2.ZK3.Campaign V2.ZK3.Campaign.Deferred V2.ZK3.Campaign.Seeded V2.ZK3.Campaign.Seeded.Online
open V2.ZK3.Campaign.Seeded.Online.Wire V2.MultiRho3
open V2.ZK3.Hybrid.Lazy.Forest.Derivation.Extended.Schedule
open V2.Coupling V2.Coupling.Twelve V2.Coupling.Fourteen V2.Coupling.Fourteen.Adaptive
open scoped Classical V2.Sound.Concrete

set_option autoImplicit false
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
attribute [local irreducible] gather

/-- Collision among the disclosed entries of a published outcome. -/
def PathCollision : Outcome → Prop
  | .published _ _ p => LogCollision p
  | _ => False

theorem pathCollision_finish (e : Fin orderF ≃ Sound.F) (w : Coins) (l : Log)
    (h : PathCollision (finish e w l)) : LogCollision l := by
  unfold finish at h
  split_ifs at h with h1 h2 h3
  · unfold conclude at h
    split at h
    · exact h.elim
    · rename_i s hs
      obtain ⟨j, j', k, k', v, e1, e2, hne⟩ := h
      simp only [release] at e1 e2
      split_ifs at e1 e2 <;> first | exact ⟨j, j', k, k', v, e1, e2, hne⟩ | simp at e1 e2
  · exact h.elim
  · exact h.elim
  · exact h.elim

/-- Calls that repeat the payment `m` times and return `b`. -/
def restCalls (c : Request) (b : Bool) : (m : ℕ) → Calls Bool m 0
  | 0 => .done (PMF.pure b)
  | m + 1 => .pay c (fun _ => restCalls c b m)

def flagCalls (c : Request) : Calls Bool nMax 0 :=
  .pay c (fun y => restCalls c (decide (PathCollision y)) (nMax - 1))

theorem executeWith_rest (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (H : Hash) (c : Request) (b : Bool) :
    ∀ (m : ℕ) (x : Fin m → Digest), executeWith π e H (restCalls c b m) x = PMF.pure b
  | 0, _ => rfl
  | m + 1, x => by
    show executeWith π e H (restCalls c b m) (Fin.tail x) = _
    exact executeWith_rest π e H c b m _

theorem independent_rest (e : Fin orderF ≃ Sound.F) (H : Hash) (c : Request) (b : Bool) :
    ∀ (m : ℕ), independent e H (restCalls c b m) = PMF.pure b
  | 0 => rfl
  | m + 1 => by
    show (uniformOfFintype AllWords).bind (fun y => independent e H (restCalls c b m)) = _
    rw [independent_rest e H c b m, PMF.bind_const]

theorem reorderCalls {V : Type} {n r : ℕ} (π : Equiv.Perm Observer.Expansion)
    (e : Fin orderF ≃ Sound.F) (tc : Calls V n r) (U : Finset Bytes)
    (sub : scope (compileWith π e tc) ⊆ U) (law : PMF (Randomness U n))
    (entropy : CSPRNGUniform law) (q k p : ℕ) (budget : r ≤ q + 1369*k + 2^28*p) :
    ZK3.Close (law.bind fun z => executeWith π e (Deferred.oracle U start z.1) tc z.2)
      ((uniformOfFintype (Table U)).bind fun u => independent e (Deferred.oracle U start u) tc)
      (seedCost n q k p) := by
  have eq := shared U (compileWith π e tc) sub (a := 0) Fin.elim0 start (by intro l; simp [start,Seen])
  simp only [fixedWith] at eq
  rw [entropy]
  simp only [PMF.bind_bind,PMF.pure_bind]
  rw [eq]
  apply Secret.mix
  intro u
  have size : 0 + Online.charge n r + (n-1)*internal ≤ Seeded.Strict.limit n q k p := by
    unfold Online.charge Seeded.Strict.limit
    rw [Online.count.1]
    unfold internal
    omega
  have z := Secret.erase [] (compileWith π e tc)
    (Seeded.emptyHistory (Deferred.oracle U start u)) _ size
  rw [countGroups,idealWith,independentEq] at z
  exact z

theorem exists_emit (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    (p : Forest.Derivation.Public) (d : Digest) (y : AllWords) :
    ∃ w, (reordered π e p d).emit w = coinsAt e y := by
  have h1 : coinsAt e y ∈ (freshCoins e).support := by
    rw [← drawLaw e p d]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, by
      rw [PMF.mem_support_iff, uniformOfFintype_apply]
      exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _), rfl⟩
  rw [← reorderedLaw π e p d] at h1
  obtain ⟨w, _, hw⟩ := (PMF.mem_support_map_iff _ _ _).mp h1
  exact ⟨w, hw⟩

theorem scope_issue_sub_compile (π : Equiv.Perm Observer.Expansion) (e : Fin orderF ≃ Sound.F)
    {V : Type} {n r : ℕ} (c : Request) (t : Outcome → Calls V n r) (u : Digest) (w : AllWords) :
    scope (Online.issue e ((reordered π e c.publicInput u).emit w) c fun y => compileWith π e (t y)) ⊆
      scope (compileWith π e (.pay c t)) := by
  conv_rhs => unfold compileWith
  rw [scope_mpr]
  rotate_left
  · exact Online.single n r
  rw [scope_ask_eq]
  intro x hx
  refine Finset.mem_insert_of_mem ((mem_gather' _ x).mpr ⟨u, ?_⟩)
  rw [scope_pay_eq]
  exact (mem_gather' _ x).mpr ⟨w, Finset.mem_union_right _ hx⟩

end V2.Complete
