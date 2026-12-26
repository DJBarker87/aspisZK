import Log7
import Priv3.Priv.P14.Match
noncomputable section
namespace V2.Coupling.R3.Publication7
open PMF Sound.RO Sound.RO.Exchange MultiRho3 ZK3 ZK3.Honest ZK3.Hybrid.Lazy
open ZK3.Campaign ZK3.Campaign.Deferred ZK3.Campaign.Seeded ZK3.Campaign.Seeded.Online
open Wire SimSound3
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

open Sound Sound.RO.Exchange.Strict.Run Forest Forest.Derivation.Extended
open Wire.Joint Forest.Derivation.Extended.Schedule
local instance : NeZero (2*N-1) := ⟨by decide⟩
attribute [local irreducible] Online.next time MultiRho3.logOf Online.needed

variable (e : Fin orderF ≃ F) (c : Request) (w : Coins) (H : MultiRho3.Hash)

private theorem unchanged (m : ℕ) (p : Fin m → Event) (l : Log) (j : Event)
    (prev : ∀ k, j ≠ p k) : fill e c w H m p l j = l j := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [Online.fill,ih (Fin.tail p) _ (fun k => prev k.succ),Online.record,Function.update_of_ne (prev 0)]

private theorem atTime (m : ℕ) (p : Fin m → Event) (l : Log)
    (asc : StrictMono (time ∘ p)) (k : Fin m) :
    let out := fill e c w H m p l
    ∃ u : Log, (∀ j, time j < time (p k) → u j = out j) ∧
      out (p k) = (Online.next e c w u (p k)).map (fun b => (b,H b)) := by
  induction m generalizing l with
  | zero => exact k.elim0
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      intro out
      let b := Online.next e c w l (p 0)
      let l' := Online.record l (p 0) b (H (askKey c b))
      have old (j) (h : time j ≤ time (p 0)) : out j = l' j := by
        rw [show out = fill e c w H m (Fin.tail p) l' from (by unfold out; rw [Online.fill])]
        apply unchanged
        intro i eq
        have lt : time (p 0) < time (p i.succ) := asc (Fin.succ_pos i)
        exact (not_le.mpr lt) (by rw [eq] at h; exact h)
      refine ⟨l,fun j hj => ?_,?_⟩
      · have ne : j ≠ p 0 := fun he => (ne_of_lt hj) (congrArg time he)
        rw [old j hj.le,show l' = _ from rfl]
        exact (Function.update_of_ne ne _ _).symm
      rw [old _ le_rfl]
      unfold l' Online.record
      rw [Function.update_self,← show b = Online.next e c w l (p 0) from rfl]
      cases b <;> rfl
    | succ k =>
      rw [Online.fill]
      exact ih (Fin.tail p) _ (fun _ _ lt => asc (Fin.succ_lt_succ_iff.mpr lt)) k

local notation "L" => (MultiRho3.logOf e H c w)
theorem chronological (j : Event) :
    ∃ u : Log, (∀ a, time a < time j → u a = L a) ∧
      L j = (Online.next e c w u j).map (fun b => (b,H b)) := by
  have asc : StrictMono (time ∘ Online.order.symm) := by
    intro a b ab
    simp only [Function.comp_apply,time,Equiv.apply_symm_apply]
    exact ab
  have h := atTime e c w H _ _ (fun _ => none) asc (Online.order j)
  rw [Equiv.symm_apply_apply] at h
  unfold MultiRho3.logOf
  exact h

variable (l : Log) (history : ∀ j, ∃ u : Log, (∀ a, time a < time j → u a = l a) ∧
    l j = (Online.next e c w u j).map (fun b => (b,H b)))
variable (i : Fin 8) (hl : live e w l i) (hv : verdict e l i = .inr (some (challenges (replies l i))))

include history hl hv in
theorem keyTree (t : Fin 3) (v : Vertex) :
    ∃ u : Log, (∀ a, time a < time (treeAt i t v) → u a = l a) ∧
      l (treeAt i t v) = some (treeKey c w u (i,t) v,H (treeKey c w u (i,t) v)) := by
  obtain ⟨u,past,eq⟩ := history (treeAt i t v)
  have ok := stable e w u l (treeAt i t v) past
    ⟨needed_of_won e w l i hl hv (if t = 2 then 200 else 0),fun h => by cases h⟩
  refine ⟨u,past,eq.trans ?_⟩
  unfold treeAt
  rw [Online.next,ite_eq_left (show needed e w u (i,t).1 (if (i,t).2 = 2 then 200 else 0) from ok.1)]
  rfl

include history hl hv in
theorem keyFrame (j : Fin 245) (r : ℕ)
    (op : ∀ s, operation s j.val = .absorb r) :
    ∃ u : Log, (∀ a, time a < time (readAt i j) → u a = l a) ∧
      l (readAt i j) = (transcript e c w u i j).map (fun b => (b,H b)) := by
  obtain ⟨u,past,eq⟩ := history (readAt i j)
  have ok := stable e w u l (readAt i j) past
    ⟨needed_of_won e w l i hl hv j.val,fun _ => by
      change operation (stops e (replies l i)) j.val ≠ .skip
      rw [op]; nofun⟩
  refine ⟨u,past,eq.trans ?_⟩
  unfold readAt
  rw [Online.next,ite_eq_left (show needed e w u i j.val from ok.1)]

#print axioms chronological
#print axioms keyTree
#print axioms keyFrame
end V2.Coupling.R3.Publication7
