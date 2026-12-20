import rev.RevFormat
import Layers
import Merge

namespace V2.Refine.Rev
open Aeneas Aeneas.Std AspisV2
open AspisV2.aspis_r1_cost_probe aspis_core.field.quintic aspis_core.field.decic
open f5w24_one_tx f5w24_verify f5w24_format aspis_statement.pool_v1.f5w24_types
open V2.Sound V2.Sound.IOP V2.Sound.RO V2.Sound.RO.Exchange
open V2.Sound.RO.Exchange.Strict V2.Sound.RO.Exchange.Strict.Sequential
open V2.Sound.RO.Exchange.Strict.Run V2.Sound.Geom
open V2.Refine V2.Refine.OnlineProof
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem alone_later {x : Cell} {xs : List Cell} (ord : Sorted (x::xs))
    (a : Alone x xs) : Later x.key.val xs := by
  cases xs with
  | nil => simp [Later]
  | cons y ys =>
    have ne : y.key.val/2 ≠ x.key.val/2 := by
      intro e
      apply a y ys rfl
      exact UScalar.val_eq_imp _ _ (by rw [parent_val,parent_val,e])
    have lt := (List.pairwise_cons.mp ord).1 y (by simp)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    have := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 z hz
    omega

private theorem join_side (f : Layer) (i : U32) :
    joins f (parent i).val = sideKey i (f i.val) (f (sibling i.val)) := by
  rw [joins,parent_val,sideKey,sibling]
  split
  · rw [show 2*(i.val/2)+1 = i.val+1 by omega, show 2*(i.val/2) = i.val by omega]
  · rw [show 2*(i.val/2) = i.val-1 by omega, show i.val-1+1 = i.val by omega]

/-- Each hop consumes the first missing sibling exactly when the two children
do not both occur in the ordered frontier. -/
private theorem hop_read {nodes : Slots} {x : Cell} {xs ys : List Cell}
    {k l : ℕ} {a c : Bytes} (hop : Hop nodes x k xs ys l a c) (ord : Sorted (x::xs))
    (b : Bool) (f : Layer) (fit : FitsLayer (x::xs) b f) (tail : Bytes)
    (read : (slotBytes nodes b).drop k = gapsAt (x::xs) f ++ tail) :
    FitsLayer ys b f ∧ (slotBytes nodes b).drop l = gapsAt ys f ++ tail ∧
    (if b then c else a) = joins f (parent x.key).val := by
  have later := (hop_order hop ord).2.1
  have fx := fit x List.mem_cons_self
  rw [join_side,fx]
  cases hop with
  | @both y ys eq =>
    obtain ⟨ev,_,e⟩ := paired_keys _ _ ((List.pairwise_cons.mp ord).1 y (by simp)) eq
    have pair : y.key.val = sibling x.key.val := by rw [sibling,ite_eq_left ev,e]
    rw [gapsAt,gaps_two x y ys later pair] at read
    refine ⟨fun z hz => fit z (by simp [hz]),read,?_⟩
    rw [← pair,fit y (by simp),sideKey,ite_eq_left ev]
    cases b <;> rfl
  | @single xs u v _ _ left right =>
    rw [slot_chunk (nodes := nodes) left right b,gapsAt,gaps_one x xs later,
      List.flatMap_cons,List.append_assoc] at read
    have eq := congrArg (List.take 32) read
    rw [List.take_left' (octets_size _),List.take_left' (octets_size _)] at eq
    have key := octets_injective eq
    rw [eq,List.append_cancel_left_eq] at read
    refine ⟨fun z hz => fit z (by simp [hz]),read,?_⟩
    rw [← key]
    cases b <;> rfl

theorem sweep_read {H : Bytes → Block} {d : Bool} {nodes : Slots}
    {xs : List Cell} {k : ℕ} {ks : List Bytes} {r : Answer}
    (run : Sweep H d nodes xs k ks r) (ord : Sorted xs)
    (b : Bool) (f : Layer) (fit : FitsLayer xs b f) (tail : Bytes)
    (read : (slotBytes nodes b).drop k = gapsAt xs f ++ tail)
    (safe : Safe nodes) :
    ∃ ys l, r = some (ys,l) ∧ (slotBytes nodes b).drop l = tail ∧
      ∀ y ∈ ys, lane y b = value (H (joins f y.key.val)) := by
  induction run with
  | finish =>
    exact ⟨[],_,rfl,by simpa [gapsAt,gaps,positions,absent] using read,by simp⟩
  | @short x xs k alone lt =>
    rw [gapsAt,gaps_one x xs (alone_later ord alone),List.flatMap_cons] at read
    have len := congrArg List.length read
    rw [List.length_drop,List.length_append,List.length_append,octets_size] at len
    have size : (slotBytes nodes b).length = nodes.1.val.length := by
      cases b <;> simp [slotBytes,bytes_length,safe.1]
    omega
  | @step x xs ys k l a c keys r hop _ ih =>
    obtain ⟨fit',read',eq⟩ := hop_read hop ord b f fit tail read
    obtain ⟨zs,m,e,rest,out⟩ := ih (hop_order hop ord).1 fit' read'
    subst r
    refine ⟨up H x a c :: zs,m,rfl,rest,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp only [up,← eq]
      cases b <;> rfl
    exact out y hy

theorem traverse_read {H : Bytes → Block} {d : Bool} {nodes : Slots}
    {xs : List Cell} {k depth : ℕ} {ks : List Bytes} {r : Answer}
    (run : Traverse H d nodes depth xs k ks r) (ord : Sorted xs)
    (b : Bool) (u : Locations) (a : Layers) (n : ℕ)
    (pos : positions xs = active u n) (fit : FitsLayer xs b (a n)) (tail : Bytes)
    (read : (slotBytes nodes b).drop k = (List.range' n depth).flatMap (required u a) ++ tail)
    (safe : Safe nodes)
    (parents : ∀ j, n ≤ j → j < n+depth → ∀ i ∈ active u (j+1),
      a (j+1) i = value (H (joins (a j) i))) :
    ∃ ys l, r = some (ys,l) ∧ (slotBytes nodes b).drop l = tail ∧ FitsLayer ys b (a (n+depth)) := by
  induction run generalizing n with
  | endTree => exact ⟨_,_,rfl,by simpa using read,fit⟩
  | @short _ xs _ _ step =>
    rw [List.range'_succ,List.flatMap_cons,List.append_assoc,
      show required u a n = gapsAt xs (a n) by simp [required,gapsAt,gaps,pos]] at read
    obtain ⟨_,_,bad,_⟩ := sweep_read step ord b _ fit _ read safe
    contradiction
  | @next m xs k ks ys l ts r step _ ih =>
    rw [List.range'_succ,List.flatMap_cons,List.append_assoc,
      show required u a n = gapsAt xs (a n) by simp [required,gapsAt,gaps,pos]] at read
    obtain ⟨zs,o,e,rest,out⟩ := sweep_read step ord b _ fit _ read safe
    cases e
    have next := active_next step ord u n pos
    have good : FitsLayer ys b (a (n+1)) := by
      intro y hy
      rw [out y hy,parents n le_rfl (by omega) y.key.val (by
        rw [← next,member_key]; exact ⟨y,hy,rfl⟩)]
    rw [show n+(m+1) = n+1+m by omega]
    exact ih (sweep_order step ord _ _ rfl).1 _ next good rest
      (fun j lo hi => parents j (by omega) (by omega))

#print axioms sweep_read
#print axioms traverse_read
end
end V2.Refine.Rev
