import Priv.P13.Disclosure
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

local instance : NeZero (2*N-1) := ⟨by decide⟩

abbrev Inactive := Fin 1572864
def padLeaf (j : Inactive) : Leaf := ⟨524288+j.val, by unfold N; omega⟩
def saltSlot (i : Fin 8) (j : Inactive) := treeSlot ((i,2),.inl (padLeaf j))
def top (i : Fin 8) : Event := .inl ((i,2),0)
def bottom (i : Fin 8) (j : Inactive) : Event := .inl ((i,2),vertex (.inl (padLeaf j)))
theorem saltInj (i : Fin 8) : Function.Injective (saltSlot i) := by
  intro j k eq
  simp only [saltSlot,treeSlot,Schedule.prior,out,Equiv.apply_eq_iff_eq,Sum.inl.injEq,Sum.inr.injEq,
    Prod.mk.injEq,padLeaf,Fin.mk.injEq] at eq
  exact Fin.ext (Nat.add_left_cancel eq.2)

theorem times (i : Fin 8) (j : Inactive) :
    order (bottom i j) < order (top i) := by
  change (2*widthTree+200+(widthTree-1-(N-1+(padLeaf j).val))) + widthAttempt*i.val <
    2*widthTree+200+(widthTree-1-0) + widthAttempt*i.val
  unfold widthAttempt widthTree N padLeaf
  simp only
  omega

theorem noRead (i : Fin 8) (j : Inactive) (a : Fin 8) (b : Fin 245)
    (lo : order (bottom i j) ≤ order (.inr (a,b)))
    (hi : order (.inr (a,b)) ≤ order (top i)) : False := by
  let t := (if b.val < 13 then 1 else if b.val < 200 then 2 else 3)*widthTree+b.val
  change 2*widthTree+200+(widthTree-1-(N-1+(padLeaf j).val)) + widthAttempt*i.val ≤
    t + widthAttempt*a.val at lo
  change t + widthAttempt*a.val ≤ 2*widthTree+200+(widthTree-1-0) + widthAttempt*i.val at hi
  simp only [t,widthAttempt,widthTree,padLeaf,N] at lo hi
  split_ifs at lo hi <;> omega

variable (R : Finset Bytes) (e : Fin orderF ≃ F) (c : Request) (w : Coins)
    (i : Fin 8) (j : Inactive)
def parked := blank (w.salt (i,2) (padLeaf j))

theorem paddingKey (l : Log) (ok : needed e w l i 200) :
    next e c w l (bottom i j) = some (parked w i j) := by
  have z : leafBytes c.arithmetic (w.expansion i) (replies l i) (i,2) (padLeaf j) =
      fun _ => 0 := funext (inactive _ _ _ i _ (by unfold N padLeaf; simp))
  rw [bottom,next,if_pos (show needed e w l i (if (2 : Fin 3) = 2 then 200 else 0) by
    simpa using ok)]
  rw [treeKey,Equiv.symm_apply_apply]
  simp only [z,List.ofFn_const]
  rfl

theorem fixed (l : Log) (u : Option Bytes) (v : Digest) (t : Tree) (b : Vertex) :
    needed e w (record l (.inl (t,b)) u v) i 200 ↔ needed e w l i 200 := by
  have same : replies (record l (.inl (t,b)) u v) = replies l := by
    funext a k
    rw [replies,answer,record,Function.update_of_ne (by simp)]
    rfl
  simp only [needed,live,verdict,same]

attribute [local irreducible] next needed
theorem absentBefore (m : ℕ) (p : Fin m → Event) (l : Log) (h : Store) (y : Labels m radix)
    (miss : (replaySlots R e c w m p l h y).2 (parked w i j) = none) :
    h (parked w i j) = none := by
  induction m generalizing l h with
  | zero => exact miss
  | succ m ih =>
    rw [replaySlots] at miss
    have a := ih _ _ _ _ miss
    split at a
    · rw [save,Function.update_apply] at a
      split at a
      · contradiction
      · exact a
    · exact a

#print axioms saltInj
#print axioms times
#print axioms noRead
#print axioms paddingKey
#print axioms fixed
#print axioms absentBefore
end V2.ZK.Campaign.Seeded.Online.Wire
