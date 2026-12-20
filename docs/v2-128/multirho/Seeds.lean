import Shared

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

open Forest Forest.Derivation Forest.Derivation.Extended
variable (e : Fin orderF ≃ Sound.F) (H : Hash) (p : Public) (d s : Digest)

/-- The attempt seed and the nine private digests depending on it. -/
def attemptSeed (i : Fin 8) :=
  if i = 0 then s else H (Derivation.retry ++ octets s ++ [i.val.toUInt8])

def row (i : Fin 8) (j : Fin 10) : Digest :=
  let a := attemptSeed H s i
  let n := H (fixture p nonce a)
  let z := H (fixture p secret a)
  let u : Inputs := ⟨fun _ => 0,fun _ => n,fun _ => z,d,p.fingerprints⟩
  let x := H (pre ++ List.ofFn p.bytes ++ [2] ++ context u i)
  let b := H (bindDomain ++ octets x ++ (context u i ++ descriptor))
  let v := {u with binding := fun _ => b}
  let m := H (master v i)
  match j.val with
  | 0 => a
  | 1 => n
  | 2 => H (fixture p entropy a)
  | 3 => z
  | 4 => x
  | 5 => b
  | 6 => m
  | _ => H (seed v m (tree (i,j)))

def oldTape : Derivation.Tape := fun k =>
  row H p d s (Derivation.order.symm k).1 (Derivation.order.symm k).2

theorem rowAt (i : Fin 8) (j : Fin 10) :
    oldTape H p d s (Derivation.order (i,j)) = row H p d s i j := by
  rw [oldTape,Equiv.symm_apply_apply]

theorem rowLaw (i : Fin 8) (j : Fin 10) :
    row H p d s i j =
      ((Derivation.request p d (oldTape H p d s) (i,j)).map H).getD s := by
  have zero : oldTape H p d s 0 = s := by
    change oldTape H p d s (Derivation.order (0,0)) = s
    rw [rowAt]
    rfl
  fin_cases j
  · by_cases hi : i = 0 <;> simp [Derivation.request,row,attemptSeed,hi,zero]
  all_goals
    simp only [Derivation.request,seed,context,master,values,rowAt,Option.map_some,Option.getD_some]
    rfl

def tagWord (u : Extra) := H (extra p d (oldTape H p d s) u)

def expandSeed (u : Seeds) :=
  let x := row H p d s u.1
  let ctx := context (values p d (oldTape H p d s)) u.1
  H (if u.2.val < 2 then seedDomain u.2 ++ octets (x 4) ++ ctx ++ octets (x 2)
     else seedDomain u.2 ++ octets (tagWord H p d s (u.1,1)) ++ ctx)

def expansionWord (u : BlocksAt) :=
  let src := match u.2 with
    | .inl _ => expandSeed H p d s (u.1,0)
    | .inr (.inl _) => tagWord H p d s (u.1,0)
    | .inr (.inr j) => expandSeed H p d s (u.1,col j.1)
  H (blockPrefix u.2 ++ octets src ++ suffix u.2)

def saltWord (t : Forest.Tree) (j : Leaf) :=
  H (octets (oldTape H p d s (treeIndex t)) ++ le32 j)

def fromSeed : Coins where
  expansion i j := expansionWord H p d s (i,j)
  ok i :=
    let x := row H p d s i
    if (x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 3 ≠ 0 ∧ usable e (fun j => expansionWord H p d s (i,j))) then true else false
  salt := saltWord H p d s

def rootSlot := Schedule.prior (old 0)

variable (w : AllWords)
local notation "B" => (Online.draw e p d)
local notation "Y" => direct (Secret.Batch.toProgram (Online.draw e p d)) H w internal

theorem oldInput (y : AllWords) (i : Fin 80) :
    (B).input (Schedule.prior (old i)) y =
      Derivation.request p d (y ∘ Schedule.prior ∘ old) (Derivation.order.symm i) := by
  have ne : ¬ savedSlot (Schedule.prior (old i)) := by
    simp [savedSlot,treeSlot,Schedule.prior,out,old,hashAt]
  simp only [Online.draw,batch,privatePart,ite_eq_right ne]
  simp only [Schedule.program,Schedule.prior,
    Equiv.symm_apply_apply,Schedule.input,circuit]
  change Extended.read _ _ _ _ (clock.symm (clock (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem oldEq : Y ∘ Schedule.prior ∘ old = oldTape H p d (w rootSlot) := by
  funext k
  induction k using WellFounded.induction (wellFounded_lt (α := Fin 80)) with
  | h k ih =>
    have v := directEq (Online.draw e p d).toProgram H w (Schedule.prior (old k))
    dsimp only at v
    rw [oldInput,Derivation.causal p d _ _ (oldTape H p d (w rootSlot))
      (fun j hj => ih j (by rwa [Equiv.apply_symm_apply] at hj))] at v
    obtain ⟨⟨i,j⟩,rfl⟩ := Derivation.order.surjective k
    rw [Equiv.symm_apply_apply] at v
    rw [rowAt,rowLaw]
    refine v.trans ?_
    cases he : Derivation.request p d (oldTape H p d (w rootSlot)) (i,j) with
    | some => rfl
    | none =>
      fin_cases j <;> simp only [Derivation.request] at he <;> try contradiction
      split at he <;> try contradiction
      subst i
      rfl

theorem fetch (i : Fin internal) (k : Bytes) (he : (B).input i Y = some k) :
    Y i = H k := by
  have v := directEq (Online.draw e p d).toProgram H w i
  dsimp only at v
  rw [he] at v
  exact v

theorem tagEq (u : Extra) : Y (tagAt u) = tagWord H p d (w rootSlot) u := by
  apply fetch
  have oldY := oldEq e H p d w
  generalize hy : Y = y at oldY ⊢
  have ne : ¬ savedSlot (tagAt u) := by
    simp [savedSlot,treeSlot,tagAt,Schedule.prior,out,hashAt]
  simp only [Online.draw,batch,privatePart,ite_eq_right ne]
  simp only [Schedule.program,tagAt,Schedule.prior,Equiv.symm_apply_apply,Schedule.input,circuit]
  rw [show index (.inr (.inl u)) = clock (.inr (.inl u)) from rfl,Equiv.symm_apply_apply]
  change some (extra p d (y ∘ Schedule.prior ∘ old) u) = _
  rw [oldY]

theorem seedEq (u : Seeds) : Y (seedAt u) = expandSeed H p d (w rootSlot) u := by
  apply fetch
  have oldY := oldEq e H p d w
  generalize hy : Y = y at oldY ⊢
  have ne : ¬ savedSlot (seedAt u) := by
    simp [savedSlot,treeSlot,Schedule.prior,seedAt,hashAt]
  simp only [Online.draw,batch,privatePart,ite_eq_right ne]
  simp only [Schedule.program,seedAt,Equiv.symm_apply_apply,Schedule.input]
  rw [seedKey,oldY,← hy]
  simp only [rowAt,tagEq]

theorem blockEq (u : BlocksAt) : Y (blockAt u) = expansionWord H p d (w rootSlot) u := by
  unfold expansionWord
  apply fetch
  have oldY := oldEq e H p d w
  generalize hy : Y = y at oldY ⊢
  have ne : ¬ savedSlot (blockAt u) := by
    simp [savedSlot,treeSlot,Schedule.prior,blockAt,hashAt]
  simp only [Online.draw,batch,privatePart,ite_eq_right ne]
  simp only [Schedule.program,blockAt,Equiv.symm_apply_apply,Schedule.input,blockKey]
  rw [← hy]
  obtain ⟨i,j|j|j⟩ := u <;> simp only [blockSource,seedEq,tagEq]

theorem saltEq (t : Forest.Tree) (j : Leaf) :
    Y (treeSlot (t,.inl j)) = saltWord H p d (w rootSlot) t j := by
  apply fetch
  have oldY := oldEq e H p d w
  generalize hy : Y = y at oldY ⊢
  have ne : ¬ savedSlot (treeSlot (t,.inl j)) := by
    simp [savedSlot,treeSlot,Schedule.prior,out,hashAt]
  simp only [Online.draw,batch,privatePart,ite_eq_right ne]
  simp only [Schedule.program,treeSlot,Schedule.prior,Equiv.symm_apply_apply,Schedule.input]
  rw [show out (t,.inl j) = wire (t,.inr (.inl j)) from rfl,Extended.saltKey]
  rw [← oldY]
  rfl

/-- At fixed H, the entire emitted private bundle factors through the local master seed. -/
theorem seedOnly : (B).emit Y = fromSeed e H p d (w rootSlot) := by
  rw [Online.emit]
  have rr (i : Fin 8) : ((alloc Y).1.1 i).1 = row H p d (w rootSlot) i := by
    funext j
    rw [Schedule.rows,← rowAt,← oldEq e H p d w]
    rfl
  have bb (i : Fin 8) : ((alloc Y).1.1 i).2.1 =
      fun j => expansionWord H p d (w rootSlot) (i,j) :=
    funext fun j => blockEq e H p d w (i,j)
  simp only [coinsAt,privateCoins,material,Online.supply,Function.comp_apply,rr,bb,saltEq,fromSeed]

#print axioms seedOnly
end V2.MultiRho
