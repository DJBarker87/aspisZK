import fgred.Dialog

noncomputable section
namespace V2Model.FG
open V2.Redirect V2.Sound V2.Sound.IOP V2.ZK.P15
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Chain
open Capacity Stage

/-- Express the grouped words in the same order as the model sponge. -/
def lanes (w : W) : StateM := fun j =>
  if h : j < 6 then w.1 ⟨j,h⟩
  else if h : j < 10 then w.2.2.1 ⟨j-6,by omega⟩
  else if h : j < 14 then w.2.2.2.1 ⟨j-10,by omega⟩
  else if h : j < 20 then w.2.1 ⟨j-14,by omega⟩
  else if h : j < 24 then w.2.2.2.2 ⟨j-20,by omega⟩
  else 0

def groups (z : StateM) : W :=
  (fun i => z i.val, fun i => z (14+i.val), fun i => z (6+i.val),
    fun i => z (10+i.val), fun i => z (20+i.val))

theorem groups_lanes (z : W) : groups (lanes z) = z := by
  apply Prod.ext
  · funext i
    simp only [groups,lanes,i.isLt,↓reduceDIte]
  · apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · apply Prod.ext
      · funext i
        fin_cases i <;> rfl
      · apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

def pair (z : Digest24) : Head × Tail :=
  (fun i => z ⟨i.val,by omega⟩,fun i => z ⟨4+i.val,by omega⟩)

theorem packedSlots (z : W) : pair (packed (lanes z)) = (z.2.2.2.1,z.1) := by
  apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

theorem depositSlots (z : W) : pair (fun i => lanes z i.val) = depositSalt z := by
  apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

def ideal (π : Oracle) (s a : StateM) : StateM :=
  lanes (π (groups fun j => if j < 14 then s j + a j else s j))

theorem squeezeSlots (π : Oracle) (r : Bool) (w : W) :
    squeeze (ideal π) r (lanes w) =
      packed (lanes (π (addTag w.1 (domain r),w.2))) := by
  unfold squeeze ideal
  apply congrArg (fun a => packed (lanes (π a)))
  apply Prod.ext
  · funext i
    fin_cases i <;> first | rfl | exact add_zero _
  · apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · apply Prod.ext
      · funext i
        fin_cases i <;> exact add_zero _
      · apply Prod.ext
        · funext i
          fin_cases i <;> exact add_zero _
        · funext i
          fin_cases i <;> rfl

variable {n : ℕ} (s : Setup n) (c : Client s) (π : Oracle) (v : View n) (h : Tape n)

/-- A single shared permutation determines both rows of every transfer. -/
theorem both (run : real (game s c) π v h) (i : Fin n) :
    let z := lanes (answer v h (i,serial))
    pair (squeeze (ideal π) false z) = ((v (i,change)).2.2.1,h (.inr (i,change))) ∧
    pair (squeeze (ideal π) true z) = received v i := by
  dsimp only
  have row (k : Stage) : π (request s v (c.play v π) h (i,k)) = answer v h (i,k) :=
    run (i,k)
  constructor
  · rw [squeezeSlots]
    change pair (packed (lanes (π (request s v (c.play v π) h (i,change))))) = _
    rw [row,packedSlots]
    rfl
  · rw [squeezeSlots]
    change pair (packed (lanes (π (request s v (c.play v π) h (i,recipient))))) = _
    rw [row,packedSlots]
    rfl

theorem consumes (run : real (game s c) π v h) (i : Fin n) :
    prior (c.play v π) v h i =
      if i.val = 0 then pair (fun j => lanes (π (as2d s)) j.val)
      else pair (squeeze (ideal π) false
        (lanes (answer v h (⟨i.val-1,by omega⟩,serial)))) := by
  unfold prior
  split
  · rw [c.deposit,depositSlots]
  · exact (both s c π v h run _).1.symm

#print axioms groups_lanes
#print axioms packedSlots
#print axioms depositSlots
#print axioms squeezeSlots
#print axioms both
#print axioms consumes
end Chain
end V2Model.FG
