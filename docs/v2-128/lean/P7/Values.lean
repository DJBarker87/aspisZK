import P7.Unpack

noncomputable section
namespace V2.Sound.IOP.Payment
open Finset
open scoped Classical V2.Sound.Concrete

def low (v : State) := ∀ i, v i ∈ small

theorem binaryLow {v : State} (h : low v) : binaryValue v ∈ small := by
  exact small.sum_mem fun i _ => small.mul_mem (small.pow_mem (by
    simp) _) (h i.val)

theorem bitsLow {v : State} (h : low v) : low (bits v) := by
  intro i
  rw [bits]
  split
  · exact small.sub_mem (small.pow_mem (h i) _) (h i)
  · exact small.zero_mem

variable {s : Statement} {z y x : State}

theorem amountLow (hz : low z) (hy : low y) (hx : low x) : low (amount z y x) := by
  let f := fun j : ℕ => if j < 10 then z j else if j < 20 then y (j-10) else x (j-20)
  have h : low f := by
    intro i
    unfold f
    split_ifs <;> first | exact hz _ | exact hy _ | exact hx _
  intro i
  unfold amount
  dsimp only
  split
  · exact small.sub_mem (hz _) (binaryLow h)
  split
  · exact hy _
  split
  · exact hx _
  · exact bitsLow h _

theorem consLow (hz : low z) (hy : low y) : low (conservation s z y) := by
  let f := fun j : ℕ => if j < 16 then z (3+j) else y (j-14)
  have h : low f := by
    intro i
    unfold f
    split <;> first | exact hz _ | exact hy _
  intro i
  unfold conservation
  dsimp only
  split
  · exact small.sub_mem (hz _) (binaryLow h)
  split
  · exact small.sub_mem (small.sub_mem (hz _) (hz _)) (hz _)
  split
  · exact small.sub_mem (small.sub_mem (hy _) (hy _)) ⟨s.fee,rfl⟩
  · exact bitsLow h _

def bounded (a : F) := ∃ m : M, m.val < 2^30 ∧ a = algebraMap M F m

theorem rangeOfBits {f : State} {a : F} (h : ∀ i < 30, bits f i = 0)
    (v : a - binaryValue f = 0) : bounded a := by
  obtain ⟨n,lt,e⟩ := binaryRange f h
  refine ⟨n,?_,?_⟩
  · rwa [ZMod.val_natCast,Nat.mod_eq_of_lt (show n < p by unfold p; omega)]
  · rw [sub_eq_zero.mp v,e,map_natCast]

theorem amountBound (h : ∀ i < 36, amount z y x i = 0) : bounded (z 10) := by
  apply rangeOfBits _ (show z 10 - binaryValue
    (fun j => if j < 10 then z j else if j < 20 then y (j-10) else x (j-20)) = 0 from h 30 (by decide))
  intro i hi
  simpa only [amount,if_neg (show i ≠ 30 by omega),if_neg (show i ≠ 31 by omega),
    if_neg (show i ≠ 32 by omega)] using h i (by omega)

theorem restBound (h : ∀ i < 36, conservation s z y i = 0) : bounded (z 2) := by
  apply rangeOfBits _ (show z 2 - binaryValue
    (fun j => if j < 16 then z (3+j) else y (j-14)) = 0 from h 30 (by decide))
  intro i hi
  simpa only [conservation,if_neg (show i ≠ 30 by omega),if_neg (show i ≠ 33 by omega),
    if_neg (show i ≠ 34 by omega)] using h i (by omega)

variable (D : Geometry M F G) (a : Witness M)
local notation "t" => ordered D a
local notation "v" => cell t

theorem smallCells (r : ℕ) : low (v r) := by
  intro i
  have eq : D.b = algebraMap M F := by
    apply RingHom.ext
    intro x
    conv => lhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
    conv => rhs; rw [← ZMod.natCast_zmod_val x,map_natCast]
  unfold cell ordered
  rw [eq]
  exact ⟨_,rfl⟩

theorem packed (h : Valid (relation s D) a) (r : ℕ) (hr : r < 1024)
    (g : ℕ) (hg : g < 24) :
    pack (payment s r (v r) (v (r+1)) (v (r ^^^ 12))) g = 0 := by
  have z := h.1 (number.symm ⟨r,hr⟩) ⟨7+g,by omega⟩
  simp only [relation,lanes,Equiv.apply_symm_apply,if_neg (show ¬7+g < 7 by omega),
    Nat.add_sub_cancel_left] at z
  exact z

theorem extract (h : Valid (relation s D) a) (r : ℕ) (hr : r < 1024)
    (f : State) (hf : low f)
    (rule : ∀ i, 48 ≤ i → i < 84 →
      payment s r (v r) (v (r+1)) (v (r ^^^ 12)) i = f (i-48)) :
    ∀ j < 36, f j = 0 := by
  intro j hj
  let g := (48+j)/4
  have range (i : Fin 4) := show 48 ≤ 4*g+i.val ∧ 4*g+i.val < 84 by unfold g; omega
  have found := unpack _ _ (fun i => by rw [rule _ (range i).1 (range i).2]; exact hf _)
    (packed D a h r hr g (by unfold g; omega)) (⟨j%4,by omega⟩ : Fin 4)
  rw [rule _ (range ⟨j%4,by omega⟩).1 (range ⟨j%4,by omega⟩).2,
    show 4*g+j%4-48 = j by unfold g; omega] at found
  exact found

#print axioms amountLow
#print axioms consLow
#print axioms amountBound
#print axioms restBound
#print axioms extract
end V2.Sound.IOP.Payment
