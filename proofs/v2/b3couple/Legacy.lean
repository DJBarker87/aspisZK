import Couple.Counter

noncomputable section
namespace V2Model.B3.Legacy
open V2.Sound V2.ZK5 V2.ZK5.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096

abbrev Word := Fin (2^31)
abbrev Tape (n : ℕ) := Fin (n*16) → Word

/-- Consume one word for each candidate tested, including the first success. -/
def used : (k : ℕ) → (Fin k → Word) → ℕ
  | 0,_ => 0
  | k+1,x => if (draw baseEquiv (x 0)).isSome then 1 else used k (Fin.tail x) + 1

theorem bound (k : ℕ) (x : Fin k → Word) : used k x ≤ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [used]; split <;> first | omega | exact Nat.succ_le_succ (ih _)

theorem prefix_eq (k : ℕ) (x y : Fin k → Word)
    (h : ∀ i, i.val < used k x → x i = y i) :
    used k x = used k y ∧ first (draw baseEquiv) k x = first (draw baseEquiv) k y := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have hz := h 0 (by rw [used]; split <;> exact Nat.zero_lt_succ _)
    rw [used,used,first,first,← hz]
    split
    · exact ⟨rfl,rfl⟩
    · rename_i no
      obtain ⟨u,f⟩ := ih (Fin.tail x) (Fin.tail y) (fun i hi =>
        h i.succ (by rw [used,ite_eq_right no]; exact Nat.succ_lt_succ hi))
      exact ⟨congrArg Nat.succ u,f⟩

variable {n : ℕ}

def front (x : Tape (n+1)) : Lows := fun i => x ⟨i.val,by omega⟩

/-- For each draw, store the unused suffix from the far end of the tape.
This leaves all unread candidates in their original order. -/
def head (x : Tape (n+1)) : Lows := fun i =>
  if i.val < used 16 (front x) then front x i else x ⟨n*16+i.val,by omega⟩

def rest (x : Tape (n+1)) : Tape n := fun i =>
  x ⟨used 16 (front x) + i.val,by have := bound 16 (front x); omega⟩

theorem head_eq (x : Tape (n+1)) :
    used 16 (front x) = used 16 (head x) ∧
    first (draw baseEquiv) 16 (front x) = first (draw baseEquiv) 16 (head x) :=
  prefix_eq _ _ _ fun i hi => by rw [head,ite_eq_left hi]

def pack : (k : ℕ) → Tape k → Fin k → Lows
  | 0,_ => Fin.elim0
  | k+1,x => Fin.cons (head x) (pack k (rest x))

theorem recover (k : ℕ) : Function.Injective (pack k) := by
  induction k with
  | zero => intro x y _; funext j; exact Fin.elim0 j
  | succ k ih =>
    intro x y e
    have h := congrFun e 0
    have t := congrArg (Fin.tail (α := fun _ => Lows)) e
    simp only [pack,Fin.cons_zero,Fin.tail_cons] at h t
    have eq := ih t
    have u := (head_eq x).1.trans ((congrArg (used 16) h).trans (head_eq y).1.symm)
    have b := bound 16 (front x)
    funext i
    by_cases a : i.val < used 16 (front x)
    · have w := congrFun h ⟨i.val,by omega⟩
      simp only [head,← u,a,↓reduceIte] at w
      exact w
    by_cases mid : i.val < used 16 (front x) + k*16
    · have w := congrFun eq ⟨i.val-used 16 (front x),by omega⟩
      unfold rest at w
      exact (congrArg x (Fin.ext (by dsimp; omega))).trans
        (w.trans (congrArg y (Fin.ext (by dsimp; omega))))
    have w := congrFun h ⟨i.val-k*16,by omega⟩
    simp only [head,← u,show ¬ i.val-k*16 < used 16 (front x) by omega,↓reduceIte] at w
    exact (congrArg x (Fin.ext (by dsimp; omega))).trans
      (w.trans (congrArg y (Fin.ext (by dsimp; omega))))

def flat (k : ℕ) : (Fin k → Lows) ≃ Tape k :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

def rearrange (k : ℕ) : Equiv.Perm (Fin k → Lows) :=
  Equiv.ofBijective (fun x => pack k (flat k x))
    (Finite.injective_iff_bijective.mp ((recover k).comp (flat k).injective))

def unpackAll (k : ℕ) : (Fin k → Pair) ≃ (Fin k → Lows) × (Fin k → Fin 16 → Fin 2) :=
  (Equiv.piCongrRight fun _ => unpack).trans (Equiv.arrowProdEquivProdArrow _ _ _)

def layout (k : ℕ) : Equiv.Perm (Fin k → Pair) :=
  (unpackAll k).trans ((Equiv.prodCongr (rearrange k) (Equiv.refl _)).trans (unpackAll k).symm)

def stream : (k : ℕ) → Tape k → Fin k → Option M
  | 0,_ => Fin.elim0
  | k+1,x => Fin.cons (first (draw baseEquiv) 16 (front x)) (stream k (rest x))

theorem correct (k : ℕ) (x : Tape k) (i : Fin k) :
    first (draw baseEquiv) 16 (pack k x i) = stream k x i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp only [pack,stream,Fin.cons_zero,(head_eq x).2]
    | succ i => simp only [pack,stream,Fin.cons_succ]; exact ih _ _

theorem wordOrder (k : ℕ) (x : Fin k → Pair) (i : Fin k) :
    baseWord (layout k x i) = stream k (flat k (unpackAll k x).1) i := by
  change first (draw baseEquiv) 16 ((unpackAll k (layout k x)).1 i) = _
  rw [layout,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact correct _ _ _

theorem inventory : 3773 + 10*1024 + 4*1024 + 4*(1024-214-1) = 21345 ∧
    21345 + 8 = 21353 := by decide

#print axioms wordOrder
#print axioms inventory
end V2Model.B3.Legacy
