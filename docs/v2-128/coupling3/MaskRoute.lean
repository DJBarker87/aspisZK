import Priv3.RunningPrivacy

noncomputable section
namespace V2.Coupling.Route
open Sound ZK3.Hybrid.Lazy.PrivateDraws
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

abbrev Word := Fin (2^31)
abbrev Stream := ℕ → Word
def tail (x : Stream) : Stream := fun i => x (i+1)
def sample (v : Word) := ZK3.draw baseEquiv v

/-- Reserve L positions for later draws. After a hit, fill the ignored
suffix from beyond the reserved positions, leaving the next word in place. -/
def takeDraw (L : ℕ) : (k : ℕ) → Stream → (Fin k → Word) × Stream
  | 0,x => (Fin.elim0,x)
  | k+1,x =>
    let r := if (sample (x 0)).isSome then
      ((fun j : Fin k => tail x (L+j.val)),tail x)
      else takeDraw L k (tail x)
    (Fin.cons (α := fun _ => Word) (x 0) r.1,r.2)

def same (m : ℕ) (x y : Stream) := ∀ i < m, x i = y i

theorem recover (L k : ℕ) (x y : Stream)
    (a : (takeDraw L k x).1 = (takeDraw L k y).1)
    (b : same L (takeDraw L k x).2 (takeDraw L k y).2) :
    same (L+k) x y := by
  induction k generalizing x y with
  | zero => exact b
  | succ k ih =>
    have h := congrFun a 0
    have t := congrArg (Fin.tail (α := fun _ => Word)) a
    simp only [takeDraw,Fin.cons_zero] at h
    simp only [takeDraw,Fin.tail_cons,h] at b t
    rintro (_|i) hi
    · exact h
    change tail x i = tail y i
    by_cases ok : (sample (y 0)).isSome
    · simp only [ite_eq_left ok] at t b
      by_cases lt : i < L
      · exact b i lt
      have eq := congrFun t ⟨i-L,by omega⟩
      simpa only [Nat.add_sub_of_le (by omega : L ≤ i)] using eq
    · simp only [ite_eq_right ok] at t b
      exact ih _ _ t b i (by omega)

def rows : (n : ℕ) → Stream → Fin n → Lows
  | 0,_ => Fin.elim0
  | n+1,x =>
    let r := takeDraw (16*n) 16 x
    Fin.cons (α := fun _ => Lows) r.1 (rows n r.2)

theorem recoverRows (n : ℕ) (x y : Stream) (h : rows n x = rows n y) :
    same (16*n) x y := by
  induction n generalizing x y with
  | zero => intro i hi; omega
  | succ n ih =>
    have a := congrFun h 0
    have b := congrArg (Fin.tail (α := fun _ => Lows)) h
    simp only [rows,Fin.cons_zero,Fin.tail_cons] at a b
    rw [Nat.mul_succ]
    exact recover _ _ x y a (ih _ _ b)

def flatten {n : ℕ} (x : Fin n → Pair) : Stream := fun j =>
  if h : j / 16 < n then (unpack (x ⟨_,h⟩)).1 ⟨j%16,by omega⟩ else 0

theorem flattenAt {n : ℕ} (x : Fin n → Pair) (i : Fin n) (j : Fin 16) :
    flatten x (16*i.val+j.val) = (unpack (x i)).1 j := by
  unfold flatten
  rw [dite_eq_left (by omega)]
  have eq : (⟨(16*i.val+j.val)/16,by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [eq]
  exact congrArg _ (Fin.ext (by dsimp; omega))

def arrange (n : ℕ) (x : Fin n → Pair) (i : Fin n) :=
  unpack.symm (rows n (flatten x) i,(unpack (x i)).2)

def perm (n : ℕ) : Equiv.Perm (Fin n → Pair) :=
  Equiv.ofBijective (arrange n) (Finite.injective_iff_bijective.mp (by
    intro x y h
    have both (i : Fin n) := congrArg unpack (congrFun h i)
    simp only [arrange,Equiv.apply_symm_apply,Prod.mk.injEq] at both
    have eq := recoverRows n (flatten x) (flatten y) (funext fun i => (both i).1)
    funext i
    apply unpack.injective
    refine Prod.ext (funext fun j => ?_) (both i).2
    rw [← flattenAt,← flattenAt]
    exact eq _ (by omega)))

/-- The consecutive reader consumes a word on each test, including misses. -/
def seek : ℕ → Stream → Option (M × Stream)
  | 0,_ => none
  | k+1,x => match sample (x 0) with
    | some m => some (m,tail x)
    | none => seek k (tail x)

theorem read (L k : ℕ) (x : Stream) :
    seek k x = (first sample k (takeDraw L k x).1).map
      (fun m => (m,(takeDraw L k x).2)) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [seek,takeDraw,first]
    simp only [Fin.cons_zero,Fin.tail_cons]
    cases h : sample (x 0) with
    | some => rfl
    | none => exact ih _

def consecutive : (n : ℕ) → Stream → Option (Fin n → M)
  | 0,_ => some Fin.elim0
  | n+1,x => (seek 16 x).bind fun r =>
    (consecutive n r.2).map (Fin.cons (α := fun _ => M) r.1)

theorem run (n : ℕ) (x : Stream) (y : Fin n → Pair)
    (hy : ∀ i, (unpack (y i)).1 = rows n x i) :
    consecutive n x = MultiRho3.collect n y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have head := hy 0
    simp only [rows,Fin.cons_zero] at head
    rw [consecutive,read (16*n),MultiRho3.collect,baseWord,head]
    have t := ih (takeDraw (16*n) 16 x).2 (Fin.tail y) (by
      intro i
      have ht := hy i.succ
      simp only [rows,Fin.cons_succ] at ht
      exact ht)
    rw [Option.bind_map]
    simp only [Function.comp_def,t]
    rfl

theorem pointwise (n : ℕ) (x : Fin n → Pair) :
    consecutive n (flatten x) = MultiRho3.collect n (perm n x) := by
  apply run
  intro i
  change (unpack (arrange n x i)).1 = _
  rw [arrange,Equiv.apply_symm_apply]

open ZK3 in
theorem exactLaw (n : ℕ) :
    (uniformOfFintype (Fin n → Pair)).map (fun x => consecutive n (flatten x)) =
      (uniformOfFintype (Fin n → Pair)).map (MultiRho3.collect n) :=
  reindex (perm n) _ _ (pointwise n)

#print axioms recoverRows
#print axioms pointwise
#print axioms exactLaw
end V2.Coupling.Route
