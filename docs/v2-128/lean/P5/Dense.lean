import P5.Eliminate
import Sound.Extraction

namespace V2.Dense
open Sound Sound.IOP Eliminate

abbrev Channel := Fin 27 × Lane
abbrev Aug (K : Type) := System Mid Channel K
variable {B K α : Type}

def table {n : ℕ} (f : Fin n → α) : Fin n → α :=
  let a := Array.ofFn f
  fun i => a[i.val]'(by simp [a])

def pair {n m : ℕ} (f : Fin n × Fin m → α) : Fin n × Fin m → α :=
  let a := table (fun i => table (fun j => f (i,j)))
  fun ij => a ij.1 ij.2

def storeRows (M : Aug K) : Aug K :=
  pair fun i =>
    let left := pair fun j : Mid => M i (.inl j)
    let right := pair fun j : Channel => M i (.inr j)
    Sum.elim left right

theorem stored (M : Aug K) : storeRows M = M := by
  funext i j
  cases j <;> simp [storeRows,pair,table]

def order : List Mid := List.ofFn (finProdFinEquiv.symm : Fin (64*4) → Mid)

theorem complete (i : Mid) : i ∈ order := by
  exact List.mem_ofFn.mpr ⟨finProdFinEquiv i,Equiv.symm_apply_apply _ _⟩

variable [Field K] [DecidableEq K]

def calculate (M : Aug K) := counted storeRows 364 256 (storeRows M) order

theorem cost (M : Aug K) : (calculate M).2 ≤ 47617280 := by
  have h := (accounting (storeRows M) storeRows stored 364 256 order).2
  rw [operations,order,List.length_ofFn] at h
  exact h

theorem result (M : Aug K) (reg : Regular M) (x : Channel → Mid → K)
    (eq : ∀ j i, action (x j) (M i) = M i (.inr j)) :
    ∃ N, (calculate M).1 = some N ∧ ∀ j i, N i (.inr j) = x j i := by
  obtain ⟨N,hn,he⟩ := Eliminate.solve M reg complete x eq
  refine ⟨N,?_,he⟩
  unfold calculate
  rw [(accounting _ _ stored _ _ _).1,stored,hn]

def indices (l : List Line₁) (h : l.length = 256) (i : Mid) :=
  l.get (Fin.cast h.symm (finProdFinEquiv i))

theorem range (l : List Line₁) (h : l.length = 256) (i : Line₁) :
    (∃ k, indices l h k = i) ↔ i ∈ l := by
  constructor
  · rintro ⟨k,rfl⟩
    exact List.get_mem _ _
  · intro hi
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hi
    refine ⟨finProdFinEquiv.symm (Fin.cast h k),?_⟩
    simp [indices]

structure Data (B K : Type) where
  good : Line₁ → Bool
  left : Line₁ → Mid → K
  right : Line₁ → Channel → K
  down : K → B
  move : Sound.IOP.Row → Sound.IOP.Row
  check : Witness B → Bool

def system (d : Data B K) (idx : Mid → Line₁) : Aug K :=
  fun i => Sum.elim (d.left (idx i)) (d.right (idx i))

def read (d : Data B K) (N : Aug K) : Witness B :=
  fun j i => d.down (N (d.move i).1 (.inr (j,(d.move i).2)))

def run (d : Data B K) (scan : Scan) : Option (Witness B) × ℕ :=
  let l := (scan.order.filter d.good).take 256
  if h : l.length = 256 then
    let t := calculate (system d (indices l h))
    (t.1.bind fun N => if d.check (read d N) then some (read d N) else none,t.2)
  else (none,0)

theorem run_cost (d : Data B K) (scan : Scan) : (run d scan).2 ≤ 47617280 := by
  unfold run
  dsimp only
  split
  · exact cost _
  · exact Nat.zero_le _

#print axioms stored
#print axioms complete
#print axioms range
#print axioms cost
#print axioms result
#print axioms run_cost
end V2.Dense
