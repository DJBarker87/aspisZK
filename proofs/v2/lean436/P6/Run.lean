import P6.Sweep
import Sound.Count

namespace V2.Dense.Metered
open Sound Sound.IOP
variable {B K : Type}

def filter (p : Line₁ → Bool) : List Line₁ → List Line₁ → ℕ → List Line₁ × ℕ
  | [],acc,n => (acc.reverse,n)
  | x::l,acc,n => filter p l (if p x then x::acc else acc) (n+1)

theorem filterSpec (p : Line₁ → Bool) (l acc : List Line₁) (n : ℕ) :
    filter p l acc n = (acc.reverse ++ l.filter p,n+l.length) := by
  induction l generalizing acc n with
  | nil => simp [filter]
  | cons x l ih =>
    rw [filter,ih,List.filter_cons]
    split <;> simp <;> omega

variable (d : Data B K)

def assemble (idx : Mid → Line₁) :=
  let a := pair idx
  grid (fun i : Mid => row (fun j => (system d a i j,1)))

theorem assembly (idx : Mid → Line₁) :
    assemble d idx = (system d idx,93184) := by
  have h : pair idx = idx := by funext i; simp [pair,table]
  simp [assemble,h,gridSpec,rowSpec]

def decode (A : Aug K) : Witness B × ℕ :=
  let a := tab fun j : Fin 27 => grid fun i : Mid =>
    tab (fun k : Lane => (read d A j (i,k),1))
  (fun j i => a.1 j i.1 i.2,a.2)

theorem decoded (A : Aug K) : decode d A = (read d A,27648) := by
  simp [decode,tabSpec,gridSpec]

structure Counts where
  tests : ℕ
  entries : ℕ
  fieldOps : ℕ
  search : ℕ
  outputs : ℕ
  checks : ℕ

def Counts.bounded (c : Counts) := c.tests = N ∧ c.entries ≤ 93184 ∧
  c.fieldOps ≤ 47617280 ∧ c.search ≤ 32896 ∧ c.outputs ≤ 27648 ∧ c.checks ≤ 1

variable [Field K] [DecidableEq K]

def run (s : Scan) : Option (Witness B) × Counts :=
  let a := filter d.good s.order [] 0
  let l := a.1.take 256
  if h : l.length = 256 then
    let M := assemble d (indices l h)
    let t := solve M.1 order
    match t.1 with
    | none => (none,⟨a.2,M.2,t.2.1,t.2.2,0,0⟩)
    | some A =>
      let z := decode d A
      (if d.check z.1 then some z.1 else none,⟨a.2,M.2,t.2.1,t.2.2,z.2,1⟩)
  else (none,⟨a.2,0,0,0,0,0⟩)

theorem runSpec (s : Scan) :
    (run d s).1 = (Dense.run d s).1 ∧ (run d s).2.bounded := by
  have eq : filter d.good s.order [] 0 = (s.order.filter d.good,N) := by
    rw [filterSpec,List.reverse_nil,List.nil_append,Nat.zero_add,(Cost.scan_limit s).1]
  rw [run,Dense.run,eq]
  dsimp only
  split
  · rename_i h
    rw [assembly]
    obtain ⟨a,b,c⟩ := allSpec (system d (indices _ h))
    dsimp only
    rw [a]
    cases (calculate (system d (indices _ h))).1 with
    | none => exact ⟨rfl,rfl,le_rfl,b,c,Nat.zero_le _,Nat.zero_le _⟩
    | some A =>
      simp only [decoded]
      exact ⟨rfl,rfl,le_rfl,b,c,le_rfl,le_rfl⟩
  · exact ⟨rfl,rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

#print axioms filterSpec
#print axioms assembly
#print axioms decoded
#print axioms runSpec
end V2.Dense.Metered
