import Priv.P7.Sites

noncomputable section
namespace V2.ZK.Hybrid.Lazy.Forest.Derivation
open PMF Sound.RO Sound.RO.Exchange
open scoped Classical

abbrev Slot := Fin 8 × Fin 10
abbrev Tape := Labels 80 radix
def order : Slot ≃ Fin 80 := finProdFinEquiv

structure Public where
  bytes : Fin 2037 → UInt8
  fingerprints : Fin 16 → UInt8

def text (s : String) : Bytes := s.toUTF8.data.toList

def retry := text "UNPROVED:V2:F5W24:RETRY"
def nonce := text "UNPROVED:V2:F5W24:fixture-mask-nonce"
def entropy := text "UNPROVED:V2:F5W24:fixture-field-entropy"
def secret := text "UNPROVED:V2:F5W24:fixture-leaf-seed"
def pre := text "UNPROVED:V2:F5W24:PRIVATE-ATTEMPT"
def bindDomain := text "aspis:state-only:pool-v1:private-attempt-binding:v1"
def descriptor := text "profile=pool-v1-tag73;generators=H26,G27,D28;factorD=0;rows=1024;c1=16;selected=28;theta=29;queries=16;first-cap=203"

variable (p : Public) (statement : Digest)

def values (x : Tape) : Inputs where
  binding i := x (order (i,5))
  nonce i := x (order (i,1))
  secret i := x (order (i,3))
  statement := statement
  fingerprints := p.fingerprints

def fixture (dom : Bytes) (d : Digest) :=
  dom ++ octets d ++ (List.ofFn p.bytes ++ [2])

def tree (i : Slot) : Tree := (i.1,⟨(i.2.val-7)%3,by omega⟩)

/-- The first slot is the private master draw. The remaining seven
attempts hash the same master with the one-byte attempt number. -/
def request (x : Tape) (i : Slot) : Option Bytes :=
  let a := values p statement x
  let seedAt := x (order (i.1,0))
  match i.2.val with
  | 0 => if i.1 = 0 then none else some (retry ++ octets (x 0) ++ [i.1.val.toUInt8])
  | 1 => some (fixture p nonce seedAt)
  | 2 => some (fixture p entropy seedAt)
  | 3 => some (fixture p secret seedAt)
  | 4 => some (pre ++ List.ofFn p.bytes ++ [2] ++ context a i.1)
  | 5 => some (bindDomain ++ octets (x (order (i.1,4))) ++ (context a i.1 ++ descriptor))
  | 6 => some (master a i.1)
  | _ => some (seed a (x (order (i.1,6))) (tree i))

theorem position (i : Fin 8) (j : Fin 10) :
    (order (i,j)).val = j.val + 10*i.val := rfl

theorem causal (i : Slot) (x y : Tape) (h : ∀ j, j < order i → x j = y j) :
    request p statement x i = request p statement y i := by
  obtain ⟨i,j⟩ := i
  have before (k : Fin 10) (lt : k < j) : x (order (i,k)) = y (order (i,k)) := by
    apply h
    rw [Fin.lt_def,position,position]
    omega
  fin_cases j
  · by_cases he : i = 0
    · simp [request,he]
    · have eq := h 0 (by rw [Fin.lt_def,position]; simp; omega)
      simp [request,eq]
  all_goals
    simp (disch := decide) only [request,master,seed,context,tree,values,before]

def program : Program Bytes radix 80 where
  input j x := request p statement x (order.symm j)
  causal j x y h := causal p statement _ x y (by rw [Equiv.apply_symm_apply]; exact h)

def salts (x : Tape) (t : Tree) : Digest :=
  x (order (t.1,⟨7+t.2.val,by omega⟩))

def accepts (x : Tape) (i : Fin 8) : Prop :=
  x (order (i,1)) ≠ 0 ∧ x (order (i,2)) ≠ 0 ∧ x (order (i,3)) ≠ 0

variable {a : ℕ} (h : History Bytes radix a)

/-- Include the unpinned statement query in the history for every slot. -/
def derive (x : Tape) :=
  let z := prefetch h (List.ofFn p.bytes)
  run z.2 (program p z.1) x 80

theorem prior (x : Tape) :
    derive p h x = run (prefetch h (List.ofFn p.bytes)).2
      (program p (h.base (List.ofFn p.bytes))) x 80 := by
  dsimp only [derive]
  rw [(fetched h _).1]

#print axioms causal
#print axioms program
#print axioms prior
end V2.ZK.Hybrid.Lazy.Forest.Derivation
