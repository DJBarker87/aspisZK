import P9.Wire
import P9.Node

noncomputable section
namespace V2.Sound.RO.Exchange.Strict.Run
open IOP Sequential
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

def path (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => decide (i / 2^n % 2 = 1) :: path i n

abbrev Locations := Fin 21 → ℕ
abbrev Layers := ℕ → ℕ → Digest

def active (u : Locations) (n : ℕ) := Finset.univ.image (fun j => u j / 2^n)

def sibling (i : ℕ) := if i%2 = 0 then i+1 else i-1

/-- The missing siblings occur in ascending order within each level.
Two openings at the same position share a single digest. -/
def siblings (u : Locations) (a : Layers) : Bytes :=
  (List.range 21).flatMap fun n =>
    let s := active u n
    (((s.image sibling) \ s).sort (· ≤ ·)).flatMap fun i => octets (a n i)

def area (x : Bytes) (start cap : ℕ) (used : Bytes) :=
  used.length ≤ 32*cap ∧
  slice x start (32*cap) = used ++ List.replicate (32*cap-used.length) 0

structure Merge (t : Exchange.Trace) (u : Locations) (data : Fin 21 → Bytes)
    (root : Digest) (a : Layers) : Prop where
  range : ∀ j, u j < 2^21
  leaves : ∀ j, leaf (data j) ∧ (data j,a 0 (u j)) ∈ t
  parents : ∀ n < 21, ∀ i ∈ active u (n+1),
    (branch (a n (2*i)) (a n (2*i+1)),a (n+1) i) ∈ t
  top : a 21 0 = root

variable {t : Exchange.Trace} {u : Locations} {data : Fin 21 → Bytes} {root : Digest}
  {a : Layers} (ok : Merge t u data root a)
include ok

theorem ascend (j : Fin 21) (n : ℕ) (hn : n ≤ 21) :
    Checked t (a n (u j / 2^n)) (path (u j) n) (data j) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.div_one,path,Checked] using ok.leaves j
  | succ n ih =>
    have par := ok.parents n hn (u j / 2^(n+1)) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    rw [path,Checked]
    refine ⟨_,_,par,?_⟩
    rw [pow_succ,← Nat.div_div_eq_div_mul]
    split
    · rename_i h
      rw [decide_eq_true_eq] at h
      rw [show 2*(u j / 2^n / 2)+1 = u j / 2^n by omega]
      exact ih (by omega)
    · rename_i h
      simp only [decide_eq_true_eq] at h
      rw [show 2*(u j / 2^n / 2) = u j / 2^n by omega]
      exact ih (by omega)

theorem authenticate (j : Fin 21) : Checked t root (path (u j) 21) (data j) := by
  have h := ascend ok j 21 le_rfl
  rwa [Nat.div_eq_of_lt (ok.range j),ok.top] at h

omit ok
open V2.ZK.Honest.Trial.Domain

def divisor (i : Line₁) (k : Fin 5) : M :=
  let c := factored (Exchange.line i).val
  let x := node (i.1,0)
  match k.val with
  | 0 => c.1
  | 1 => c.2
  | 2 => x
  | 3 => node (i.1,3)
  | _ => 2*x^2 - 1

def hint (x : Bytes) (j : Fin 21) (k : Fin 5) :=
  Payload.word x (64952+20*j.val+4*k.val)

def hints (x : Bytes) (is : Fin 21 → Line₁) :=
  ∀ j k, hint x j k < p ∧ (hint x j k : M) * divisor (is j) k = 1

theorem inverse {x : Bytes} {is : Fin 21 → Line₁} (h : hints x is) (j : Fin 21) (k : Fin 5) :
    divisor (is j) k ≠ 0 ∧ hint x j k = ((divisor (is j) k)⁻¹).val := by
  obtain ⟨small,prod⟩ := h j k
  have nz : divisor (is j) k ≠ 0 := by intro z; rw [z,mul_zero] at prod; exact zero_ne_one prod
  have eq : (hint x j k : M) = (divisor (is j) k)⁻¹ := by
    rw [← one_div,eq_div_iff nz]; exact prod
  exact ⟨nz,by rw [← eq,ZMod.val_natCast,Nat.mod_eq_of_lt small]⟩

#print axioms ascend
#print axioms authenticate
#print axioms inverse
end V2.Sound.RO.Exchange.Strict.Run
