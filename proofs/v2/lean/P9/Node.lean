import P5.Packing
import P7.Points

noncomputable section
namespace V2.ZK.Honest.Trial.Domain
open V2.Sound V2.Sound.RO
open scoped Classical V2.Sound.Concrete

def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, u => u%2 * 2^n + rev n (u/2)

theorem revAdd (n m u : ℕ) :
    rev (n+m) u = rev n u * 2^m + rev m (u/2^n) := by
  induction n generalizing u with
  | zero => simp [rev]
  | succ n ih =>
    rw [Nat.succ_add,rev,rev,ih,pow_add,pow_succ' 2 n,← Nat.div_div_eq_div_mul]
    ring

theorem revMod (n u : ℕ) : rev n (u % 2^n) = rev n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [rev,rev,pow_succ',Nat.mod_mod_of_dvd u (dvd_mul_right _ _),
      Nat.mod_mul_right_div_self, ih]

abbrev Point := M × M
def mul (a b : Point) : Point := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def unit (a : Point) := a.1^2 + a.2^2 = 1
def g : Point := (2,1268011823)

theorem generator : unit g := by unfold unit g; decide

def power : ℕ → Point
  | 0 => (1,0)
  | n+1 => mul (power n) g

theorem powerAdd (n k : ℕ) : power (n+k) = mul (power n) (power k) := by
  induction k with
  | zero => simp [power,mul]
  | succ k ih =>
    rw [Nat.add_succ,power,ih,power]
    ext <;> simp only [mul] <;> ring

theorem onCircle (n : ℕ) : unit (power n) := by
  induction n with
  | zero => simp [power,unit]
  | succ n ih =>
    rw [power,unit]
    unfold unit at ih
    have h : g.1^2 + g.2^2 = 1 := generator
    simp only [mul]
    linear_combination (g.1^2+g.2^2)*ih + h

attribute [local irreducible] rev power
def direct (u : ℕ) := power (128 + 512 * rev 21 u)
def factored (u : ℕ) :=
  mul (power (128 + 512 * (rev 11 (u%2048) * 1024))) (power (512 * rev 10 (u/2048)))

theorem tables (u : ℕ) : factored u = direct u := by
  unfold factored direct
  rw [← powerAdd,revAdd 11 10 u,show 2048 = 2^11 by decide,revMod 11 u]
  congr 1
  ring

def node (i : Line₁) := 2*(factored (Exchange.line i).val).1^2 - 1

theorem double (i : Line₁) :
    node i = (power (2*(128 + 512*rev 21 (Exchange.line i).val))).1 := by
  rw [node,tables,direct,two_mul (128 + _ : ℕ),powerAdd (128 + _) (128 + _)]
  simp only [mul]
  have h := onCircle (128 + 512*rev 21 (Exchange.line i).val)
  unfold unit at h
  linear_combination h

theorem selected (e : Fin orderF ≃ F) (w : Pool) (q)
    (h : chooseSet w.1.2 = some q) (i : Fin 21) :
    (pointsOf e node (remaining w)).node i = node (IOP.order q i).val := by
  simp only [pointsOf,remaining,h,Option.map_some,Option.getD_some]

#print axioms generator
#print axioms onCircle
#print axioms tables
#print axioms double
#print axioms selected
end V2.ZK.Honest.Trial.Domain
