import P6.Parameters
import P5.Matrices

open scoped Classical V2.Sound.Concrete
noncomputable section
namespace V2.Sound.IOP.Payment

def number : Row ≃ Fin 1024 :=
  (Equiv.prodCongr (finProdFinEquiv (m := 64) (n := 4))
    (Equiv.refl Lane)).trans finProdFinEquiv

def swapDigits (i : Fin 1024) : Fin 1024 :=
  ⟨V2.ZK.Concrete.row i,by unfold V2.ZK.Concrete.row; omega⟩

def digits (a b c d e : ℕ) := a + 4*(b + 4*(c + 4*(d + 4*e)))

theorem swap (a b c d e : ℕ) (ha : a < 4) (hb : b < 4) (hc : c < 4)
    (hd : d < 4) (he : e < 4) :
    V2.ZK.Concrete.row (digits a b c d e) = digits d e c a b := by
  let j := digits a b c d e
  have b1 : j / 4 = b + 4*(c + 4*(d + 4*e)) := by unfold j digits; omega
  have c1 : j / 16 = c + 4*(d + 4*e) := by unfold j digits; omega
  have d1 : j / 64 = d + 4*e := by unfold j digits; omega
  have e1 : j / 256 = e := by unfold j digits; omega
  change V2.ZK.Concrete.row j = _
  rw [V2.ZK.Concrete.row,b1,c1,d1,e1]
  simp only [j,digits,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt he]
  ring

theorem involution : Function.Involutive swapDigits := by
  intro i
  apply Fin.ext
  let a := i.val
  have lt : a < 1024 := i.isLt
  have digitsOf : a = digits (a%4) (a/4%4) (a/4/4%4) (a/4/4/4%4) (a/4/4/4/4) := by
    unfold digits
    simp only [Nat.mod_add_div]
  change V2.ZK.Concrete.row (V2.ZK.Concrete.row a) = a
  rw [digitsOf,swap,swap] <;> omega

def perm : Row ≃ Row := number.trans ((involution.toPerm swapDigits).trans number.symm)

theorem index (i : Row) :
    (number (perm i)).val = V2.ZK.Concrete.row (number i) := by
  simp only [perm,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

def cell (a : Fin 27 → Row → F) (r j : ℕ) :=
  a ⟨j%27,by omega⟩ (perm (number.symm ⟨r%1024,by omega⟩))

abbrev State := ℕ → F

def pack (f : State) (g : ℕ) : F :=
  ∑ i : Fin 4, (AdjoinRoot.root quintic)^i.val * f (4*g+i.val)

/-- External layer in six groups of four lanes. -/
def external (z : State) : State :=
  let mixed := fun i =>
    let j := 4*(i/4)
    let a := z j
    let b := z (j+1)
    let c := z (j+2)
    let d := z (j+3)
    match i%4 with
    | 0 => 2*a+3*b+c+d
    | 1 => a+2*b+3*c+d
    | 2 => a+b+2*c+3*d
    | _ => 3*a+b+c+2*d
  fun i => mixed i + ∑ g : Fin 6, mixed (4*g.val+i%4)

def full (r : ℕ) (z : State) : State :=
  external fun i => (z i + (((fullConstants[r]?.getD [])[i]?.getD 0 : ℕ) : F))^5

def partialRound (r : ℕ) (z : State) (u : F) : State :=
  let y := fun i => if i = 0 then (u + ((partialConstants[r]?.getD 0 : ℕ) : F))^5 else z i
  let s := ∑ j : Fin 24, y j.val
  fun i => if i = 0 then s-2*y 0 else s+2^(i-1)*y i

def quad (r : ℕ) (z : State) : State × State :=
  let u := partialRound r z (z 0)
  let v := partialRound (r+1) u (z 24)
  let w := partialRound (r+2) v (z 25)
  (partialRound (r+3) w (z 26),fun i => match i with
    | 0 => z 24-u 0
    | 1 => z 25-v 0
    | 2 => z 26-w 0
    | _ => 0)

def step (localRow : ℕ) (z flipped : State) : State × State :=
  if localRow = 0 then
    (full 1 (full 0 (external fun i => if i < 14 then z i+flipped i else z i)),0)
  else if localRow = 1 then (full 3 (full 2 z),0)
  else if localRow ≤ 5 then quad (4*(localRow-2)) z
  else if localRow ≤ 8 then
    let r := 16+2*(localRow-6)
    let u := partialRound r z (z 0)
    (partialRound (r+1) u (u 0),0)
  else
    let r := 4+2*(localRow-9)
    (full (r+1) (full r z),0)

def poseidon (r : ℕ) (z next flipped : State) (g : ℕ) : F :=
  if r/16 < 57 ∧ r%16 < 11 then
    let values := step (r%16) z flipped
    if g < 6 then pack next g - pack values.1 g else pack values.2 0
  else 0

#print axioms involution
#print axioms index
#print axioms poseidon
end V2.Sound.IOP.Payment
